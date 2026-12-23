# Copyright (C) 2009 Corrado Zoccolo

# This file is part of py_llvm_compile.

# py_llvm_compile is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.

# py_llvm_compile is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.

# You should have received a copy of the GNU General Public License
# along with py_llvm_compile.  If not, see <http://www.gnu.org/licenses/>.

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import Any, Generic, TypeVar

T = TypeVar("T")

_BINOPS = (
    "add",
    "and",
    "divmod",
    "floordiv",
    "lshift",
    "mod",
    "mul",
    "or",
    "pow",
    "radd",
    "rand",
    "rdivmod",
    "rfloordiv",
    "rlshift",
    "rmod",
    "rmul",
    "ror",
    "rpow",
    "rrshift",
    "rshift",
    "rsub",
    "rtruediv",
    "rxor",
    "sub",
    "truediv",
    "xor",
    "getitem",
)
_CMPOPS = ("eq", "ge", "gt", "le", "lt", "ne")
_UNOPS = ("abs", "invert", "neg", "pos")


class expression:
    """Base class for all AST expression nodes.

    Overloads Python arithmetic, bitwise, comparison, indexing (``expr[i]``),
    and call (``expr(*args)``) operators to construct AST nodes symbolically.
    """

    @staticmethod
    def _load_binops() -> None:
        for op in _BINOPS + _CMPOPS:
            setattr(
                expression,
                f"__{op}__",
                lambda self, other, _op=op: binop(_op, self, box(other)),
            )

    @staticmethod
    def _load_unops() -> None:
        for op in _UNOPS:
            setattr(expression, f"__{op}__", lambda self, _op=op: unaryop(_op, self))

    def __call__(self, *args: Any) -> callexpr:
        return callexpr(self, args)

    def __str__(self) -> str:
        raise NotImplementedError

    def __repr__(self) -> str:
        return str(self)

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        raise NotImplementedError

    def displ(self, offset: Any) -> binop:
        """Return a pointer displaced by ``offset`` elements (pointer arithmetic)."""
        return binop("displ", self, box(offset))

    def store(self, index: Any, value: Any) -> store:
        """Store ``value`` at ``self[index]`` (yields ``void_t``)."""
        return store(self, index, value)


expression._load_binops()
expression._load_unops()


class callexpr(expression):
    """Function call expression ``fun(*args)``."""

    def __init__(self, fun: expression, args: Sequence[Any]) -> None:
        self._fun = fun
        self._args = [box(arg) for arg in args]

    def __str__(self) -> str:
        return f"{self._fun}{self._args}"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_call(self._fun, self._args)


class binop(expression):
    """Binary operator expression."""

    def __init__(self, op: str, left: expression, right: expression) -> None:
        self._op = op
        self._left = left
        self._right = right

    def __str__(self) -> str:
        return f"{self._op}({self._left},{self._right})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_binary(self._op, self._left, self._right)


class unaryop(expression):
    """Unary operator expression."""

    def __init__(self, op: str, operand: expression) -> None:
        self._op = op
        self._operand = operand

    def __str__(self) -> str:
        return f"{self._op}({self._operand})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_unary(self._op, self._operand)


class variable(expression):
    """Named or auto-generated symbolic variable."""

    def __init__(self, name: str | None = None) -> None:
        self._name = name if name is not None else f"_var_${id(self)}"

    def __str__(self) -> str:
        return self._name

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_var(self._name)

    def name(self) -> str:
        return self._name


class const(expression):
    """Literal constant expression (bool, int, float, str, or bytes)."""

    def __init__(self, value: Any) -> None:
        self._value = value

    def __str__(self) -> str:
        return str(self._value)

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_const(self._value)


class condition(expression):
    """Lazy conditional expression evaluating ``on_true`` or ``on_false`` based on ``cond``."""

    def __init__(self, cond: Any, on_true: Any, on_false: Any) -> None:
        self._cond = box(cond)
        self._on_true = box(on_true)
        self._on_false = box(on_false)

    def __str__(self) -> str:
        return f"{self._cond}?{self._on_true}:{self._on_false}"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_if(self._cond, self._on_true, self._on_false)


class extern(expression):
    """External symbol declaration (C library symbol, exported JIT function, or callback)."""

    def __init__(self, name: str, return_type: ASTType, param_types: Sequence[ASTType]) -> None:
        self._name = name
        self._return_type = return_type
        self._param_types = list(param_types)

    def __str__(self) -> str:
        return f"extern {self._return_type} {self._name}({self._param_types})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_extern(self._name, self._return_type, self._param_types)


class intrinsic(expression):
    """Built-in type-overloaded intrinsic call (e.g. ``intrinsics.exp(x)``)."""

    def __init__(self, name: str, *args: Any) -> None:
        self._name = name
        self._args = [box(arg) for arg in args]

    def __str__(self) -> str:
        args_str = ", ".join(str(a) for a in self._args)
        return f"intrinsic.{self._name}({args_str})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_intrinsic(self._name, self._args)


class _IntrinsicsNamespace:
    """Namespace of built-in overloaded math/FP intrinsics (``intrinsics.*``).

    Each helper constructs an :class:`intrinsic` AST node that is overloaded on
    floating-point argument types (``float_t``, ``double_t``, etc.) and lowered
    directly to LLVM intrinsics or comparison IR without intercepting ``extern``
    symbols.
    """

    @staticmethod
    def exp(x: Any) -> intrinsic:
        """Natural exponential ``e**x`` (``llvm.exp.fXX``)."""
        return intrinsic("exp", x)

    @staticmethod
    def log(x: Any) -> intrinsic:
        """Natural logarithm ``ln(x)`` (``llvm.log.fXX``)."""
        return intrinsic("log", x)

    @staticmethod
    def maxnum(x: Any, y: Any) -> intrinsic:
        """IEEE-754 maxNum ``fmax(x, y)`` (``llvm.maxnum.fXX``); ignores a single NaN."""
        return intrinsic("maxnum", x, y)

    @staticmethod
    def minnum(x: Any, y: Any) -> intrinsic:
        """IEEE-754 minNum ``fmin(x, y)`` (``llvm.minnum.fXX``); ignores a single NaN."""
        return intrinsic("minnum", x, y)

    fmax = maxnum
    fmin = minnum

    @staticmethod
    def copysign(x: Any, y: Any) -> intrinsic:
        """Magnitude of ``x`` with the sign of ``y`` (``llvm.copysign.fXX``)."""
        return intrinsic("copysign", x, y)

    @staticmethod
    def isnan(x: Any) -> intrinsic:
        """Return ``bool_t`` indicating whether ``x`` is NaN."""
        return intrinsic("isnan", x)

    @staticmethod
    def isinf(x: Any) -> intrinsic:
        """Return ``bool_t`` indicating whether ``x`` is ``+inf`` or ``-inf``."""
        return intrinsic("isinf", x)


intrinsics = _IntrinsicsNamespace()


class function(expression):
    """Named exported LLVM function definition (supports recursion and cross-unit linking)."""

    def __init__(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> None:
        self._name = name
        self._params = list(params)
        self._param_types = list(param_types)
        self._var_types = list(zip(self._params, self._param_types, strict=True))
        self._expr = expr

    def __str__(self) -> str:
        return f"function {self._name}({self._var_types},{self._expr})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_func(self._name, self._params, self._param_types, self._expr)


class lamb(expression):
    """Internal module-level anonymous function (does not capture outer local variables)."""

    def __init__(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> None:
        self._params = list(params)
        self._param_types = list(param_types)
        self._var_types = list(zip(self._params, self._param_types, strict=True))
        self._expr = expr

    def __str__(self) -> str:
        return f"lamb({self._var_types},{self._expr})"

    def _accept(self, visitor: ASTVisitor[T], fix_var_name: str | None = None) -> T:
        return visitor.visit_lambda(
            self._params, self._param_types, self._expr, fix_var_name=fix_var_name
        )

    def lamb_int(self) -> tuple[list[tuple[variable, ASTType]], expression]:
        return (self._var_types, self._expr)


class fix(expression):
    """Fixed-point combinator binding ``var`` recursively to a ``lamb`` definition."""

    def __init__(self, var: variable, expr: expression) -> None:
        self._var = var.name()
        self._expr = expr

    def __str__(self) -> str:
        return f"fix({self._var},{self._expr})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_fix(self._var, self._expr)


class struct_val(expression):
    """Construct a multi-value anonymous ``struct`` from ``elements``."""

    def __init__(self, *elements: Any) -> None:
        self._elements = [box(el) for el in elements]

    def __str__(self) -> str:
        return f"struct_val({','.join(str(e) for e in self._elements)})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_struct_val(self._elements)


class monad_ok(expression):
    """Generic success/present constructor for a registered ``monad_family``."""

    def __init__(self, monad_family: str, value: Any = None) -> None:
        self._monad_family = monad_family
        self._value = box(value) if value is not None else None

    def __str__(self) -> str:
        inner = "" if self._value is None else str(self._value)
        return f"{self._monad_family}.ok({inner})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_monad_ok(self._monad_family, self._value)


class monad_err(expression):
    """Generic failure/empty constructor for a registered ``monad_family``."""

    def __init__(
        self,
        monad_family: str,
        code: Any = None,
        value_type: ASTType | None = None,
    ) -> None:
        self._monad_family = monad_family
        self._code = box(code) if code is not None else None
        self._value_type = value_type

    def __str__(self) -> str:
        parts = []
        if self._code is not None:
            parts.append(str(self._code))
        if self._value_type is not None:
            parts.append(str(self._value_type))
        return f"{self._monad_family}.err({','.join(parts)})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_monad_err(self._monad_family, self._code, self._value_type)


def ok(value: Any = None) -> monad_ok:
    """Construct a successful ``StatusOr`` value (or ``StatusOr[void_t]`` when omitted)."""
    return monad_ok("StatusOr", value)


def err(code: Any, value_type: ASTType | None = None) -> monad_err:
    """Construct a failed ``StatusOr`` with non-zero int32 ``code`` and optional ``value_type``."""
    return monad_err("StatusOr", code=code, value_type=value_type)


def just(value: Any = None) -> monad_ok:
    """Construct a present ``Maybe`` value (or ``Maybe[void_t]`` if ``value`` is omitted)."""
    return monad_ok("Maybe", value)


def nothing(value_type: ASTType | None = None) -> monad_err:
    """Construct an empty ``Maybe`` with optional ``value_type``."""
    return monad_err("Maybe", code=None, value_type=value_type)


LetTarget = variable | tuple[variable, ...] | None


class let(expression):
    """Local binding, monadic bind (``>>=``), or tuple destructuring expression.

    - ``let(x, rhs, body)``: binds scalar/struct ``rhs`` to ``x``, or unwraps monadic
      ``rhs`` (short-circuiting on failure within a function of the same monad family).
    - ``let(None, rhs, body)``: sequences ``void_t`` or monadic ``rhs``, discarding its payload.
    - ``let((f0, f1, ...), rhs, body)``: explicitly destructures any ``struct`` or ``MonadType``.
    """

    def __init__(self, target: LetTarget, rhs: Any, body: Any) -> None:
        if target is not None and not isinstance(target, (variable, tuple)):
            raise TypeError("let target must be a variable, a tuple of variables, or None")
        if isinstance(target, tuple) and not all(isinstance(v, variable) for v in target):
            raise TypeError("let destructuring target must contain only variables")
        self._target = target
        self._rhs = box(rhs)
        self._body = box(body)

    def __str__(self) -> str:
        return f"let({self._target}={self._rhs} in {self._body})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_let(self._target, self._rhs, self._body)


class store(expression):
    """Write ``value`` to ``ptr[index]`` on a mutable ``pointer(T)`` (type ``void_t``)."""

    def __init__(self, ptr: Any, index: Any, value: Any) -> None:
        self._ptr = box(ptr)
        self._index = box(index)
        self._value = box(value)

    def __str__(self) -> str:
        return f"store({self._ptr}[{self._index}]={self._value})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_store(self._ptr, self._index, self._value)


def do(*steps: Any) -> expression:
    """Desugar a sequence of (target, rhs) bindings and expressions into nested let()."""
    if not steps:
        raise ValueError("do() requires at least one expression")
    result = box(steps[-1])
    for step in reversed(steps[:-1]):
        if isinstance(step, tuple) and len(step) == 2:
            target, rhs = step
            result = let(target, rhs, result)
        else:
            result = let(None, step, result)
    return result


def box(expr: Any) -> expression:
    """Wrap Python literals in ``const(...)`` while passing ``expression`` nodes through."""
    if isinstance(expr, expression):
        return expr
    return const(expr)


class ASTVisitor(Generic[T]):
    """Generic visitor interface for ``expression`` AST nodes."""

    def visit_const(self, value: Any) -> T:
        raise NotImplementedError

    def visit_var(self, name: str) -> T:
        raise NotImplementedError

    def visit_unary(self, op: str, operand: expression) -> T:
        raise NotImplementedError

    def visit_binary(self, op: str, left: expression, right: expression) -> T:
        raise NotImplementedError

    def visit_if(self, cond: expression, on_true: expression, on_false: expression) -> T:
        raise NotImplementedError

    def visit_fix(self, var_name: str, expr: expression) -> T:
        raise NotImplementedError

    def visit_extern(self, name: str, return_type: ASTType, param_types: Sequence[ASTType]) -> T:
        raise NotImplementedError

    def visit_func(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> T:
        raise NotImplementedError

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> T:
        raise NotImplementedError

    def visit_call(self, fun: expression, args: Sequence[expression]) -> T:
        raise NotImplementedError

    def visit_struct_val(self, elements: Sequence[expression]) -> T:
        raise NotImplementedError

    def visit_monad_ok(self, monad_family: str, value: expression | None) -> T:
        raise NotImplementedError

    def visit_monad_err(
        self,
        monad_family: str,
        code: expression | None,
        value_type: ASTType | None,
    ) -> T:
        raise NotImplementedError

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> T:
        raise NotImplementedError

    def visit_store(self, ptr: expression, index: expression, value: expression) -> T:
        raise NotImplementedError

    def visit_intrinsic(self, name: str, args: Sequence[expression]) -> T:
        raise NotImplementedError


class _EvalMonadVal:
    def __init__(
        self,
        monad_family: str,
        is_ok: bool,
        fields: tuple[Any, ...],
        value: Any,
        has_value_type: bool = True,
    ) -> None:
        self.monad_family = monad_family
        self.is_ok = is_ok
        self.fields = fields
        self.value = value
        self.has_value_type = has_value_type

    def __repr__(self) -> str:
        return f"{self.monad_family}{self.fields}"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, _EvalMonadVal):
            return NotImplemented
        return (
            self.monad_family == other.monad_family
            and self.is_ok == other.is_ok
            and self.fields == other.fields
        )


class EvalVisitor(ASTVisitor[Any]):
    """Pure-Python AST evaluation visitor backing ``evaluate()``."""

    def __init__(self, env: Mapping[str, Any], ops: dict[str, Callable[..., Any]]) -> None:
        self.env: dict[str, Any] = dict(env)
        self.ops = ops

    def new_scope(self, assignments: Iterable[tuple[str, Any]]) -> EvalVisitor:
        child = EvalVisitor(self.env.copy(), self.ops)
        for name, val in assignments:
            child.env[name] = val
        return child

    def __str__(self) -> str:
        return f"scope({self.env},{self.ops})"

    def visit_const(self, value: Any) -> Any:
        return value

    def visit_var(self, name: str) -> Any:
        return self.env[name]

    def visit_unary(self, op: str, operand: expression) -> Any:
        return self.ops[op](operand._accept(self))

    def visit_binary(self, op: str, left: expression, right: expression) -> Any:
        return self.ops[op](left._accept(self), right._accept(self))

    def visit_if(self, cond: expression, on_true: expression, on_false: expression) -> Any:
        return on_true._accept(self) if cond._accept(self) else on_false._accept(self)

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> Callable[..., Any]:
        param_names = [v.name() for v in params]

        def fn(*args: Any) -> Any:
            coerced = [t(a) for t, a in zip(param_types, args, strict=True)]
            return expr._accept(self.new_scope(zip(param_names, coerced, strict=True)))

        return fn

    def visit_extern(self, name: str, return_type: ASTType, param_types: Sequence[ASTType]) -> Any:
        return self.ops[f"$ext.{name}"]

    def visit_func(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> Callable[..., Any]:
        # Imperfect emulation: cannot export function definition
        fun = self.visit_lambda(params, param_types, expr)
        self.ops[f"$ext.{name}"] = fun
        return fun

    def visit_fix(self, var_name: str, expr: expression) -> Callable[..., Any]:
        revisitor = EvalVisitor(self.env.copy(), self.ops)
        revisitor.env[var_name] = lambda *args: expr._accept(revisitor)(*args)
        return revisitor.env[var_name]

    def visit_call(self, fun: expression, args: Sequence[expression]) -> Any:
        return self.ops["call"](fun._accept(self), (arg._accept(self) for arg in args))

    def visit_struct_val(self, elements: Sequence[expression]) -> tuple[Any, ...]:
        return tuple(el._accept(self) for el in elements)

    def visit_monad_ok(self, monad_family: str, value: expression | None) -> _EvalMonadVal:
        val = None if value is None else value._accept(self)
        if monad_family == "StatusOr":
            fields: tuple[Any, ...] = (0,) if value is None else (0, val)
            return _EvalMonadVal(monad_family, True, fields, val)
        if monad_family == "Maybe":
            fields = (True,) if value is None else (True, val)
            return _EvalMonadVal(monad_family, True, fields, val)
        raise TypeError(f"Unsupported monad family: {monad_family}")

    def visit_monad_err(
        self,
        monad_family: str,
        code: expression | None,
        value_type: ASTType | None,
    ) -> _EvalMonadVal:
        has_vt = value_type is not None
        if monad_family == "StatusOr":
            raw_code = 1 if code is None else int32_t(code._accept(self))
            status_code = 1 if raw_code == 0 else raw_code
            fields: tuple[Any, ...] = (
                (status_code,) if value_type is void_t else (status_code, None)
            )
            return _EvalMonadVal(monad_family, False, fields, None, has_value_type=has_vt)
        if monad_family == "Maybe":
            fields = (False,) if value_type is void_t else (False, None)
            return _EvalMonadVal(monad_family, False, fields, None, has_value_type=has_vt)
        raise TypeError(f"Unsupported monad family: {monad_family}")

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> Any:
        val = rhs._accept(self)
        if isinstance(target, tuple):
            if isinstance(val, _EvalMonadVal):
                if not val.has_value_type and len(target) in (1, 2):
                    fields: tuple[Any, ...] = (
                        (val.fields[0],) if len(target) == 1 else (val.fields[0], None)
                    )
                else:
                    fields = val.fields
            else:
                fields = val
            if len(fields) != len(target):
                raise TypeError(
                    f"Cannot destructure {len(fields)} fields into {len(target)} variables"
                )
            scope = self.new_scope(
                zip((v.name() for v in target), fields, strict=True),
            )
            return body._accept(scope)
        if isinstance(val, _EvalMonadVal):
            if not val.is_ok:
                return val
            if target is None:
                return body._accept(self)
            return body._accept(self.new_scope([(target.name(), val.value)]))
        if target is None:
            return body._accept(self)
        return body._accept(self.new_scope([(target.name(), val)]))

    def visit_store(self, ptr: expression, index: expression, value: expression) -> None:
        arr = ptr._accept(self)
        idx = index._accept(self)
        val = value._accept(self)
        arr[idx] = val
        return None

    def visit_intrinsic(self, name: str, args: Sequence[expression]) -> Any:
        fn = self.ops.get(f"$intr.{name}") or _INTRINSIC_PY_OPS.get(name)
        if fn is None:
            raise ValueError(f"Unknown intrinsic: {name!r}")
        return fn(*(arg._accept(self) for arg in args))


def _eval_maxnum(a: Any, b: Any) -> float:
    fa, fb = float(a), float(b)
    if math.isnan(fa):
        return fb
    if math.isnan(fb):
        return fa
    return fa if fa >= fb else fb


def _eval_minnum(a: Any, b: Any) -> float:
    fa, fb = float(a), float(b)
    if math.isnan(fa):
        return fb
    if math.isnan(fb):
        return fa
    return fa if fa <= fb else fb


_INTRINSIC_PY_OPS: dict[str, Callable[..., Any]] = {
    "exp": lambda x: math.exp(float(x)),
    "log": lambda x: math.log(float(x)),
    "maxnum": _eval_maxnum,
    "minnum": _eval_minnum,
    "fmax": _eval_maxnum,
    "fmin": _eval_minnum,
    "copysign": lambda x, y: math.copysign(float(x), float(y)),
    "isnan": lambda x: math.isnan(float(x)),
    "isinf": lambda x: math.isinf(float(x)),
}


PYTHON_OPS: dict[str, Callable[..., Any]] = {
    "add": lambda x, y: x + y,
    "and": lambda x, y: x and y,
    "div": lambda x, y: x / y,
    "divmod": lambda x, y: divmod(x, y),
    "floordiv": lambda x, y: x // y,
    "lshift": lambda x, y: x << y,
    "mod": lambda x, y: x % y,
    "mul": lambda x, y: x * y,
    "or": lambda x, y: x or y,
    "pow": lambda x, y: x**y,
    "rshift": lambda x, y: x >> y,
    "sub": lambda x, y: x - y,
    "truediv": lambda x, y: x / y,
    "xor": lambda x, y: x ^ y,
    "radd": lambda y, x: x + y,
    "rand": lambda y, x: x and y,
    "rdiv": lambda y, x: x / y,
    "rdivmod": lambda y, x: divmod(x, y),
    "rfloordiv": lambda y, x: x // y,
    "rlshift": lambda y, x: x << y,
    "rmod": lambda y, x: x % y,
    "rmul": lambda y, x: x * y,
    "ror": lambda y, x: x or y,
    "rpow": lambda y, x: x**y,
    "rrshift": lambda y, x: x >> y,
    "rsub": lambda y, x: x - y,
    "rtruediv": lambda y, x: x / y,
    "rxor": lambda y, x: x ^ y,
    "getitem": lambda x, y: x[y],
    "call": lambda x, y: x(*y),
    "eq": lambda x, y: x == y,
    "ge": lambda x, y: x >= y,
    "gt": lambda x, y: x > y,
    "le": lambda x, y: x <= y,
    "lt": lambda x, y: x < y,
    "ne": lambda x, y: x != y,
    "invert": lambda x: ~x,
    "abs": lambda x: abs(x),
    "neg": lambda x: -x,
    "pos": lambda x: +x,
}


def evaluate(
    expr: expression,
    env: Mapping[str, Any],
    ops: dict[str, Callable[..., Any]] | None = None,
) -> Any:
    """Pure-Python reference interpreter for ``py_llvm_compile`` AST expressions."""
    active_ops = PYTHON_OPS.copy() if ops is None else ops
    return expr._accept(EvalVisitor(env, active_ops))


class TypeVisitor(Generic[T]):
    """Generic visitor interface for ``ASTType`` nodes."""

    def integer(self, bits: int, signed: bool = True) -> T:
        raise NotImplementedError

    def real(self, bits: int) -> T:
        raise NotImplementedError

    def pointer(self, elem_type: ASTType, readonly: bool = False) -> T:
        raise NotImplementedError

    def cstring(self) -> T:
        raise NotImplementedError

    def array(self, elem_type: ASTType, length: int) -> T:
        raise NotImplementedError

    def struct(self, field_types: Sequence[ASTType]) -> T:
        raise NotImplementedError

    def void(self) -> T:
        raise NotImplementedError

    def monad(self, monad_type: MonadType) -> T:
        raise NotImplementedError

    def func(self, return_type: ASTType, param_types: Sequence[ASTType]) -> T:
        raise NotImplementedError

    def internal_func(self, return_type: ASTType, param_types: Sequence[ASTType]) -> T:
        return self.func(return_type, param_types)


class ASTType:
    """Base class for all frontend types in ``py_llvm_compile``."""

    def __call__(self, value: Any) -> Any:
        return value

    def __str__(self) -> str:
        return "type"

    def __repr__(self) -> str:
        return str(self)

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        raise NotImplementedError


class integer(ASTType):
    """Signed or unsigned fixed-width two's-complement integer type (or 1-bit ``bool_t``)."""

    def __init__(self, bits: int = 32, signed: bool = True) -> None:
        self.bits = bits
        self.signed = False if bits == 1 else signed

    def __call__(self, value: Any) -> int:
        if self.bits == 1:
            return 1 if value else 0
        masked = int(value) & ((1 << self.bits) - 1)
        if not self.signed:
            return masked
        sign_bit = 1 << (self.bits - 1)
        return (masked ^ sign_bit) - sign_bit

    def __str__(self) -> str:
        if self.bits == 1:
            return "bool_t"
        prefix = "int" if self.signed else "uint"
        return f"{prefix}{self.bits}_t"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, integer):
            return NotImplemented
        return self.bits == other.bits and self.signed == other.signed

    def __hash__(self) -> int:
        return hash((integer, self.bits, self.signed))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.integer(self.bits, self.signed)


class real(ASTType):
    """IEEE-754 floating-point type (32-bit ``float_t`` or 64-bit ``double_t``)."""

    def __init__(self, bits: int = 64) -> None:
        self.bits = bits

    def __call__(self, value: Any) -> float:
        return float(value)

    def __str__(self) -> str:
        if self.bits == 32:
            return "float_t"
        if self.bits == 64:
            return "double_t"
        return f"real_{self.bits}_t"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, real):
            return NotImplemented
        return self.bits == other.bits

    def __hash__(self) -> int:
        return hash((real, self.bits))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.real(self.bits)


class pointer(ASTType):
    """Typed raw pointer ``T*`` (mutable by default, or read-only when ``readonly=True``)."""

    def __init__(self, pointee: ASTType, readonly: bool = False) -> None:
        self.element = pointee
        self.readonly = readonly

    def __str__(self) -> str:
        if self.readonly:
            return f"const {self.element}*"
        return f"{self.element}*"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, pointer):
            return NotImplemented
        return self.element == other.element and self.readonly == other.readonly

    def __hash__(self) -> int:
        return hash((pointer, self.element, self.readonly))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.pointer(self.element, self.readonly)


def const_pointer(pointee: ASTType) -> pointer:
    """Read-only pointer ``const T*`` (accepts read-only buffers; rejects ``store()``)."""
    return pointer(pointee, readonly=True)


class _CStringType(ASTType):
    def __str__(self) -> str:
        return "cstring"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _CStringType)

    def __hash__(self) -> int:
        return hash(_CStringType)

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.cstring()


class array(ASTType):
    """Fixed-length homogeneous array type ``T[length]``."""

    def __init__(self, element: ASTType, length: int) -> None:
        self.element = element
        self.length = length

    def __str__(self) -> str:
        return f"{self.element}[{self.length}]"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, array):
            return NotImplemented
        return self.element == other.element and self.length == other.length

    def __hash__(self) -> int:
        return hash((array, self.element, self.length))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.array(self.element, self.length)


class struct(ASTType):
    """Anonymous aggregate type ``{T0, T1, ...}`` marshaled as Python tuples across C-ABI."""

    def __init__(self, field_types: Sequence[ASTType]) -> None:
        self.types = list(field_types)

    def __call__(self, values: Iterable[Any]) -> list[Any]:
        return [t(x) for x, t in zip(values, self.types, strict=True)]

    def __str__(self) -> str:
        return str(self.types)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, struct):
            return NotImplemented
        return self.types == other.types

    def __hash__(self) -> int:
        return hash((struct, tuple(self.types)))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.struct(self.types)


class _VoidType(ASTType):
    def __str__(self) -> str:
        return "void_t"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _VoidType)

    def __hash__(self) -> int:
        return hash(_VoidType)

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.void()


class _UnresolvedPayloadType(ASTType):
    def __str__(self) -> str:
        return "_unresolved_t"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _UnresolvedPayloadType)

    def __hash__(self) -> int:
        return hash(_UnresolvedPayloadType)


class func_type(ASTType):
    """First-class C-ABI / Python callback function pointer type."""

    def __init__(self, return_type: ASTType, param_types: Sequence[ASTType]) -> None:
        self.return_type = return_type
        self.param_types = tuple(param_types)

    def __str__(self) -> str:
        return f"func_type({self.return_type}, {list(self.param_types)})"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, func_type):
            return NotImplemented
        return self.return_type == other.return_type and self.param_types == other.param_types

    def __hash__(self) -> int:
        return hash((func_type, self.return_type, self.param_types))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.func(self.return_type, self.param_types)


class _InternalFuncType(ASTType):
    def __init__(self, return_type: ASTType, param_types: Sequence[ASTType]) -> None:
        self.return_type = return_type
        self.param_types = tuple(param_types)

    def __str__(self) -> str:
        return f"fn({list(self.param_types)})->{self.return_type}"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, _InternalFuncType):
            return NotImplemented
        return self.return_type == other.return_type and self.param_types == other.param_types

    def __hash__(self) -> int:
        return hash((_InternalFuncType, self.return_type, self.param_types))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.internal_func(self.return_type, self.param_types)


void_t = _VoidType()
_unresolved_t = _UnresolvedPayloadType()
bool_t = integer(1, signed=False)
int8_t = integer(8, signed=True)
int16_t = integer(16, signed=True)
int32_t = integer(32, signed=True)
int64_t = integer(64, signed=True)
uint8_t = integer(8, signed=False)
uint16_t = integer(16, signed=False)
uint32_t = integer(32, signed=False)
uint64_t = integer(64, signed=False)
status_t = int32_t
float_t = real(32)
double_t = real(64)
cstring = _CStringType()


class MonadType(ASTType):
    """Nominal tagged-struct type supporting monadic ``let`` short-circuit propagation."""

    monad_family: str
    value_type: ASTType
    fields: list[ASTType]

    def __init__(
        self,
        monad_family: str,
        value_type: ASTType,
        fields: Sequence[ASTType],
    ) -> None:
        self.monad_family = monad_family
        self.value_type = value_type
        self.fields = list(fields)

    @property
    def is_void_payload(self) -> bool:
        return isinstance(self.value_type, (_VoidType, _UnresolvedPayloadType))

    @property
    def is_unresolved_payload(self) -> bool:
        return isinstance(self.value_type, _UnresolvedPayloadType)

    def __str__(self) -> str:
        return f"{self.monad_family}[{self.value_type}]"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, MonadType):
            return NotImplemented
        return self.monad_family == other.monad_family and self.value_type == other.value_type

    def __hash__(self) -> int:
        return hash((MonadType, self.monad_family, self.value_type))

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.monad(self)


class status_or(MonadType):
    """Fallible result monad ``StatusOr[T]`` carrying ``int32_t`` status (0 == OK) and payload."""

    def __init__(self, value_type: ASTType = void_t) -> None:
        is_empty = isinstance(value_type, (_VoidType, _UnresolvedPayloadType))
        fields = [status_t] if is_empty else [status_t, value_type]
        super().__init__("StatusOr", value_type, fields)


class maybe(MonadType):
    """Optional result monad ``Maybe[T]`` carrying ``bool_t`` presence flag and payload."""

    def __init__(self, value_type: ASTType = void_t) -> None:
        is_empty = isinstance(value_type, (_VoidType, _UnresolvedPayloadType))
        fields = [bool_t] if is_empty else [bool_t, value_type]
        super().__init__("Maybe", value_type, fields)
