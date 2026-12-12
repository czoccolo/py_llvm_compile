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
        return binop("displ", self, box(offset))


expression._load_binops()
expression._load_unops()


class callexpr(expression):
    def __init__(self, fun: expression, args: Sequence[Any]) -> None:
        self._fun = fun
        self._args = [box(arg) for arg in args]

    def __str__(self) -> str:
        return f"{self._fun}{self._args}"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_call(self._fun, self._args)


class binop(expression):
    def __init__(self, op: str, left: expression, right: expression) -> None:
        self._op = op
        self._left = left
        self._right = right

    def __str__(self) -> str:
        return f"{self._op}({self._left},{self._right})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_binary(self._op, self._left, self._right)


class unaryop(expression):
    def __init__(self, op: str, operand: expression) -> None:
        self._op = op
        self._operand = operand

    def __str__(self) -> str:
        return f"{self._op}({self._operand})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_unary(self._op, self._operand)


class variable(expression):
    def __init__(self, name: str | None = None) -> None:
        self._name = name if name is not None else f"_var_${id(self)}"

    def __str__(self) -> str:
        return self._name

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_var(self._name)

    def name(self) -> str:
        return self._name


class const(expression):
    def __init__(self, value: Any) -> None:
        self._value = value

    def __str__(self) -> str:
        return str(self._value)

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_const(self._value)


class condition(expression):
    def __init__(self, cond: Any, on_true: Any, on_false: Any) -> None:
        self._cond = box(cond)
        self._on_true = box(on_true)
        self._on_false = box(on_false)

    def __str__(self) -> str:
        return f"{self._cond}?{self._on_true}:{self._on_false}"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_if(self._cond, self._on_true, self._on_false)


class extern(expression):
    def __init__(self, name: str, return_type: ASTType, param_types: Sequence[ASTType]) -> None:
        self._name = name
        self._return_type = return_type
        self._param_types = list(param_types)

    def __str__(self) -> str:
        return f"extern {self._return_type} {self._name}({self._param_types})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_extern(self._name, self._return_type, self._param_types)


class function(expression):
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
    def __init__(self, var: variable, expr: expression) -> None:
        self._var = var.name()
        self._expr = expr

    def __str__(self) -> str:
        return f"fix({self._var},{self._expr})"

    def _accept(self, visitor: ASTVisitor[T]) -> T:
        return visitor.visit_fix(self._var, self._expr)


def box(expr: Any) -> expression:
    if isinstance(expr, expression):
        return expr
    return const(expr)


class ASTVisitor(Generic[T]):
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


class EvalVisitor(ASTVisitor[Any]):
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
    active_ops = PYTHON_OPS.copy() if ops is None else ops
    return expr._accept(EvalVisitor(env, active_ops))


class TypeVisitor(Generic[T]):
    def integer(self, bits: int) -> T:
        raise NotImplementedError

    def real(self, bits: int) -> T:
        raise NotImplementedError

    def pointer(self, elem_type: ASTType) -> T:
        raise NotImplementedError

    def array(self, elem_type: ASTType, length: int) -> T:
        raise NotImplementedError

    def struct(self, field_types: Sequence[ASTType]) -> T:
        raise NotImplementedError


class ASTType:
    def __call__(self, value: Any) -> Any:
        return value

    def __str__(self) -> str:
        return "type"

    def __repr__(self) -> str:
        return str(self)

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        raise NotImplementedError


class integer(ASTType):
    def __init__(self, bits: int = 32) -> None:
        self.bits = bits

    def __call__(self, value: Any) -> int:
        if self.bits == 1:
            return 1 if value else 0
        return int(value) & ((1 << self.bits) - 1)

    def __str__(self) -> str:
        return "bool_t" if self.bits == 1 else f"int{self.bits}_t"

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.integer(self.bits)


class real(ASTType):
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

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.real(self.bits)


class pointer(ASTType):
    def __init__(self, pointee: ASTType) -> None:
        self.element = pointee

    def __str__(self) -> str:
        return f"{self.element}*"

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.pointer(self.element)


class array(ASTType):
    def __init__(self, element: ASTType, length: int) -> None:
        self.element = element
        self.length = length

    def __str__(self) -> str:
        return f"{self.element}[{self.length}]"

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.array(self.element, self.length)


class struct(ASTType):
    def __init__(self, field_types: Sequence[ASTType]) -> None:
        self.types = list(field_types)

    def __call__(self, values: Iterable[Any]) -> list[Any]:
        return [t(x) for x, t in zip(values, self.types, strict=True)]

    def __str__(self) -> str:
        return str(self.types)

    def _accept(self, visitor: TypeVisitor[T]) -> T:
        return visitor.struct(self.types)


bool_t = integer(1)
int8_t = integer(8)
int32_t = integer(32)
int64_t = integer(64)
float_t = real(32)
double_t = real(64)
cstring = pointer(int8_t)
