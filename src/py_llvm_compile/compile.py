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
from dataclasses import dataclass
from typing import Any

import llvmlite.ir as ir

from .ast import (
    ASTType,
    ASTVisitor,
    LetTarget,
    MonadType,
    _CStringType,
    _InternalFuncType,
    _unresolved_t,
    _UnresolvedPayloadType,
    _VoidType,
    array,
    bool_t,
    const,
    double_t,
    expression,
    extern,
    fix,
    func_type,
    function,
    int8_t,
    int64_t,
    integer,
    lamb,
    pointer,
    real,
    struct,
    uint64_t,
    variable,
    void_t,
)
from .llvm_w import (
    ASTToLLVMTypeVisitor,
    CompilationUnit,
    CompiledFunction,
    CompiledOrderedFunction,
    EnhancedBuilder,
    LLVMContext,
    LLVMType,
    _needs_c_abi_trampoline,
    ast2llvm_type,
    get_monad_descriptor,
    llvm_rt_value,
    llvm_type_fun,
    py_const_ast_type,
)

__all__ = [
    "ASTToLLVMTypeVisitor",
    "CompileVisitor",
    "Compiler",
    "TypeDeductionVisitor",
    "ast2llvm_type",
    "llvm_compile",
    "llvm_compile_closed",
    "llvm_compile_ordered",
    "llvm_dump_module",
]


def _make_monad_ast_type(family: str, value_type: ASTType) -> MonadType:
    desc = get_monad_descriptor(family)
    tag_t = desc.resolved_tag_ast_type
    is_empty = isinstance(value_type, (_VoidType, _UnresolvedPayloadType))
    fields = [tag_t] if is_empty else [tag_t, value_type]
    return MonadType(family, value_type, fields)


def _is_ast_number(t: ASTType) -> bool:
    return isinstance(t, (integer, real))


def _is_ast_struct_or_monad(t: ASTType) -> bool:
    return isinstance(t, (struct, MonadType))


def _is_ast_indexable(t: ASTType) -> bool:
    return isinstance(t, (pointer, array, _CStringType))


def _ast_elem_type(t: ASTType) -> ASTType:
    if isinstance(t, (pointer, array)):
        return t.element
    if isinstance(t, _CStringType):
        return int8_t
    raise TypeError(f"Type {t} is not a pointer or array")


def _reject_struct_in_expr(t: ASTType | None) -> None:
    if t is not None and _is_ast_struct_or_monad(t):
        raise TypeError(
            "Struct/Monad values cannot be used directly in expressions; "
            "bind or destructure them with let()"
        )
    if isinstance(t, _VoidType):
        raise TypeError("Void values cannot be used directly in expressions")


def _normalize_return_ast_type(t: ASTType) -> ASTType:
    if isinstance(t, MonadType) and t.is_unresolved_payload:
        return _make_monad_ast_type(t.monad_family, void_t)
    return t


def _ast_type_promote(t1: ASTType, t2: ASTType) -> ASTType:
    if t1 == t2:
        return t1
    if isinstance(t1, integer) and isinstance(t2, integer):
        if t1.bits == 1:
            return t2
        if t2.bits == 1:
            return t1
        if t1.signed == t2.signed:
            return t1 if t1.bits >= t2.bits else t2
        s_t = t1 if t1.signed else t2
        u_t = t2 if t1.signed else t1
        return s_t if s_t.bits > u_t.bits else u_t
    if _is_ast_number(t1) and _is_ast_number(t2):
        return double_t
    if isinstance(t1, array) and isinstance(t2, array) and t1.length == t2.length:
        return array(_ast_type_promote(t1.element, t2.element), t1.length)
    if isinstance(t1, pointer) and isinstance(t2, pointer) and t1.element == t2.element:
        return pointer(t1.element, readonly=(t1.readonly or t2.readonly))
    if isinstance(t1, _CStringType) and isinstance(t2, pointer) and t2.element == int8_t:
        return pointer(int8_t, readonly=True)
    if isinstance(t2, _CStringType) and isinstance(t1, pointer) and t1.element == int8_t:
        return pointer(int8_t, readonly=True)
    raise TypeError(f"Cannot unify incompatible types {t1} and {t2}")


def _can_coerce_ast_type(src: ASTType, dst: ASTType) -> bool:
    if src == dst:
        return True
    if _is_ast_number(src) and _is_ast_number(dst):
        return True
    if isinstance(dst, integer) and dst.bits == 1 and isinstance(src, (pointer, _CStringType)):
        return True
    if isinstance(dst, pointer):
        if isinstance(src, pointer) and dst.element == src.element:
            return not (src.readonly and not dst.readonly)
        if (
            isinstance(src, _CStringType)
            and dst.readonly
            and isinstance(dst.element, integer)
            and dst.element.bits == 8
        ):
            return True
        if isinstance(src, array) and dst.readonly:
            if dst.element == src.element:
                return True
            if isinstance(dst.element, integer) and dst.element.bits == 8 and src.element == int8_t:
                return True
        return False
    if isinstance(dst, _CStringType):
        return isinstance(src, array) and src.element == int8_t
    if isinstance(src, MonadType) and isinstance(dst, MonadType):
        if src.monad_family != dst.monad_family:
            return False
        if src.is_unresolved_payload:
            return True
        if isinstance(src.value_type, _VoidType) or isinstance(dst.value_type, _VoidType):
            return False
        return _can_coerce_ast_type(src.value_type, dst.value_type)
    if isinstance(src, struct) and isinstance(dst, struct) and len(src.types) == len(dst.types):
        return all(_can_coerce_ast_type(s, d) for s, d in zip(src.types, dst.types, strict=True))
    if isinstance(dst, func_type) and isinstance(src, _InternalFuncType):
        return dst.return_type == src.return_type and dst.param_types == src.param_types
    return False


def _unify_ast_types(t1: ASTType | None, t2: ASTType | None) -> ASTType | None:
    if t1 is None:
        return t2
    if t2 is None:
        return t1
    if t1 == t2:
        return t1
    if isinstance(t1, MonadType) or isinstance(t2, MonadType):
        if (
            not isinstance(t1, MonadType)
            or not isinstance(t2, MonadType)
            or t1.monad_family != t2.monad_family
        ):
            raise TypeError(f"Cannot unify incompatible types {t1} and {t2}")
        if t1.is_unresolved_payload:
            return t2
        if t2.is_unresolved_payload:
            return t1
        if isinstance(t1.value_type, _VoidType) or isinstance(t2.value_type, _VoidType):
            raise TypeError(f"Cannot unify incompatible types {t1} and {t2}")
        promoted_val = _unify_ast_types(t1.value_type, t2.value_type)
        assert promoted_val is not None
        return _make_monad_ast_type(t1.monad_family, promoted_val)
    if isinstance(t1, struct) and isinstance(t2, struct) and len(t1.types) == len(t2.types):
        elem_types: list[ASTType] = []
        for e1, e2 in zip(t1.types, t2.types, strict=True):
            unified = _unify_ast_types(e1, e2)
            assert unified is not None
            elem_types.append(unified)
        return struct(elem_types)
    if _is_ast_struct_or_monad(t1) or _is_ast_struct_or_monad(t2):
        raise TypeError(f"Cannot unify incompatible struct types {t1} and {t2}")
    if (
        isinstance(t1, (func_type, _InternalFuncType))
        and isinstance(t2, (func_type, _InternalFuncType))
        and t1.return_type == t2.return_type
        and t1.param_types == t2.param_types
    ):
        return func_type(t1.return_type, t1.param_types)
    return _ast_type_promote(t1, t2)


def type_1_op(op: str, ast_t: ASTType | None) -> ASTType | None:
    _reject_struct_in_expr(ast_t)
    return ast_t


def type_2_op(op: str, ast_t1: ASTType | None, ast_t2: ASTType | None) -> ASTType | None:
    _reject_struct_in_expr(ast_t1)
    _reject_struct_in_expr(ast_t2)
    if ast_t1 is None:
        return None if op in ("getitem", "displ", "divmod", "rdivmod") else ast_t2
    if ast_t2 is None:
        if op == "getitem":
            return _ast_elem_type(ast_t1)
        if op == "displ":
            return ast_t1
        if op in ("divmod", "rdivmod"):
            return None
        return ast_t1
    if op in ("eq", "ge", "gt", "le", "lt", "ne"):
        _ast_type_promote(ast_t1, ast_t2)
        return bool_t
    if op == "getitem":
        if not _is_ast_number(ast_t2):
            raise TypeError(f"Index must be numeric, got {ast_t2}")
        return _ast_elem_type(ast_t1)
    if op == "displ":
        if not isinstance(ast_t1, (pointer, _CStringType)):
            raise TypeError(f"displ requires a pointer, got {ast_t1}")
        if not _is_ast_number(ast_t2):
            raise TypeError(f"displ offset must be numeric, got {ast_t2}")
        return ast_t1
    if op in ("truediv", "rtruediv", "pow", "rpow"):
        return double_t
    if op in ("divmod", "rdivmod"):
        promoted = _ast_type_promote(ast_t1, ast_t2)
        return struct([promoted, promoted])
    return _ast_type_promote(ast_t1, ast_t2)


def _is_global_expr(expr: expression, global_vars: set[str]) -> bool:
    return isinstance(expr, (extern, function, lamb, fix)) or (
        isinstance(expr, variable) and expr.name() in global_vars
    )


def _infer_fixed_point(
    type_v: TypeDeductionVisitor,
    var_name: str,
    step_fn: Callable[[TypeDeductionVisitor], ASTType | None],
    *,
    allow_outer_unknown: bool = False,
    max_iters: int = 8,
) -> tuple[ASTType | None, TypeDeductionVisitor]:
    has_outer_unknown = allow_outer_unknown and any(v is None for v in type_v.env.values())
    inferred: ASTType | None = None
    for _ in range(max_iters):
        ns = type_v.new_scope([(var_name, inferred)], is_global=True)
        next_ty = step_fn(ns)
        if next_ty is None:
            if has_outer_unknown:
                return None, ns
            raise TypeError(f"Cannot deduce return type of recursive function {var_name!r}")
        if next_ty == inferred:
            return next_ty, ns
        inferred = next_ty
    raise TypeError(
        f"Return type inference for recursive function {var_name!r} did not converge "
        f"after {max_iters} iterations"
    )


# ---------------------------------------------------------------------------
# Built-in overloaded math/FP intrinsics (``intrinsics.*`` / ``intrinsic`` AST
# node).  Overloaded over all ``real`` types (``float_t``, ``double_t``, ...)
# based on argument types; integer arguments promote to ``double_t``.
# ---------------------------------------------------------------------------


def _promote_fp_types(arg_types: Sequence[ASTType]) -> real:
    """Promote numeric argument types to a common floating-point ``real`` type."""
    acc = arg_types[0]
    for t in arg_types[1:]:
        acc = _ast_type_promote(acc, t)
    if isinstance(acc, real):
        return acc
    return double_t


@dataclass(frozen=True)
class _IntrinsicSpec:
    arity: int
    returns_bool: bool
    lower: Callable[[EnhancedBuilder, CompilationUnit, ir.Type, Sequence[ir.Value]], ir.Value]


def _lower_llvm_intrinsic(
    llvm_name: str,
) -> Callable[[EnhancedBuilder, CompilationUnit, ir.Type, Sequence[ir.Value]], ir.Value]:
    """Lower to an overloaded ``llvm.<op>.fXX`` intrinsic for the deduced FP type."""
    short = llvm_name.removeprefix("llvm.")

    def lower(
        builder: EnhancedBuilder,
        unit: CompilationUnit,
        fp_ty: ir.Type,
        args: Sequence[ir.Value],
    ) -> ir.Value:
        intr = unit.intrinsic(llvm_name, fp_ty)
        return builder.call(intr, tuple(args), name=f"${short}")

    return lower


def _lower_isnan(
    builder: EnhancedBuilder,
    unit: CompilationUnit,
    fp_ty: ir.Type,
    args: Sequence[ir.Value],
) -> ir.Value:
    """``isnan(x)`` as unordered-unequal ``x != x`` (returns ``bool_t`` / ``i1``)."""
    (x,) = args
    return builder.fcmp_unordered("!=", x, x, name="$isnan")


def _lower_isinf(
    builder: EnhancedBuilder,
    unit: CompilationUnit,
    fp_ty: ir.Type,
    args: Sequence[ir.Value],
) -> ir.Value:
    """``isinf(x)`` as ``llvm.fabs(x) == +inf`` (returns ``bool_t`` / ``i1``)."""
    (x,) = args
    fabs_intr = unit.intrinsic("llvm.fabs", fp_ty)
    absf = builder.call(fabs_intr, (x,), name="$isinf.abs")
    inf = ir.Constant(fp_ty, float("inf"))
    return builder.fcmp_ordered("==", absf, inf, name="$isinf")


_MAXNUM_SPEC = _IntrinsicSpec(2, False, _lower_llvm_intrinsic("llvm.maxnum"))
_MINNUM_SPEC = _IntrinsicSpec(2, False, _lower_llvm_intrinsic("llvm.minnum"))

_INTRINSIC_SPECS: dict[str, _IntrinsicSpec] = {
    "exp": _IntrinsicSpec(1, False, _lower_llvm_intrinsic("llvm.exp")),
    "log": _IntrinsicSpec(1, False, _lower_llvm_intrinsic("llvm.log")),
    "maxnum": _MAXNUM_SPEC,
    "minnum": _MINNUM_SPEC,
    "fmax": _MAXNUM_SPEC,
    "fmin": _MINNUM_SPEC,
    "copysign": _IntrinsicSpec(2, False, _lower_llvm_intrinsic("llvm.copysign")),
    "isnan": _IntrinsicSpec(1, True, _lower_isnan),
    "isinf": _IntrinsicSpec(1, True, _lower_isinf),
}


class TypeDeductionVisitor(ASTVisitor[ASTType | None]):
    def __init__(
        self,
        env: Mapping[str, ASTType | None],
        *,
        global_vars: Iterable[str] = (),
        forbidden_outer_vars: Iterable[str] = (),
    ) -> None:
        self.env: dict[str, ASTType | None] = dict(env)
        self.global_vars: set[str] = set(global_vars)
        self.forbidden_outer_vars: set[str] = set(forbidden_outer_vars)
        self._cache: dict[int, ASTType | None] = {}

    def deduce(self, expr: expression) -> ASTType | None:
        key = id(expr)
        if key in self._cache:
            return self._cache[key]
        res = expr._accept(self)
        self._cache[key] = res
        return res

    def new_scope(
        self,
        assignments: Iterable[tuple[str, ASTType | None]],
        *,
        is_global: bool = False,
    ) -> TypeDeductionVisitor:
        child = TypeDeductionVisitor(
            self.env,
            global_vars=self.global_vars,
            forbidden_outer_vars=self.forbidden_outer_vars,
        )
        for name, val in assignments:
            child.env[name] = val
            child.forbidden_outer_vars.discard(name)
            if is_global:
                child.global_vars.add(name)
            else:
                child.global_vars.discard(name)
        return child

    def lambda_scope(
        self, assignments: Iterable[tuple[str, ASTType | None]]
    ) -> TypeDeductionVisitor:
        inherited = {k: v for k, v in self.env.items() if k in self.global_vars}
        forbidden = self.forbidden_outer_vars | (set(self.env) - self.global_vars)
        child = TypeDeductionVisitor(
            inherited,
            global_vars=self.global_vars,
            forbidden_outer_vars=forbidden,
        )
        for name, val in assignments:
            child.env[name] = val
            child.global_vars.discard(name)
            child.forbidden_outer_vars.discard(name)
        return child

    def visit_const(self, value: Any) -> ASTType:
        return py_const_ast_type(value)

    def visit_var(self, name: str) -> ASTType | None:
        if name in self.env:
            return self.env[name]
        if name in self.forbidden_outer_vars:
            raise TypeError(
                f"Lambda cannot capture outer variable {name!r}; closures are not supported"
            )
        return self.env[name]

    def visit_unary(self, op: str, operand: expression) -> ASTType | None:
        return type_1_op(op, self.deduce(operand))

    def visit_binary(self, op: str, left: expression, right: expression) -> ASTType | None:
        return type_2_op(op, self.deduce(left), self.deduce(right))

    def visit_if(
        self, cond: expression, on_true: expression, on_false: expression
    ) -> ASTType | None:
        _reject_struct_in_expr(self.deduce(cond))
        return _unify_ast_types(self.deduce(on_true), self.deduce(on_false))

    def visit_extern(
        self, name: str, return_type: ASTType, param_types: Sequence[ASTType]
    ) -> _InternalFuncType:
        return _InternalFuncType(return_type, param_types)

    def visit_func(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> _InternalFuncType:
        res = self.visit_fix(name, _FuncBodyAdapter(params, param_types, expr))
        assert isinstance(res, _InternalFuncType)
        return res

    def visit_fix(self, var_name: str, expr: expression) -> ASTType | None:
        ty, _ = _infer_fixed_point(
            self, var_name, lambda ns: ns.deduce(expr), allow_outer_unknown=True
        )
        return ty

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> _InternalFuncType | None:
        child = self.lambda_scope(zip((v.name() for v in params), param_types, strict=True))
        ret_ty = child.deduce(expr)
        if ret_ty is None:
            return None
        return _InternalFuncType(_normalize_return_ast_type(ret_ty), param_types)

    def visit_call(self, fun: expression, args: Sequence[expression]) -> ASTType | None:
        ty = self.deduce(fun)
        arg_types = [self.deduce(arg) for arg in args]
        if ty is None:
            return None
        if not isinstance(ty, (func_type, _InternalFuncType)):
            raise TypeError(f"Not a function: {ty}")
        if len(arg_types) != len(ty.param_types):
            raise TypeError("Wrong number of arguments in function call")
        for actual, formal in zip(arg_types, ty.param_types, strict=True):
            if actual is not None and not _can_coerce_ast_type(actual, formal):
                raise TypeError(
                    f"Cannot pass argument of type {actual} to parameter of type {formal}"
                )
        return ty.return_type

    def visit_struct_val(self, elements: Sequence[expression]) -> struct | None:
        elem_types: list[ASTType] = []
        has_unknown = False
        for el in elements:
            et = self.deduce(el)
            if et is None:
                has_unknown = True
            elif isinstance(et, _VoidType):
                raise TypeError("Struct fields cannot have void type")
            else:
                elem_types.append(et)
        if has_unknown:
            return None
        return struct(elem_types)

    def visit_monad_ok(self, monad_family: str, value: expression | None) -> MonadType | None:
        if value is None:
            return _make_monad_ast_type(monad_family, void_t)
        val_t = self.deduce(value)
        if val_t is None:
            return None
        if isinstance(val_t, _VoidType):
            raise TypeError(
                "Cannot wrap void expression in ok()/just(); use ok()/just() with no arguments"
            )
        return _make_monad_ast_type(monad_family, val_t)

    def visit_monad_err(
        self,
        monad_family: str,
        code: expression | None,
        value_type: ASTType | None,
    ) -> MonadType:
        if code is not None:
            code_t = self.deduce(code)
            _reject_struct_in_expr(code_t)
            if code_t is not None and not _is_ast_number(code_t):
                raise TypeError(f"Monad error code must be numeric, got {code_t}")
            if monad_family == "StatusOr" and isinstance(code, const):
                raw = code._value
                if isinstance(raw, (int, float)):
                    int_code = int(raw)
                    if int_code == 0 or int_code < -(1 << 31) or int_code >= (1 << 31):
                        raise ValueError(
                            f"StatusOr error code must be a non-zero int32, got {raw!r}"
                        )
        val_t = _unresolved_t if value_type is None else value_type
        return _make_monad_ast_type(monad_family, val_t)

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> ASTType | None:
        rhs_t = self.deduce(rhs)
        if isinstance(target, tuple):
            if rhs_t is None:
                child = self.new_scope((v.name(), None) for v in target)
                return child.deduce(body)
            if not isinstance(rhs_t, (struct, MonadType)):
                raise TypeError(f"Cannot destructure non-struct type {rhs_t}")
            if isinstance(rhs_t, MonadType) and rhs_t.is_unresolved_payload:
                raise TypeError(
                    "Cannot destructure untyped error monad; specify value_type explicitly"
                )
            field_ts = rhs_t.types if isinstance(rhs_t, struct) else rhs_t.fields
            if len(field_ts) != len(target):
                raise TypeError(
                    f"Cannot destructure {len(field_ts)} fields into {len(target)} variables"
                )
            child = self.new_scope(zip((v.name() for v in target), field_ts, strict=True))
            return child.deduce(body)

        rhs_is_global = _is_global_expr(rhs, self.global_vars)
        if rhs_t is None:
            if target is None:
                return self.deduce(body)
            return self.new_scope([(target.name(), None)], is_global=rhs_is_global).deduce(body)

        if isinstance(rhs_t, MonadType):
            family = rhs_t.monad_family
            if target is None:
                body_t = self.deduce(body)
            else:
                if rhs_t.is_void_payload:
                    raise TypeError(
                        f"Cannot bind void/untyped payload of {rhs_t} to variable {target.name()!r}"
                    )
                body_t = self.new_scope([(target.name(), rhs_t.value_type)]).deduce(body)
            if body_t is not None:
                if not isinstance(body_t, MonadType) or body_t.monad_family != family:
                    raise TypeError(
                        f"Monadic let on {family} requires enclosing function to return "
                        f"{family}[R], got {body_t}"
                    )
            return body_t

        if target is None:
            return self.deduce(body)
        if isinstance(rhs_t, _VoidType):
            raise TypeError(f"Cannot bind void expression to variable {target.name()!r}")
        return self.new_scope([(target.name(), rhs_t)], is_global=rhs_is_global).deduce(body)

    def visit_store(self, ptr: expression, index: expression, value: expression) -> ASTType:
        ptr_t = self.deduce(ptr)
        idx_t = self.deduce(index)
        val_t = self.deduce(value)
        _reject_struct_in_expr(idx_t)
        if idx_t is not None and not _is_ast_number(idx_t):
            raise TypeError(f"store index must be numeric, got {idx_t}")
        if isinstance(val_t, _VoidType):
            raise TypeError("Cannot store void value")
        if ptr_t is not None:
            if isinstance(ptr_t, _CStringType):
                raise TypeError("Cannot store into read-only cstring")
            if not isinstance(ptr_t, pointer):
                raise TypeError(f"store target must be a mutable pointer, got {ptr_t}")
            if ptr_t.readonly:
                raise TypeError(f"Cannot store into read-only pointer {ptr_t}")
            elem_t = ptr_t.element
            if val_t is not None and not _can_coerce_ast_type(val_t, elem_t):
                raise TypeError(f"Cannot store value of type {val_t} into pointer to {elem_t}")
        return void_t

    def visit_intrinsic(self, name: str, args: Sequence[expression]) -> ASTType | None:
        spec = _INTRINSIC_SPECS.get(name)
        if spec is None:
            raise ValueError(f"Unknown intrinsic: {name!r}")
        if len(args) != spec.arity:
            raise TypeError(
                f"Intrinsic {name!r} expects {spec.arity} argument(s), got {len(args)}"
            )
        arg_types = [self.deduce(arg) for arg in args]
        for t in arg_types:
            _reject_struct_in_expr(t)
            if t is not None and not _is_ast_number(t):
                raise TypeError(f"Intrinsic {name!r} requires numeric arguments, got {t}")
        if spec.returns_bool:
            return bool_t
        if any(t is None for t in arg_types):
            return None
        return _promote_fp_types([t for t in arg_types if t is not None])


class _FuncBodyAdapter(expression):
    def __init__(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> None:
        self._params = params
        self._param_types = param_types
        self._expr = expr

    def _accept(self, visitor: ASTVisitor[Any]) -> Any:
        return visitor.visit_lambda(self._params, self._param_types, self._expr)


def _vname(val: ir.Value) -> str:
    return getattr(val, "name", "")


def _reverse_args(fn: Callable[..., ir.Value]) -> Callable[..., ir.Value]:
    return lambda x, y, *rest, **kw: fn(y, x, *rest, **kw)


def _is_signed_ast(ast_t: ASTType) -> bool:
    if isinstance(ast_t, integer):
        return ast_t.signed
    return True


def _compile_ir_function(
    unit: CompilationUnit,
    name: str,
    expr: expression,
    type_v: TypeDeductionVisitor,
    arg_names: Sequence[str],
    arg_ast_types: Sequence[ASTType],
    return_ast_type: ASTType | None = None,
    fix_var_name: str | None = None,
    internal: bool = False,
    unique: bool = False,
    parent: CompileVisitor | None = None,
) -> tuple[ir.Function, ASTType]:
    if fix_var_name is not None:
        if return_ast_type is None:

            def _step(ns: TypeDeductionVisitor) -> ASTType | None:
                raw_rt = ns.deduce(expr)
                if raw_rt is None:
                    return None
                return _InternalFuncType(_normalize_return_ast_type(raw_rt), arg_ast_types)

            fn_ast_ty, type_v = _infer_fixed_point(type_v, fix_var_name, _step)
            assert isinstance(fn_ast_ty, _InternalFuncType)
            return_ast_type = fn_ast_ty.return_type
        else:
            return_ast_type = _normalize_return_ast_type(return_ast_type)
            type_v = type_v.new_scope(
                [(fix_var_name, _InternalFuncType(return_ast_type, arg_ast_types))],
                is_global=True,
            )
    elif return_ast_type is None:
        raw_rt = type_v.deduce(expr)
        assert raw_rt is not None
        return_ast_type = _normalize_return_ast_type(raw_rt)
    else:
        return_ast_type = _normalize_return_ast_type(return_ast_type)
    assert return_ast_type is not None

    arg_ir_types = [ast2llvm_type(t) for t in arg_ast_types]
    return_ir_type = ast2llvm_type(return_ast_type)
    fsig = LLVMType.function(return_ir_type, arg_ir_types)
    inherited_env = (
        {k: v for k, v in parent.env.items() if isinstance(v, (ir.Function, ir.GlobalValue))}
        if isinstance(parent, CompileVisitor)
        else None
    )
    inherited_key = (
        sorted((k, v.name, str(v.type)) for k, v in inherited_env.items()) if inherited_env else []
    )
    key = f"{expr} {list(arg_names)}:{[str(t) for t in arg_ast_types]} globals:{inherited_key}"
    my_fun, needs_body = unit.get_or_create_function(
        fsig, name, key, internal=internal, unique=unique
    )
    if not needs_body:
        return my_fun, return_ast_type
    for i, arg_name in enumerate(arg_names):
        my_fun.args[i].name = arg_name
    bb = my_fun.append_basic_block("entry")
    builder = EnhancedBuilder.new(bb, unit)
    cv = CompileVisitor(
        unit,
        my_fun,
        return_ast_type,
        arg_names,
        type_v,
        builder,
        inherited_env=inherited_env,
    )
    if fix_var_name is not None:
        cv.type_v.env[fix_var_name] = _InternalFuncType(return_ast_type, arg_ast_types)
        cv.type_v.global_vars.add(fix_var_name)
        cv.env[fix_var_name] = my_fun
    res = expr._accept(cv)
    if not builder.block.is_terminated:
        if isinstance(return_ast_type, _VoidType):
            builder.ret_void()
        else:
            res_ast_t = cv.type_v.deduce(expr)
            assert res is not None and res_ast_t is not None
            res = builder.coerce_ast(
                return_ast_type, res_ast_t, res, f"({return_ir_type}){_vname(res)}"
            )
            builder.ret(res)
    return my_fun, return_ast_type


class CompileVisitor(ASTVisitor[ir.Value | None]):
    def __init__(
        self,
        unit: CompilationUnit,
        fun: ir.Function,
        return_ast_type: ASTType,
        arg_order: Sequence[str],
        type_v: TypeDeductionVisitor,
        builder: EnhancedBuilder,
        inherited_env: Mapping[str, ir.Value] | None = None,
    ) -> None:
        self.unit = unit
        self.fun = fun
        self.return_ast_type = return_ast_type
        self.env: dict[str, ir.Value] = {} if inherited_env is None else dict(inherited_env)
        self.env.update((name, fun.args[i]) for i, name in enumerate(arg_order))
        self.type_v = type_v
        self.builder = builder

        self.unops: dict[str, Callable[..., ir.Value]] = {
            "abs": builder.abs,
            "invert": lambda val, name, signed=True: builder.not_(val, name=name),
            "neg": builder.neg,
            "pos": lambda val, _name, signed=True: val,
        }

        self.binops: dict[str, Callable[..., ir.Value]] = {
            "add": builder.add,
            "and": lambda x, y, name, signed=True: builder.and_(x, y, name=name),
            "div": builder.div,
            "divmod": builder.divmod,
            "floordiv": builder.floordiv,
            "lshift": lambda x, y, name, signed=True: builder.shl(x, y, name=name),
            "mod": builder.mod,
            "mul": builder.mul,
            "or": lambda x, y, name, signed=True: builder.or_(x, y, name=name),
            "pow": builder.pow,
            "radd": builder.add,
            "rand": lambda x, y, name, signed=True: builder.and_(x, y, name=name),
            "rdiv": _reverse_args(builder.div),
            "rdivmod": _reverse_args(builder.divmod),
            "rfloordiv": _reverse_args(builder.floordiv),
            "rlshift": _reverse_args(lambda x, y, name, signed=True: builder.shl(x, y, name=name)),
            "rmod": _reverse_args(builder.mod),
            "rmul": builder.mul,
            "ror": lambda x, y, name, signed=True: builder.or_(x, y, name=name),
            "rpow": _reverse_args(builder.pow),
            "rrshift": _reverse_args(builder.rshift),
            "rshift": builder.rshift,
            "rsub": _reverse_args(builder.sub),
            "rtruediv": _reverse_args(
                lambda x, y, name, signed=True: builder.fdiv(x, y, name=name)
            ),
            "rxor": lambda x, y, name, signed=True: builder.xor(x, y, name=name),
            "sub": builder.sub,
            "truediv": lambda x, y, name, signed=True: builder.fdiv(x, y, name=name),
            "xor": lambda x, y, name, signed=True: builder.xor(x, y, name=name),
        }

        for cmp_op in ("eq", "ge", "gt", "le", "lt", "ne"):
            self.binops[cmp_op] = lambda x, y, n, signed=True, _op=cmp_op: builder.cmp(
                _op, x, y, n, signed=signed
            )

    def with_scope(
        self,
        bindings: Sequence[tuple[str, ir.Value, ASTType]],
        *,
        is_global: bool = False,
    ) -> CompileVisitor:
        child_tv = self.type_v.new_scope(
            ((name, ty) for name, _val, ty in bindings), is_global=is_global
        )
        child_env = self.env.copy()
        for name, val, _ty in bindings:
            child_env[name] = val
        child = CompileVisitor.__new__(CompileVisitor)
        child.unit = self.unit
        child.fun = self.fun
        child.return_ast_type = self.return_ast_type
        child.env = child_env
        child.type_v = child_tv
        child.builder = self.builder
        child.unops = self.unops
        child.binops = self.binops
        return child

    def _coerce_index(self, idx_ast_t: ASTType, idx_val: ir.Value) -> ir.Value:
        is_unsigned = isinstance(idx_ast_t, integer) and not idx_ast_t.signed
        target_idx_t = uint64_t if is_unsigned else int64_t
        return self.builder.coerce_ast(target_idx_t, idx_ast_t, idx_val, f"(idx){_vname(idx_val)}")

    def visit_const(self, value: Any) -> ir.Constant:
        ast_t = self.type_v.visit_const(value)
        return llvm_rt_value(ast2llvm_type(ast_t), value)

    def visit_var(self, name: str) -> ir.Value:
        return self.env[name]

    def visit_unary(self, op: str, operand: expression) -> ir.Value:
        op_t = self.type_v.deduce(operand)
        assert op_t is not None
        val = operand._accept(self)
        assert val is not None
        return self.unops[op](val, f"${op}", signed=_is_signed_ast(op_t))

    def visit_binary(self, op: str, left: expression, right: expression) -> ir.Value:
        t_left = self.type_v.deduce(left)
        t_right = self.type_v.deduce(right)
        assert t_left is not None and t_right is not None
        if op not in ("getitem", "displ"):
            if op in ("eq", "ge", "gt", "le", "lt", "ne", "divmod", "rdivmod"):
                dest_t = _ast_type_promote(t_left, t_right)
            else:
                deduced = type_2_op(op, t_left, t_right)
                assert deduced is not None
                dest_t = deduced
            l_val = left._accept(self)
            r_val = right._accept(self)
            assert l_val is not None and r_val is not None
            l_val = self.builder.coerce_ast(dest_t, t_left, l_val, f"({dest_t}){_vname(l_val)}")
            r_val = self.builder.coerce_ast(dest_t, t_right, r_val, f"({dest_t}){_vname(r_val)}")
            return self.binops[op](l_val, r_val, f"${op}", signed=_is_signed_ast(dest_t))

        l_val = left._accept(self)
        r_val = right._accept(self)
        assert l_val is not None and r_val is not None
        if isinstance(t_left, array):
            elem_ptr_t = pointer(t_left.element, readonly=True)
            l_val = self.builder.coerce_ast(elem_ptr_t, t_left, l_val, "arrdecay")
        idx_val = self._coerce_index(t_right, r_val)
        addr = self.builder.gep(l_val, (idx_val,), name="address")
        return self.builder.load(addr, name="value") if op == "getitem" else addr

    def visit_if(
        self, cond: expression, on_true: expression, on_false: expression
    ) -> ir.Value | None:
        t_cond = self.type_v.deduce(cond)
        t_left = self.type_v.deduce(on_true)
        t_right = self.type_v.deduce(on_false)
        dest_ast_t = _unify_ast_types(t_left, t_right)
        assert t_cond is not None and t_left is not None and t_right is not None
        assert dest_ast_t is not None
        dest_ir_t = ast2llvm_type(dest_ast_t)

        cond_val = cond._accept(self)
        assert cond_val is not None
        _reject_struct_in_expr(t_cond)
        cond_val = self.builder.coerce_ast(bool_t, t_cond, cond_val, f"(bool){_vname(cond_val)}")
        then_br = self.fun.append_basic_block("cond_true")
        else_br = self.fun.append_basic_block("cond_false")
        self.builder.cbranch(cond_val, then_br, else_br)

        self.builder.position_at_end(then_br)
        l_val = on_true._accept(self)
        then_falls_through = not self.builder.block.is_terminated
        if then_falls_through and not isinstance(dest_ast_t, _VoidType):
            assert l_val is not None
            l_val = self.builder.coerce_ast(
                dest_ast_t, t_left, l_val, f"({dest_ir_t}){_vname(l_val)}"
            )
        then_end_bb = self.builder.block

        self.builder.position_at_end(else_br)
        r_val = on_false._accept(self)
        else_falls_through = not self.builder.block.is_terminated
        if else_falls_through and not isinstance(dest_ast_t, _VoidType):
            assert r_val is not None
            r_val = self.builder.coerce_ast(
                dest_ast_t, t_right, r_val, f"({dest_ir_t}){_vname(r_val)}"
            )
        else_end_bb = self.builder.block

        if not then_falls_through and not else_falls_through:
            return None

        merge_bl = self.fun.append_basic_block("merge")
        if then_falls_through:
            self.builder.position_at_end(then_end_bb)
            self.builder.branch(merge_bl)
        if else_falls_through:
            self.builder.position_at_end(else_end_bb)
            self.builder.branch(merge_bl)

        self.builder.position_at_end(merge_bl)
        if isinstance(dest_ast_t, _VoidType):
            return None
        phi = self.builder.phi(dest_ir_t, "$if")
        if then_falls_through:
            assert l_val is not None
            phi.add_incoming(l_val, then_end_bb)
        if else_falls_through:
            assert r_val is not None
            phi.add_incoming(r_val, else_end_bb)
        return phi

    def visit_fix(self, var_name: str, expr: expression) -> ir.Value:
        return expr._accept(self, fix_var_name=var_name)  # type: ignore[call-arg]

    def visit_extern(
        self, name: str, return_type: ASTType, param_types: Sequence[ASTType]
    ) -> ir.Function:
        ty = [ast2llvm_type(t) for t in param_types]
        fsig = LLVMType.function(ast2llvm_type(return_type), ty)
        return self.unit.get_or_insert_function(fsig, name)

    def visit_func(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> ir.Function:
        param_names = [v.name() for v in params]
        fn, _rt = _compile_ir_function(
            self.unit,
            name,
            expr,
            self.type_v.lambda_scope(zip(param_names, param_types, strict=True)),
            param_names,
            param_types,
            fix_var_name=name,
        )
        return fn

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> ir.Function:
        param_names = [v.name() for v in params]
        fn, _rt = _compile_ir_function(
            self.unit,
            "lambda_$",
            expr,
            self.type_v.lambda_scope(zip(param_names, param_types, strict=True)),
            param_names,
            param_types,
            fix_var_name=fix_var_name,
            internal=True,
            parent=self,
        )
        return fn

    def _coerce_call_args(
        self,
        fun_ast_t: func_type | _InternalFuncType,
        args: Sequence[expression],
    ) -> list[ir.Value]:
        """Evaluate ``args`` and coerce each to its declared formal type."""
        coerced: list[ir.Value] = []
        for formal_t, actual_expr in zip(fun_ast_t.param_types, args, strict=True):
            actual_t = self.type_v.deduce(actual_expr)
            actual_val = actual_expr._accept(self)
            assert actual_t is not None and actual_val is not None
            coerced.append(
                self.builder.coerce_ast(formal_t, actual_t, actual_val, "(argcast)")
            )
        return coerced

    def visit_call(self, fun: expression, args: Sequence[expression]) -> ir.Value | None:
        fun_ast_t = self.type_v.deduce(fun)
        assert isinstance(fun_ast_t, (func_type, _InternalFuncType))

        llvm_fun = fun._accept(self)
        assert llvm_fun is not None

        coerced_args = self._coerce_call_args(fun_ast_t, args)

        logical_fn_ir = LLVMType.function(
            ast2llvm_type(fun_ast_t.return_type),
            [ast2llvm_type(t) for t in fun_ast_t.param_types],
        )
        if isinstance(fun_ast_t, _InternalFuncType) or not _needs_c_abi_trampoline(logical_fn_ir):
            res = self.builder.call(llvm_fun, coerced_args)
            return None if isinstance(fun_ast_t.return_type, _VoidType) else res

        # C-ABI callback call: pass struct/monad params & sret via entry-block allocas
        c_args: list[ir.Value] = []
        arg_attrs: dict[int, tuple[str, ...]] = {}
        for i, (formal_t, val) in enumerate(zip(fun_ast_t.param_types, coerced_args, strict=True)):
            if _is_ast_struct_or_monad(formal_t):
                slot = self.builder.alloca_in_entry(val.type, name=f"$cb_arg{i}")
                self.builder.store(val, slot)
                c_args.append(slot)
                arg_attrs[i] = ("captures(none)",)
            else:
                c_args.append(val)

        if _is_ast_struct_or_monad(fun_ast_t.return_type):
            ret_ir = ast2llvm_type(fun_ast_t.return_type)
            out_slot = self.builder.alloca_in_entry(ret_ir, name="$cb_ret")
            out_idx = len(c_args)
            c_args.append(out_slot)
            arg_attrs[out_idx] = ("captures(none)",)
            self.builder.call(llvm_fun, c_args, arg_attrs=arg_attrs)
            return self.builder.load(out_slot, name="$cb_res")

        res = self.builder.call(llvm_fun, c_args, arg_attrs=arg_attrs)
        return None if isinstance(fun_ast_t.return_type, _VoidType) else res

    def visit_struct_val(self, elements: Sequence[expression]) -> ir.Value:
        vals: list[ir.Value] = []
        for el in elements:
            v = el._accept(self)
            assert v is not None
            vals.append(v)
        sty = LLVMType.struct([v.type for v in vals])
        agg: ir.Value = ir.Constant(sty, ir.Undefined)
        for i, v in enumerate(vals):
            agg = self.builder.insert_value(agg, v, i)
        return agg

    def visit_monad_ok(self, monad_family: str, value: expression | None) -> ir.Value:
        desc = get_monad_descriptor(monad_family)
        val = None if value is None else value._accept(self)
        val_t = LLVMType.void() if val is None else val.type
        monad_ty = LLVMType.monad(monad_family, val_t)
        return desc.emit_ok(self.builder, monad_ty, val)

    def visit_monad_err(
        self,
        monad_family: str,
        code: expression | None,
        value_type: ASTType | None,
    ) -> ir.Value:
        desc = get_monad_descriptor(monad_family)
        code_val: ir.Value | None = None
        if code is not None:
            code_t = self.type_v.deduce(code)
            raw_val = code._accept(self)
            assert code_t is not None and raw_val is not None
            code_val = self.builder.coerce_ast(
                desc.resolved_tag_ast_type, code_t, raw_val, "(status)"
            )
        val_t = LLVMType.unresolved_payload() if value_type is None else ast2llvm_type(value_type)
        monad_ty = LLVMType.monad(monad_family, val_t)
        return desc.emit_err(self.builder, monad_ty, code_val)

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> ir.Value | None:
        rhs_ast_t = self.type_v.deduce(rhs)
        assert rhs_ast_t is not None
        rhs_val = rhs._accept(self)
        if self.builder.block.is_terminated:
            return None

        if isinstance(target, tuple):
            assert rhs_val is not None and isinstance(rhs_ast_t, (struct, MonadType))
            field_ts = rhs_ast_t.types if isinstance(rhs_ast_t, struct) else rhs_ast_t.fields
            bindings = [
                (
                    v.name(),
                    self.builder.extract_value(rhs_val, i, name=v.name()),
                    field_ts[i],
                )
                for i, v in enumerate(target)
            ]
            return body._accept(self.with_scope(bindings))

        if isinstance(rhs_ast_t, MonadType):
            assert rhs_val is not None
            family = rhs_ast_t.monad_family
            if (
                not isinstance(self.return_ast_type, MonadType)
                or self.return_ast_type.monad_family != family
            ):
                raise TypeError(
                    f"Monadic let on {family} requires enclosing function to return "
                    f"{family}[R], got {self.return_ast_type}"
                )
            desc = get_monad_descriptor(family)
            is_ok = desc.emit_is_ok(self.builder, rhs_val)
            ok_bb = self.fun.append_basic_block("monad_ok")
            err_bb = self.fun.append_basic_block("monad_err")
            self.builder.cbranch(is_ok, ok_bb, err_bb)

            self.builder.position_at_end(err_bb)
            ret_ir_ty = llvm_type_fun(self.fun.type).return_type
            assert isinstance(ret_ir_ty, ir.IdentifiedStructType)
            self.builder.ret(desc.emit_propagate(self.builder, rhs_val, ret_ir_ty))

            self.builder.position_at_end(ok_bb)
            if target is None:
                return body._accept(self)
            unwrapped = self.builder.extract_value(rhs_val, 1, name=target.name())
            return body._accept(self.with_scope([(target.name(), unwrapped, rhs_ast_t.value_type)]))

        if target is None:
            return body._accept(self)
        assert rhs_val is not None
        is_global = isinstance(rhs_val, (ir.Function, ir.GlobalValue))
        return body._accept(
            self.with_scope([(target.name(), rhs_val, rhs_ast_t)], is_global=is_global)
        )

    def visit_store(self, ptr: expression, index: expression, value: expression) -> None:
        ptr_t = self.type_v.deduce(ptr)
        idx_t = self.type_v.deduce(index)
        val_t = self.type_v.deduce(value)
        assert isinstance(ptr_t, pointer) and not ptr_t.readonly
        assert idx_t is not None and val_t is not None

        ptr_val = ptr._accept(self)
        idx_val = index._accept(self)
        val = value._accept(self)
        assert ptr_val is not None and idx_val is not None and val is not None

        idx_coerced = self._coerce_index(idx_t, idx_val)
        val_coerced = self.builder.coerce_ast(
            ptr_t.element, val_t, val, f"({ptr_t.element}){_vname(val)}"
        )
        addr = self.builder.gep(ptr_val, (idx_coerced,), name="store_addr")
        self.builder.store(val_coerced, addr)
        return None

    def visit_intrinsic(self, name: str, args: Sequence[expression]) -> ir.Value:
        spec = _INTRINSIC_SPECS[name]
        arg_types: list[ASTType] = []
        arg_vals: list[ir.Value] = []
        for arg in args:
            at = self.type_v.deduce(arg)
            av = arg._accept(self)
            assert at is not None and av is not None
            arg_types.append(at)
            arg_vals.append(av)
        fp_t = _promote_fp_types(arg_types)
        coerced = [
            self.builder.coerce_ast(fp_t, at, av, "(intrcast)")
            for at, av in zip(arg_types, arg_vals, strict=True)
        ]
        return spec.lower(self.builder, self.unit, ast2llvm_type(fp_t), coerced)


class Compiler:
    """Isolated LLVM ORC JIT compiler for py_llvm_compile expressions."""

    def __init__(self, context: LLVMContext | None = None, opt_level: int = 2) -> None:
        self.context = context if context is not None else LLVMContext(opt_level=opt_level)

    @property
    def last_ir(self) -> str | None:
        """Optimized LLVM IR string of the most recently linked compilation unit."""
        return self.context.last_ir

    def dump_ir(self) -> None:
        """Print ``last_ir`` to stdout."""
        self.context.dump_ir()

    def register_type_handler(
        self, type_key: str, handler: Callable[[tuple[Any, ...]], Any]
    ) -> None:
        """Register a Python return handler for a monad family or specific ``str(MonadType)``."""
        self.context.register_type_handler(type_key, handler)

    def register_callback(
        self,
        name: str,
        py_fn: Callable[..., Any],
        return_type: ASTType,
        param_types: Sequence[ASTType],
    ) -> extern:
        """Register a named Python callable in ORC LLJIT and return its ``extern`` AST node."""
        return self.context.register_callback(name, py_fn, return_type, param_types)

    def _compile_entry(
        self, expr: expression, var_types: Sequence[tuple[str, ASTType]]
    ) -> tuple[
        Callable[..., Any], ir.Function, list[ASTType], list[ir.Type], list[str], ASTType, ir.Type
    ]:
        unit = self.context.new_unit()
        arg_ast_types = [t for (_, t) in var_types]
        arg_ir_types = [ast2llvm_type(t) for t in arg_ast_types]
        arg_order = [n for (n, _) in var_types]
        tv = TypeDeductionVisitor(dict(zip(arg_order, arg_ast_types, strict=True)))
        my_fun, rt_ast = _compile_ir_function(
            unit, "fun_$", expr, tv, arg_order, arg_ast_types, unique=True
        )
        rt_ir = ast2llvm_type(rt_ast)
        fn = self.context.compile_funptr(unit, my_fun, arg_ast_types, rt_ast)
        return fn, my_fun, arg_ast_types, arg_ir_types, arg_order, rt_ast, rt_ir

    def compile(self, expr: expression, var_types: Mapping[str, ASTType]) -> CompiledFunction:
        """Compile ``expr`` into a keyword-argument callable ``fn(**kwargs)``."""
        fn, my_fun, arg_ast_types, arg_ir_types, arg_order, rt_ast, rt_ir = self._compile_entry(
            expr, list(var_types.items())
        )
        return CompiledFunction(
            fn,
            my_fun,
            list(zip(arg_ir_types, arg_order, strict=True)),
            rt_ir,
            arg_ast_types=arg_ast_types,
            return_ast_type=rt_ast,
        )

    def compile_ordered(
        self, expr: expression, var_types: Sequence[tuple[str, ASTType]]
    ) -> CompiledOrderedFunction:
        """Compile ``expr`` into a positional-argument callable ``fn(*args)``."""
        fn, my_fun, arg_ast_types, arg_ir_types, _arg_order, rt_ast, rt_ir = self._compile_entry(
            expr, var_types
        )
        return CompiledOrderedFunction(
            fn,
            my_fun,
            arg_ir_types,
            rt_ir,
            arg_ast_types=arg_ast_types,
            return_ast_type=rt_ast,
        )

    def compile_closed(self, expr: expression, name: str = "fun_$") -> Callable[..., Any]:
        """Compile a zero-parameter closed ``expr`` into a ``fn()`` callable."""
        unit = self.context.new_unit()
        tv = TypeDeductionVisitor({})
        my_fun, rt_ast = _compile_ir_function(unit, name, expr, tv, [], [], unique=True)
        return self.context.compile_funptr(unit, my_fun, [], rt_ast)


_default_compiler = Compiler()


def llvm_compile(expr: expression, var_types: Mapping[str, ASTType]) -> CompiledFunction:
    """Compile ``expr`` with keyword arguments using the default module ``Compiler``."""
    return _default_compiler.compile(expr, var_types)


def llvm_compile_ordered(
    expr: expression, var_types: Sequence[tuple[str, ASTType]]
) -> CompiledOrderedFunction:
    """Compile ``expr`` with positional arguments using the default module ``Compiler``."""
    return _default_compiler.compile_ordered(expr, var_types)


def llvm_compile_closed(expr: expression, name: str = "fun_$") -> Callable[..., Any]:
    """Compile a closed zero-argument ``expr`` using the default module ``Compiler``."""
    return _default_compiler.compile_closed(expr, name=name)


def llvm_dump_module() -> None:
    """Print the last optimized LLVM IR module from the default ``Compiler``."""
    _default_compiler.dump_ir()
