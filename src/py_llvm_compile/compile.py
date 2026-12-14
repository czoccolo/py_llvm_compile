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
from typing import Any

import llvmlite.ir as ir

from .ast import ASTType, ASTVisitor, LetTarget, MonadType, TypeVisitor, expression, variable
from .llvm_w import (
    CompilationUnit,
    CompiledFunction,
    CompiledOrderedFunction,
    EnhancedBuilder,
    LLVMContext,
    LLVMType,
    get_monad_descriptor,
    llvm_is_struct,
    llvm_monad_info,
    llvm_rt_value,
    llvm_type,
    llvm_type_apply,
    llvm_type_elem,
    llvm_type_fun,
    llvm_type_promote,
)


class ASTToLLVMTypeVisitor(TypeVisitor[ir.Type]):
    def integer(self, bits: int) -> ir.IntType:
        return LLVMType.int(bits)

    def real(self, bits: int) -> ir.Type:
        if bits not in (32, 64):
            raise TypeError(f"no real type with {bits} bits")
        return LLVMType.float() if bits == 32 else LLVMType.double()

    def pointer(self, elem_type: ASTType) -> ir.PointerType:
        return LLVMType.pointer(elem_type._accept(self))

    def array(self, elem_type: ASTType, length: int) -> ir.ArrayType:
        return LLVMType.array(elem_type._accept(self), length)

    def struct(self, field_types: Sequence[ASTType]) -> ir.LiteralStructType:
        return LLVMType.struct([t._accept(self) for t in field_types])

    def void(self) -> ir.VoidType:
        return LLVMType.void()

    def monad(self, monad_type: MonadType) -> ir.IdentifiedStructType:
        return LLVMType.monad(monad_type.monad_family, monad_type.value_type._accept(self))


_ast2llvm_tv = ASTToLLVMTypeVisitor()


def ast2llvm_type(ast_type: ASTType) -> ir.Type:
    return ast_type._accept(_ast2llvm_tv)


def _reject_struct_in_expr(llvm_t: ir.Type | None) -> None:
    if llvm_t is not None and llvm_is_struct(llvm_t):
        raise TypeError(
            "Struct/Monad values cannot be used directly in expressions; "
            "bind or destructure them with let()"
        )


def _unify_types(t1: ir.Type | None, t2: ir.Type | None) -> ir.Type | None:
    if t1 is None:
        return t2
    if t2 is None:
        return t1
    if t1 == t2:
        return t1
    m1 = llvm_monad_info(t1)
    m2 = llvm_monad_info(t2)
    if m1 is not None or m2 is not None:
        if m1 is None or m2 is None or m1[0] != m2[0]:
            raise TypeError(f"Cannot unify incompatible types {t1} and {t2}")
        if isinstance(m1[1], ir.VoidType):
            return t2
        if isinstance(m2[1], ir.VoidType):
            return t1
        promoted = _unify_types(m1[1], m2[1])
        assert promoted is not None
        return LLVMType.monad(m1[0], promoted)
    if llvm_is_struct(t1) or llvm_is_struct(t2):
        raise TypeError(f"Cannot unify incompatible struct types {t1} and {t2}")
    return llvm_type_promote(t1, t2)


def type_1_op(op: str, llvm_t: ir.Type | None) -> ir.Type | None:
    _reject_struct_in_expr(llvm_t)
    return llvm_t


def type_2_op(op: str, llvm_t1: ir.Type | None, llvm_t2: ir.Type | None) -> ir.Type | None:
    _reject_struct_in_expr(llvm_t1)
    _reject_struct_in_expr(llvm_t2)
    if llvm_t1 is None:
        return llvm_t2
    if llvm_t2 is None:
        return llvm_t1
    if op in ("eq", "ge", "gt", "le", "lt", "ne"):
        return LLVMType.int(1)
    if op == "getitem":
        return llvm_type_elem(llvm_t1)
    if op == "displ":
        return llvm_t1
    if op in ("truediv", "rtruediv", "pow", "rpow"):
        return LLVMType.double()
    if op in ("divmod", "rdivmod"):
        promoted = llvm_type_promote(llvm_t1, llvm_t2)
        return LLVMType.struct([promoted, promoted])
    return llvm_type_promote(llvm_t1, llvm_t2)


class TypeDeductionVisitor(ASTVisitor[ir.Type | None]):
    def __init__(self, env: Mapping[str, ir.Type | None]) -> None:
        self.env: dict[str, ir.Type | None] = dict(env)

    def new_scope(self, assignments: Iterable[tuple[str, ir.Type | None]]) -> TypeDeductionVisitor:
        child = TypeDeductionVisitor(self.env.copy())
        for name, val in assignments:
            child.env[name] = val
        return child

    def visit_const(self, value: Any) -> ir.Type:
        return llvm_type(value.__class__, value)

    def visit_var(self, name: str) -> ir.Type | None:
        return self.env[name]

    def visit_unary(self, op: str, operand: expression) -> ir.Type | None:
        return type_1_op(op, operand._accept(self))

    def visit_binary(self, op: str, left: expression, right: expression) -> ir.Type | None:
        return type_2_op(op, left._accept(self), right._accept(self))

    def visit_if(
        self, cond: expression, on_true: expression, on_false: expression
    ) -> ir.Type | None:
        _reject_struct_in_expr(cond._accept(self))
        return _unify_types(on_true._accept(self), on_false._accept(self))

    def visit_extern(
        self, name: str, return_type: ASTType, param_types: Sequence[ASTType]
    ) -> ir.PointerType:
        ty = [ast2llvm_type(t) for t in param_types]
        return LLVMType.pointer(LLVMType.function(ast2llvm_type(return_type), ty))

    def visit_func(
        self,
        name: str,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
    ) -> ir.PointerType:
        return self.visit_lambda(params, param_types, expr)

    def visit_fix(self, var_name: str, expr: expression) -> ir.Type | None:
        ns = self.new_scope([(var_name, None)])
        return expr._accept(ns)

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> ir.PointerType:
        ty = [ast2llvm_type(t) for t in param_types]
        child = self.new_scope(zip((v.name() for v in params), ty, strict=True))
        ret_ty = expr._accept(child)
        assert ret_ty is not None
        return LLVMType.pointer(LLVMType.function(ret_ty, ty))

    def visit_call(self, fun: expression, args: Sequence[expression]) -> ir.Type | None:
        ty = fun._accept(self)
        if ty is None:
            return None
        arg_types = [arg._accept(self) for arg in args]
        return llvm_type_apply(ty, *(t for t in arg_types if t is not None))

    def visit_struct_val(self, elements: Sequence[expression]) -> ir.LiteralStructType:
        elem_types: list[ir.Type] = []
        for el in elements:
            et = el._accept(self)
            assert et is not None
            elem_types.append(et)
        return LLVMType.struct(elem_types)

    def visit_monad_ok(
        self, monad_family: str, value: expression | None
    ) -> ir.IdentifiedStructType:
        val_t = LLVMType.void() if value is None else value._accept(self)
        assert val_t is not None
        return LLVMType.monad(monad_family, val_t)

    def visit_monad_err(
        self,
        monad_family: str,
        code: expression | None,
        value_type: ASTType | None,
    ) -> ir.IdentifiedStructType:
        val_t = LLVMType.void() if value_type is None else ast2llvm_type(value_type)
        return LLVMType.monad(monad_family, val_t)

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> ir.Type | None:
        rhs_t = rhs._accept(self)
        if isinstance(target, tuple):
            if not isinstance(rhs_t, ir.BaseStructType):
                raise TypeError(f"Cannot destructure non-struct type {rhs_t}")
            if len(rhs_t.elements) != len(target):
                raise TypeError(
                    f"Cannot destructure {len(rhs_t.elements)} fields into {len(target)} variables"
                )
            child = self.new_scope(zip((v.name() for v in target), rhs_t.elements, strict=True))
            return body._accept(child)

        monad_info = None if rhs_t is None else llvm_monad_info(rhs_t)
        if monad_info is not None:
            family, payload_t = monad_info
            if target is None:
                body_t = body._accept(self)
            else:
                if isinstance(payload_t, ir.VoidType):
                    raise TypeError(
                        f"Cannot bind void payload of {rhs_t} to variable {target.name()!r}"
                    )
                body_t = body._accept(self.new_scope([(target.name(), payload_t)]))
            if body_t is not None:
                body_monad = llvm_monad_info(body_t)
                if body_monad is None or body_monad[0] != family:
                    raise TypeError(
                        f"Monadic let on {family} requires enclosing function to return "
                        f"{family}[R], got {body_t}"
                    )
            return body_t

        if target is None:
            return body._accept(self)
        if isinstance(rhs_t, ir.VoidType):
            raise TypeError(f"Cannot bind void expression to variable {target.name()!r}")
        return body._accept(self.new_scope([(target.name(), rhs_t)]))

    def visit_store(self, ptr: expression, index: expression, value: expression) -> ir.VoidType:
        return LLVMType.void()


def _vname(val: ir.Value) -> str:
    return getattr(val, "name", "")


def _reverse_args(fn: Callable[..., ir.Value]) -> Callable[..., ir.Value]:
    return lambda x, y, *rest: fn(y, x, *rest)


def _compile_ir_function(
    unit: CompilationUnit,
    name: str,
    expr: expression,
    type_v: TypeDeductionVisitor,
    arg_names: Sequence[str],
    arg_types: Sequence[ir.Type],
    return_type: ir.Type | None = None,
    fix_var_name: str | None = None,
    internal: bool = False,
    unique: bool = False,
    parent: CompileVisitor | None = None,
) -> ir.Function:
    if fix_var_name is not None:
        type_v = type_v.new_scope([(fix_var_name, None)])
    if return_type is None:
        return_type = expr._accept(type_v)
    assert return_type is not None
    fsig = LLVMType.function(return_type, arg_types)
    key = f"{expr} {list(arg_names)}:{[str(t) for t in arg_types]}"
    my_fun, needs_body = unit.get_or_create_function(
        fsig, name, key, internal=internal, unique=unique
    )
    if not needs_body:
        return my_fun
    for i, arg_name in enumerate(arg_names):
        my_fun.args[i].name = arg_name
    bb = my_fun.append_basic_block("entry")
    builder = EnhancedBuilder.new(bb, unit)
    inherited_env = parent.env if isinstance(parent, CompileVisitor) else None
    cv = CompileVisitor(unit, my_fun, arg_names, type_v, builder, inherited_env=inherited_env)
    if fix_var_name is not None:
        cv.type_v.env[fix_var_name] = LLVMType.pointer(fsig)
        cv.env[fix_var_name] = my_fun
    res = expr._accept(cv)
    if isinstance(return_type, ir.VoidType):
        builder.ret_void()
    else:
        assert res is not None
        res = builder.coerce(return_type, res, f"({return_type}){_vname(res)}")
        builder.ret(res)
    return my_fun


class CompileVisitor(ASTVisitor[ir.Value | None]):
    def __init__(
        self,
        unit: CompilationUnit,
        fun: ir.Function,
        arg_order: Sequence[str],
        type_v: TypeDeductionVisitor,
        builder: EnhancedBuilder,
        inherited_env: Mapping[str, ir.Value] | None = None,
    ) -> None:
        self.unit = unit
        self.fun = fun
        self.env: dict[str, ir.Value] = {} if inherited_env is None else dict(inherited_env)
        self.env.update((name, fun.args[i]) for i, name in enumerate(arg_order))
        self.type_v = type_v
        self.builder = builder

        self.unops: dict[str, Callable[[ir.Value, str], ir.Value]] = {
            "abs": builder.abs,
            "invert": builder.not_,
            "neg": builder.neg,
            "pos": lambda val, _name: val,
        }

        self.binops: dict[str, Callable[[ir.Value, ir.Value, str], ir.Value]] = {
            "add": builder.add,
            "and": builder.and_,
            "div": builder.div,
            "divmod": builder.divmod,
            "floordiv": builder.floordiv,
            "lshift": builder.shl,
            "mod": builder.mod,
            "mul": builder.mul,
            "or": builder.or_,
            "pow": builder.pow,
            "radd": builder.add,
            "rand": builder.and_,
            "rdiv": _reverse_args(builder.div),
            "rdivmod": _reverse_args(builder.divmod),
            "rfloordiv": _reverse_args(builder.floordiv),
            "rlshift": _reverse_args(builder.shl),
            "rmod": _reverse_args(builder.mod),
            "rmul": builder.mul,
            "ror": builder.or_,
            "rpow": _reverse_args(builder.pow),
            "rrshift": _reverse_args(builder.ashr),
            "rshift": builder.ashr,
            "rsub": _reverse_args(builder.sub),
            "rtruediv": _reverse_args(builder.fdiv),
            "rxor": builder.xor,
            "sub": builder.sub,
            "truediv": builder.fdiv,
            "xor": builder.xor,
        }

        for cmp_op in ("eq", "ge", "gt", "le", "lt", "ne"):
            self.binops[cmp_op] = lambda x, y, n, _op=cmp_op: builder.cmp(_op, x, y, n)

    def with_scope(self, bindings: Sequence[tuple[str, ir.Value, ir.Type]]) -> CompileVisitor:
        child_tv = self.type_v.new_scope((name, ty) for name, _val, ty in bindings)
        child_env = self.env.copy()
        for name, val, _ty in bindings:
            child_env[name] = val
        child = CompileVisitor.__new__(CompileVisitor)
        child.unit = self.unit
        child.fun = self.fun
        child.env = child_env
        child.type_v = child_tv
        child.builder = self.builder
        child.unops = self.unops
        child.binops = self.binops
        return child

    def visit_const(self, value: Any) -> ir.Constant:
        return llvm_rt_value(self.type_v.visit_const(value), value)

    def visit_var(self, name: str) -> ir.Value:
        return self.env[name]

    def visit_unary(self, op: str, operand: expression) -> ir.Value:
        val = operand._accept(self)
        return self.unops[op](val, f"${op}")

    def visit_binary(self, op: str, left: expression, right: expression) -> ir.Value:
        if op not in ("getitem", "displ"):
            tv = self.type_v
            t_left = left._accept(tv)
            t_right = right._accept(tv)
            if op in ("eq", "ge", "gt", "le", "lt", "ne", "divmod", "rdivmod"):
                assert t_left is not None and t_right is not None
                dest_type: ir.Type | None = llvm_type_promote(t_left, t_right)
            else:
                dest_type = type_2_op(op, t_left, t_right)
            assert dest_type is not None
            l_val = left._accept(self)
            l_val = self.builder.coerce(dest_type, l_val, f"({dest_type}){_vname(l_val)}")
            r_val = right._accept(self)
            r_val = self.builder.coerce(dest_type, r_val, f"({dest_type}){_vname(r_val)}")
            return self.binops[op](l_val, r_val, f"${op}")
        l_val = left._accept(self)
        r_val = right._accept(self)
        r_val = self.builder.coerce(LLVMType.int(), r_val, f"(int){_vname(r_val)}")
        addr = self.builder.gep(l_val, (r_val,), name="address")
        return self.builder.load(addr, name="value") if op == "getitem" else addr

    def visit_if(
        self, cond: expression, on_true: expression, on_false: expression
    ) -> ir.Value | None:
        t_left = on_true._accept(self.type_v)
        t_right = on_false._accept(self.type_v)
        dest_type = _unify_types(t_left, t_right)
        assert dest_type is not None

        cond_val = cond._accept(self)
        assert cond_val is not None
        _reject_struct_in_expr(cond_val.type)
        cond_val = self.builder.coerce(LLVMType.int(1), cond_val, f"(bool){_vname(cond_val)}")
        then_br = self.fun.append_basic_block("cond_true")
        else_br = self.fun.append_basic_block("cond_false")
        merge_bl = self.fun.append_basic_block("merge")
        self.builder.cbranch(cond_val, then_br, else_br)

        self.builder.position_at_end(then_br)
        l_val = on_true._accept(self)
        then_falls_through = not self.builder.block.is_terminated
        if then_falls_through:
            if not isinstance(dest_type, ir.VoidType):
                assert l_val is not None
                l_val = self.builder.coerce(dest_type, l_val, f"({dest_type}){_vname(l_val)}")
            self.builder.branch(merge_bl)
            then_br = self.builder.block

        self.builder.position_at_end(else_br)
        r_val = on_false._accept(self)
        else_falls_through = not self.builder.block.is_terminated
        if else_falls_through:
            if not isinstance(dest_type, ir.VoidType):
                assert r_val is not None
                r_val = self.builder.coerce(dest_type, r_val, f"({dest_type}){_vname(r_val)}")
            self.builder.branch(merge_bl)
            else_br = self.builder.block

        self.builder.position_at_end(merge_bl)
        if isinstance(dest_type, ir.VoidType):
            return None
        phi = self.builder.phi(dest_type, "$if")
        if then_falls_through:
            assert l_val is not None
            phi.add_incoming(l_val, then_br)
        if else_falls_through:
            assert r_val is not None
            phi.add_incoming(r_val, else_br)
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
        ty = [ast2llvm_type(t) for t in param_types]
        param_names = [v.name() for v in params]
        return _compile_ir_function(
            self.unit,
            name,
            expr,
            self.type_v.new_scope(zip(param_names, ty, strict=True)),
            param_names,
            ty,
            fix_var_name=name,
        )

    def visit_lambda(
        self,
        params: Sequence[variable],
        param_types: Sequence[ASTType],
        expr: expression,
        fix_var_name: str | None = None,
    ) -> ir.Function:
        ty = [ast2llvm_type(t) for t in param_types]
        param_names = [v.name() for v in params]
        return _compile_ir_function(
            self.unit,
            "lambda_$",
            expr,
            self.type_v.new_scope(zip(param_names, ty, strict=True)),
            param_names,
            ty,
            fix_var_name=fix_var_name,
            internal=True,
            parent=self,
        )

    def visit_call(self, fun: expression, args: Sequence[expression]) -> ir.Value:
        llvm_fun = fun._accept(self)
        assert llvm_fun is not None
        coerced_args = [
            self.builder.coerce(formal, actual._accept(self), "(argcast)")
            for formal, actual in zip(llvm_type_fun(llvm_fun.type).args, args, strict=True)
        ]
        return self.builder.call(llvm_fun, coerced_args)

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
        code_val = None if code is None else code._accept(self)
        val_t = LLVMType.void() if value_type is None else ast2llvm_type(value_type)
        monad_ty = LLVMType.monad(monad_family, val_t)
        return desc.emit_err(self.builder, monad_ty, code_val)

    def visit_let(self, target: LetTarget, rhs: expression, body: expression) -> ir.Value | None:
        rhs_val = rhs._accept(self)

        if isinstance(target, tuple):
            assert rhs_val is not None and isinstance(rhs_val.type, ir.BaseStructType)
            bindings = [
                (
                    v.name(),
                    self.builder.extract_value(rhs_val, i, name=v.name()),
                    rhs_val.type.elements[i],
                )
                for i, v in enumerate(target)
            ]
            return body._accept(self.with_scope(bindings))

        monad_info = None if rhs_val is None else llvm_monad_info(rhs_val.type)
        if monad_info is not None:
            assert rhs_val is not None
            family, payload_t = monad_info
            ret_ty = llvm_type_fun(self.fun.type).return_type
            ret_monad = llvm_monad_info(ret_ty)
            if ret_monad is None or ret_monad[0] != family:
                raise TypeError(
                    f"Monadic let on {family} requires enclosing function to return "
                    f"{family}[R], got {ret_ty}"
                )
            desc = get_monad_descriptor(family)
            is_ok = desc.emit_is_ok(self.builder, rhs_val)
            ok_bb = self.fun.append_basic_block("monad_ok")
            err_bb = self.fun.append_basic_block("monad_err")
            self.builder.cbranch(is_ok, ok_bb, err_bb)

            self.builder.position_at_end(err_bb)
            assert isinstance(ret_ty, ir.IdentifiedStructType)
            self.builder.ret(desc.emit_propagate(self.builder, rhs_val, ret_ty))

            self.builder.position_at_end(ok_bb)
            if target is None:
                return body._accept(self)
            unwrapped = self.builder.extract_value(rhs_val, 1, name=target.name())
            return body._accept(self.with_scope([(target.name(), unwrapped, payload_t)]))

        if target is None:
            return body._accept(self)
        assert rhs_val is not None
        return body._accept(self.with_scope([(target.name(), rhs_val, rhs_val.type)]))

    def visit_store(self, ptr: expression, index: expression, value: expression) -> None:
        ptr_val = ptr._accept(self)
        idx_val = index._accept(self)
        val = value._accept(self)
        assert ptr_val is not None and idx_val is not None and val is not None
        idx_coerced = self.builder.coerce(LLVMType.int(), idx_val, f"(int){_vname(idx_val)}")
        elem_t = llvm_type_elem(ptr_val.type)
        val_coerced = self.builder.coerce(elem_t, val, f"({elem_t}){_vname(val)}")
        addr = self.builder.gep(ptr_val, (idx_coerced,), name="store_addr")
        self.builder.store(val_coerced, addr)
        return None


class Compiler:
    """Isolated LLVM ORC JIT compiler for py_llvm_compile expressions."""

    def __init__(self, context: LLVMContext | None = None, opt_level: int = 2) -> None:
        self.context = context if context is not None else LLVMContext(opt_level=opt_level)

    @property
    def last_ir(self) -> str | None:
        return self.context.last_ir

    def dump_ir(self) -> None:
        self.context.dump_ir()

    def register_type_handler(
        self, type_key: str, handler: Callable[[tuple[Any, ...]], Any]
    ) -> None:
        self.context.register_type_handler(type_key, handler)

    def compile(self, expr: expression, var_types: Mapping[str, ASTType]) -> CompiledFunction:
        unit = self.context.new_unit()
        vt = list(var_types.items())
        arg_pack_t = [ast2llvm_type(t) for (_, t) in vt]
        arg_order = [n for (n, _) in vt]
        tv = TypeDeductionVisitor(dict(zip(arg_order, arg_pack_t, strict=True)))
        rt = expr._accept(tv)
        assert rt is not None
        my_fun = _compile_ir_function(unit, "fun_$", expr, tv, arg_order, arg_pack_t, unique=True)
        fn = self.context.compile_funptr(unit, my_fun)
        return CompiledFunction(fn, my_fun, list(zip(arg_pack_t, arg_order, strict=True)), rt)

    def compile_ordered(
        self, expr: expression, var_types: Sequence[tuple[str, ASTType]]
    ) -> CompiledOrderedFunction:
        unit = self.context.new_unit()
        arg_pack_t = [ast2llvm_type(t) for (_, t) in var_types]
        arg_order = [n for (n, _) in var_types]
        tv = TypeDeductionVisitor(dict(zip(arg_order, arg_pack_t, strict=True)))
        rt = expr._accept(tv)
        assert rt is not None
        my_fun = _compile_ir_function(unit, "fun_$", expr, tv, arg_order, arg_pack_t, unique=True)
        fn = self.context.compile_funptr(unit, my_fun)
        return CompiledOrderedFunction(fn, my_fun, arg_pack_t, rt)

    def compile_closed(self, expr: expression, name: str = "fun_$") -> Callable[..., Any]:
        unit = self.context.new_unit()
        tv = TypeDeductionVisitor({})
        my_fun = _compile_ir_function(unit, name, expr, tv, [], [], unique=True)
        return self.context.compile_funptr(unit, my_fun)


_default_compiler = Compiler()


def llvm_compile(expr: expression, var_types: Mapping[str, ASTType]) -> CompiledFunction:
    return _default_compiler.compile(expr, var_types)


def llvm_compile_ordered(
    expr: expression, var_types: Sequence[tuple[str, ASTType]]
) -> CompiledOrderedFunction:
    return _default_compiler.compile_ordered(expr, var_types)


def llvm_compile_closed(expr: expression, name: str = "fun_$") -> Callable[..., Any]:
    return _default_compiler.compile_closed(expr, name=name)


def llvm_dump_module() -> None:
    _default_compiler.dump_ir()
