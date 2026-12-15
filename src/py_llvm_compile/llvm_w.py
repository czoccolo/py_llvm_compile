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

import ctypes
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import llvmlite.binding as llvm
import llvmlite.ir as ir

llvm.initialize_native_target()
llvm.initialize_native_asmprinter()

_struct_ctypes_cache: dict[tuple[ir.Type, ...], type[ctypes.Structure]] = {}
_monad_ir_types: dict[ir.IdentifiedStructType, tuple[str, ir.Type]] = {}
_UNRESOLVED_PAYLOAD = ir.global_context.get_identified_type("_UnresolvedPayload")
if _UNRESOLVED_PAYLOAD.is_opaque:
    _UNRESOLVED_PAYLOAD.set_body()


class LLVMStatusError(RuntimeError):
    """Raised when a JIT-compiled function returns a non-OK StatusOr status code."""

    def __init__(self, code: int) -> None:
        if isinstance(code, bool) or not isinstance(code, int):
            raise TypeError(f"Status code must be an int, got {type(code).__name__}")
        if code == 0 or code < -(1 << 31) or code >= (1 << 31):
            raise ValueError(f"Status code must be a non-zero int32, got {code}")
        self.code = code
        super().__init__(f"LLVM function failed with status code {code}")


@dataclass(frozen=True)
class MonadDescriptor:
    family: str
    tag_type: ir.Type
    emit_is_ok: Callable[[EnhancedBuilder, ir.Value], ir.Value]
    emit_ok: Callable[[EnhancedBuilder, ir.IdentifiedStructType, ir.Value | None], ir.Value]
    emit_err: Callable[[EnhancedBuilder, ir.IdentifiedStructType, ir.Value | None], ir.Value]
    emit_propagate: Callable[[EnhancedBuilder, ir.Value, ir.IdentifiedStructType], ir.Value]
    default_python_handler: Callable[[tuple[Any, ...]], Any]
    is_ok_tag: Callable[[Any], bool] | None = None


_monad_registry: dict[str, MonadDescriptor] = {}


def register_monad(descriptor: MonadDescriptor) -> None:
    _monad_registry[descriptor.family] = descriptor


def get_monad_descriptor(family: str) -> MonadDescriptor:
    if family not in _monad_registry:
        raise TypeError(f"Unknown monad family: {family!r}")
    return _monad_registry[family]


def llvm_monad_info(llvm_t: ir.Type) -> tuple[str, ir.Type] | None:
    if isinstance(llvm_t, ir.IdentifiedStructType):
        return _monad_ir_types.get(llvm_t)
    return None


def llvm_is_struct(llvm_t: ir.Type) -> bool:
    return isinstance(llvm_t, ir.BaseStructType)


def llvm_is_unresolved(llvm_t: ir.Type) -> bool:
    return llvm_t == _UNRESOLVED_PAYLOAD


def _status_or_is_ok(builder: EnhancedBuilder, val: ir.Value) -> ir.Value:
    code = builder.extract_value(val, 0, name="$status")
    return builder.icmp_signed("==", code, ir.Constant(ir.IntType(32), 0), name="$is_ok")


def _status_or_ok(
    builder: EnhancedBuilder, monad_ty: ir.IdentifiedStructType, payload: ir.Value | None
) -> ir.Value:
    agg: ir.Value = ir.Constant(monad_ty, ir.Undefined)
    agg = builder.insert_value(agg, ir.Constant(ir.IntType(32), 0), 0)
    if payload is not None:
        agg = builder.insert_value(agg, payload, 1)
    return agg


def _status_or_err(
    builder: EnhancedBuilder, monad_ty: ir.IdentifiedStructType, code: ir.Value | None
) -> ir.Value:
    if code is None:
        code_val: ir.Value = ir.Constant(ir.IntType(32), 1)
    else:
        coerced = builder.coerce(ir.IntType(32), code, "(status)")
        is_zero = builder.icmp_signed(
            "==", coerced, ir.Constant(ir.IntType(32), 0), name="$err_is_zero"
        )
        code_val = builder.select(
            is_zero, ir.Constant(ir.IntType(32), 1), coerced, name="$err_code"
        )
    agg: ir.Value = ir.Constant(monad_ty, None)
    return builder.insert_value(agg, code_val, 0)


def _status_or_propagate(
    builder: EnhancedBuilder, val: ir.Value, target_ty: ir.IdentifiedStructType
) -> ir.Value:
    code = builder.extract_value(val, 0, name="$err_code")
    agg: ir.Value = ir.Constant(target_ty, None)
    return builder.insert_value(agg, code, 0)


def _status_or_python_handler(fields: tuple[Any, ...]) -> Any:
    code = fields[0]
    if code != 0:
        raise LLVMStatusError(code)
    return fields[1] if len(fields) > 1 else None


def _maybe_is_ok(builder: EnhancedBuilder, val: ir.Value) -> ir.Value:
    return builder.extract_value(val, 0, name="$is_present")


def _maybe_ok(
    builder: EnhancedBuilder, monad_ty: ir.IdentifiedStructType, payload: ir.Value | None
) -> ir.Value:
    agg: ir.Value = ir.Constant(monad_ty, ir.Undefined)
    agg = builder.insert_value(agg, ir.Constant(ir.IntType(1), 1), 0)
    if payload is not None:
        agg = builder.insert_value(agg, payload, 1)
    return agg


def _maybe_err(
    builder: EnhancedBuilder, monad_ty: ir.IdentifiedStructType, code: ir.Value | None
) -> ir.Value:
    agg: ir.Value = ir.Constant(monad_ty, None)
    return builder.insert_value(agg, ir.Constant(ir.IntType(1), 0), 0)


def _maybe_propagate(
    builder: EnhancedBuilder, val: ir.Value, target_ty: ir.IdentifiedStructType
) -> ir.Value:
    agg: ir.Value = ir.Constant(target_ty, None)
    return builder.insert_value(agg, ir.Constant(ir.IntType(1), 0), 0)


def _maybe_python_handler(fields: tuple[Any, ...]) -> Any:
    present = bool(fields[0])
    if len(fields) == 1:
        return present
    return fields[1] if present else None


register_monad(
    MonadDescriptor(
        family="StatusOr",
        tag_type=ir.IntType(32),
        emit_is_ok=_status_or_is_ok,
        emit_ok=_status_or_ok,
        emit_err=_status_or_err,
        emit_propagate=_status_or_propagate,
        default_python_handler=_status_or_python_handler,
        is_ok_tag=lambda tag: tag == 0,
    )
)
register_monad(
    MonadDescriptor(
        family="Maybe",
        tag_type=ir.IntType(1),
        emit_is_ok=_maybe_is_ok,
        emit_ok=_maybe_ok,
        emit_err=_maybe_err,
        emit_propagate=_maybe_propagate,
        default_python_handler=_maybe_python_handler,
        is_ok_tag=bool,
    )
)


class LLVMType:
    @staticmethod
    def int(bits: int = 32) -> ir.IntType:
        return ir.IntType(bits)

    @staticmethod
    def float() -> ir.FloatType:
        return ir.FloatType()

    @staticmethod
    def double() -> ir.DoubleType:
        return ir.DoubleType()

    @staticmethod
    def void() -> ir.VoidType:
        return ir.VoidType()

    @staticmethod
    def unresolved_payload() -> ir.IdentifiedStructType:
        return _UNRESOLVED_PAYLOAD

    @staticmethod
    def pointer(pointee: ir.Type) -> ir.PointerType:
        return ir.PointerType(pointee)

    @staticmethod
    def array(element: ir.Type, count: int) -> ir.ArrayType:
        return ir.ArrayType(element, count)

    @staticmethod
    def struct(field_types: Sequence[ir.Type]) -> ir.LiteralStructType:
        return ir.LiteralStructType(field_types)

    @staticmethod
    def function(return_type: ir.Type, arg_types: Sequence[ir.Type]) -> ir.FunctionType:
        return ir.FunctionType(return_type, arg_types)

    @staticmethod
    def monad(family: str, value_ir_type: ir.Type) -> ir.IdentifiedStructType:
        desc = get_monad_descriptor(family)
        val_key = (
            value_ir_type.name
            if isinstance(value_ir_type, ir.IdentifiedStructType)
            else str(value_ir_type)
        )
        name = f"{family}.{val_key}"
        sty = ir.global_context.get_identified_type(name)
        if sty.is_opaque:
            if isinstance(value_ir_type, ir.VoidType) or llvm_is_unresolved(value_ir_type):
                sty.set_body(desc.tag_type)
            else:
                sty.set_body(desc.tag_type, value_ir_type)
        _monad_ir_types[sty] = (family, value_ir_type)
        return sty


class CompilationUnit:
    """A single self-contained IR module to be optimized and linked into LLJIT."""

    def __init__(self, context: LLVMContext, name: str) -> None:
        self.context = context
        self.module = ir.Module(name=name)
        self.module.triple = llvm.get_default_triple()
        self.module.data_layout = str(context.target_machine.target_data)
        self._constant_cache: dict[str, ir.GlobalVariable] = {}
        self._function_cache: dict[str, ir.Function] = {}
        self.dep_libs: set[str] = set()
        self.new_exports: list[tuple[str, ir.FunctionType, str]] = []

    def intrinsic(self, which: str, *types: ir.Type) -> ir.Function:
        return self.module.declare_intrinsic(which, list(types))

    def create_global_constant(self, llvm_v: ir.Constant) -> ir.GlobalVariable:
        key = str(llvm_v)
        if key in self._constant_cache:
            return self._constant_cache[key]
        name = self.module.get_unique_name("const_$")
        var = ir.GlobalVariable(self.module, llvm_v.type, name=name)
        var.initializer = llvm_v
        var.global_constant = True
        var.linkage = "internal"
        self._constant_cache[key] = var
        return var

    def add_function(self, sig: ir.FunctionType, name: str) -> ir.Function:
        return ir.Function(self.module, sig, name=name)

    def get_function(self, sig: ir.FunctionType, name: str) -> ir.Function | None:
        fun = self.module.globals.get(name)
        if fun is None:
            return None
        if not isinstance(fun, ir.Function) or sig != llvm_type_fun(fun.type):
            raise TypeError(f"Wrong signature for function {name}")
        return fun

    def get_or_insert_function(self, sig: ir.FunctionType, name: str) -> ir.Function:
        fun = self.get_function(sig, name)
        if fun is not None:
            return fun
        existing = self.context.exported_functions.get(name)
        if existing is not None:
            prev_sig, _prev_key, lib_name = existing
            if sig != prev_sig:
                raise TypeError(f"Wrong signature for function {name}")
            self.dep_libs.add(lib_name)
        return self.add_function(sig, name)

    def get_or_create_function(
        self,
        sig: ir.FunctionType,
        name: str,
        key: str,
        internal: bool = False,
        unique: bool = False,
    ) -> tuple[ir.Function, bool]:
        """Return (ir.Function, needs_body) for a function in this unit."""
        if key in self._function_cache:
            return self._function_cache[key], False
        if internal or unique:
            unique_name = self.module.get_unique_name(name)
            fun = self.add_function(sig, unique_name)
            if internal:
                fun.linkage = "internal"
            self._function_cache[key] = fun
            return fun, True

        # Named external function: reuse from an earlier linked library if identical
        existing = self.context.exported_functions.get(name)
        if existing is not None:
            prev_sig, prev_key, lib_name = existing
            if sig != prev_sig:
                raise TypeError(f"Wrong signature for function {name}")
            if prev_key == key:
                self.dep_libs.add(lib_name)
                fun = self.get_function(sig, name)
                if fun is None:
                    fun = self.add_function(sig, name)
                self._function_cache[key] = fun
                return fun, False

        fun = self.get_function(sig, name)
        if fun is None:
            fun = self.add_function(sig, name)
        self._function_cache[key] = fun
        self.new_exports.append((name, sig, key))
        return fun, len(fun.blocks) == 0


class LLVMContext:
    """Owns an ORC LLJIT instance and tracks incrementally linked libraries."""

    def __init__(self, opt_level: int = 2) -> None:
        self.opt_level = opt_level
        self._target = llvm.Target.from_default_triple()
        self.target_machine = self._target.create_target_machine()
        self._jit = llvm.create_lljit_compiler(self.target_machine)
        self._lib_counter = 0
        self.exported_functions: dict[str, tuple[ir.FunctionType, str, str]] = {}
        self._trackers: list[llvm.ResourceTracker] = []
        self.last_ir: str | None = None
        self.type_handlers: dict[str, Callable[[tuple[Any, ...]], Any]] = {
            family: desc.default_python_handler for family, desc in _monad_registry.items()
        }
        self._funptr_trampoline_cache: dict[tuple[ir.FunctionType, int], Callable[..., Any]] = {}

    def register_type_handler(
        self, type_key: str, handler: Callable[[tuple[Any, ...]], Any]
    ) -> None:
        self.type_handlers[type_key] = handler

    def new_unit(self) -> CompilationUnit:
        return CompilationUnit(self, f"unit_{self._lib_counter}")

    def dump_ir(self) -> None:
        if self.last_ir is not None:
            print(self.last_ir)

    def _optimize(self, ir_str: str) -> str:
        llvm_mod = llvm.parse_assembly(ir_str)
        llvm_mod.verify()
        if self.opt_level > 0:
            pto = llvm.create_pipeline_tuning_options(speed_level=self.opt_level)
            pb = llvm.create_pass_builder(self.target_machine, pto)
            mpm = pb.getModulePassManager()
            mpm.run(llvm_mod, pb)
        return str(llvm_mod)

    def link_unit(
        self, unit: CompilationUnit, entry_fun: ir.Function
    ) -> tuple[int, llvm.ResourceTracker]:
        opt_ir = self._optimize(str(unit.module))
        self.last_ir = opt_ir

        lib_name = f"lib_{self._lib_counter}"
        self._lib_counter += 1

        builder = llvm.JITLibraryBuilder().add_ir(opt_ir)
        for dep in sorted(unit.dep_libs):
            builder.add_jit_library(dep)
        builder.add_current_process()

        builder.export_symbol(entry_fun.name)
        for exp_name, _sig, _key in unit.new_exports:
            builder.export_symbol(exp_name)

        tracker = builder.link(self._jit, lib_name)
        self._trackers.append(tracker)

        for exp_name, sig, key in unit.new_exports:
            self.exported_functions[exp_name] = (sig, key, lib_name)

        addr = tracker[entry_fun.name]
        if addr == 0:
            raise RuntimeError(f"Failed to resolve JIT address for function {entry_fun.name!r}")
        return addr, tracker

    def compile_funptr(self, unit: CompilationUnit, llvm_fun: ir.Function) -> Callable[..., Any]:
        fn_ty = llvm_type_fun(llvm_fun.type)
        if _needs_c_abi_trampoline(fn_ty):
            tramp = _make_c_abi_trampoline(unit, llvm_fun, fn_ty)
            addr, tracker = self.link_unit(unit, tramp)
            return _wrap_c_abi_trampoline(
                fn_ty,
                addr,
                keepalive=(self, tracker),
                type_handlers=self.type_handlers,
                context=self,
            )

        addr, tracker = self.link_unit(unit, llvm_fun)
        return llvm_funptr(
            fn_ty,
            addr,
            keepalive=(self, tracker),
            type_handlers=self.type_handlers,
            context=self,
        )

    def wrap_returned_funptr(
        self,
        fn_ty: ir.FunctionType,
        addr: int,
        keepalive: Any = None,
        type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
    ) -> Callable[..., Any]:
        active_handlers = self.type_handlers if type_handlers is None else type_handlers
        if not _needs_c_abi_trampoline(fn_ty):
            return llvm_funptr(
                fn_ty, addr, keepalive=keepalive, type_handlers=active_handlers, context=self
            )
        cache_key = (fn_ty, addr)
        if cache_key in self._funptr_trampoline_cache:
            return self._funptr_trampoline_cache[cache_key]
        unit = self.new_unit()
        tramp = _make_indirect_c_abi_trampoline(unit, addr, fn_ty)
        tramp_addr, tracker = self.link_unit(unit, tramp)
        wrapped = _wrap_c_abi_trampoline(
            fn_ty,
            tramp_addr,
            keepalive=(self, tracker, keepalive),
            type_handlers=active_handlers,
            context=self,
        )
        self._funptr_trampoline_cache[cache_key] = wrapped
        return wrapped


def llvm_type(py_t: type[Any], py_v: Any = None) -> ir.Type:
    if issubclass(py_t, bool):
        return LLVMType.int(1)
    if issubclass(py_t, int):
        if py_v is not None and not (-(1 << 31) <= py_v < (1 << 31)):
            return LLVMType.int(64)
        return LLVMType.int(32)
    if issubclass(py_t, float):
        return LLVMType.double()
    if issubclass(py_t, str):
        return LLVMType.array(LLVMType.int(8), len(py_v.encode("utf-8")) + 1)
    if issubclass(py_t, bytes):
        return LLVMType.array(LLVMType.int(8), len(py_v) + 1)
    return LLVMType.void()


def llvm_is_int(llvm_t: ir.Type) -> bool:
    return isinstance(llvm_t, ir.IntType)


def llvm_is_number(llvm_t: ir.Type) -> bool:
    return isinstance(llvm_t, (ir.IntType, ir.FloatType, ir.DoubleType))


def llvm_is_array(llvm_t: ir.Type) -> bool:
    return isinstance(llvm_t, ir.ArrayType)


def llvm_is_pointer(llvm_t: ir.Type) -> bool:
    return isinstance(llvm_t, (ir.ArrayType, ir.PointerType))


def llvm_type_fun(llvm_t: ir.Type) -> ir.FunctionType:
    if isinstance(llvm_t, ir.PointerType):
        llvm_t = llvm_t.pointee
    if not isinstance(llvm_t, ir.FunctionType):
        raise TypeError("Not a function")
    return llvm_t


def llvm_type_elem(llvm_st: ir.Type) -> ir.Type:
    if isinstance(llvm_st, ir.ArrayType):
        return llvm_st.element
    if isinstance(llvm_st, ir.PointerType):
        return llvm_st.pointee
    return LLVMType.void()


def llvm_type_promote(llvm_t1: ir.Type, llvm_t2: ir.Type) -> ir.Type:
    if llvm_t1 == llvm_t2:
        return llvm_t1
    if isinstance(llvm_t1, ir.IntType) and isinstance(llvm_t2, ir.IntType):
        return llvm_t1 if llvm_t1.width >= llvm_t2.width else llvm_t2
    if llvm_is_number(llvm_t1) and llvm_is_number(llvm_t2):
        return LLVMType.double()
    if (
        isinstance(llvm_t1, ir.ArrayType)
        and isinstance(llvm_t2, ir.ArrayType)
        and llvm_t1.count == llvm_t2.count
    ):
        return LLVMType.array(llvm_type_promote(llvm_t1.element, llvm_t2.element), llvm_t1.count)
    if llvm_is_pointer(llvm_t1) and llvm_is_pointer(llvm_t2):
        return LLVMType.pointer(llvm_type_promote(llvm_type_elem(llvm_t1), llvm_type_elem(llvm_t2)))
    return LLVMType.void()


def llvm_type_apply(llvm_t: ir.Type, *llvm_ts: ir.Type) -> ir.Type:
    fn_ty = llvm_type_fun(llvm_t)
    if len(llvm_ts) != len(fn_ty.args):
        raise TypeError("Wrong number of arguments in function call")
    return fn_ty.return_type


def ctypes_type(llvm_t: ir.Type) -> Any:
    if isinstance(llvm_t, ir.IntType):
        if llvm_t.width == 1:
            return ctypes.c_bool
        if llvm_t.width <= 8:
            return ctypes.c_int8
        if llvm_t.width <= 16:
            return ctypes.c_int16
        if llvm_t.width <= 32:
            return ctypes.c_int32
        return ctypes.c_int64
    if isinstance(llvm_t, ir.FloatType):
        return ctypes.c_float
    if isinstance(llvm_t, ir.DoubleType):
        return ctypes.c_double
    if isinstance(llvm_t, ir.PointerType):
        pointee = llvm_t.pointee
        if pointee == LLVMType.int(8):
            return ctypes.c_char_p
        if isinstance(pointee, (ir.FunctionType, ir.VoidType)):
            return ctypes.c_void_p
        return ctypes.POINTER(ctypes_type(pointee))
    if isinstance(llvm_t, ir.ArrayType):
        return ctypes_type(llvm_t.element) * llvm_t.count
    if isinstance(llvm_t, ir.BaseStructType):
        key = tuple(llvm_t.elements)
        if key not in _struct_ctypes_cache:
            fields = [(f"f{i}", ctypes_type(el)) for i, el in enumerate(key)]
            _struct_ctypes_cache[key] = type(
                f"LLVMStruct_{len(_struct_ctypes_cache)}",
                (ctypes.Structure,),
                {"_fields_": fields},
            )
        return _struct_ctypes_cache[key]
    if isinstance(llvm_t, ir.VoidType):
        return None
    raise TypeError(f"Cannot convert llvm type {llvm_t} to ctypes")


def _pack_ctypes_struct(llvm_t: ir.BaseStructType, py_v: Any) -> ctypes.Structure:
    struct_cls = ctypes_type(llvm_t)
    if isinstance(py_v, struct_cls):
        return py_v
    if isinstance(py_v, Sequence) and not isinstance(py_v, (str, bytes, bytearray)):
        if len(py_v) != len(llvm_t.elements):
            raise TypeError(
                f"Expected {len(llvm_t.elements)} fields for struct {llvm_t}, got {len(py_v)}"
            )
        packed_fields = [
            _pack_ctypes_struct(el_t, el_v)
            if isinstance(el_t, ir.BaseStructType)
            else _to_ctypes_arg(el_t, el_v)
            for el_t, el_v in zip(llvm_t.elements, py_v, strict=True)
        ]
        return struct_cls(*packed_fields)
    raise TypeError(
        f"Expected {struct_cls.__name__} or tuple for {llvm_t}, got {type(py_v).__name__}"
    )


def _to_ctypes_arg(llvm_t: ir.Type, py_v: Any, byref_structs: bool = False) -> Any:
    if isinstance(llvm_t, ir.BaseStructType):
        packed = _pack_ctypes_struct(llvm_t, py_v)
        return ctypes.byref(packed) if byref_structs else packed
    if isinstance(llvm_t, ir.PointerType):
        pointee = llvm_t.pointee
        if pointee == LLVMType.int(8):
            if isinstance(py_v, str):
                return py_v.encode("utf-8")
            return py_v
        if isinstance(pointee, (ir.FunctionType, ir.VoidType)):
            if isinstance(py_v, (ctypes.Array, ctypes._Pointer)):
                return ctypes.cast(py_v, ctypes.c_void_p)
            return py_v
        # Safely decay POINTER(T[N]) -> POINTER(T) when element types match
        if (
            isinstance(py_v, ctypes._Pointer)
            and issubclass(py_v._type_, ctypes.Array)
            and py_v._type_._type_ is ctypes_type(pointee)
        ):
            return ctypes.cast(py_v, ctypes.POINTER(ctypes_type(pointee)))
        return py_v
    return py_v


def _from_ctypes_result(
    llvm_t: ir.Type,
    res: Any,
    keepalive: Any = None,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
    context: LLVMContext | None = None,
) -> Any:
    if llvm_t == LLVMType.pointer(LLVMType.int(8)):
        if isinstance(res, bytes):
            return res.decode("utf-8")
        return res
    if isinstance(llvm_t, ir.BaseStructType):
        monad_info = llvm_monad_info(llvm_t)
        if monad_info is not None:
            desc = get_monad_descriptor(monad_info[0])
            tag = _from_ctypes_result(
                llvm_t.elements[0],
                res.f0,
                keepalive=keepalive,
                type_handlers=type_handlers,
                context=context,
            )
            if len(llvm_t.elements) > 1:
                if desc.is_ok_tag is not None and not desc.is_ok_tag(tag):
                    fields: tuple[Any, ...] = (tag, None)
                else:
                    payload = _from_ctypes_result(
                        llvm_t.elements[1],
                        res.f1,
                        keepalive=keepalive,
                        type_handlers=type_handlers,
                        context=context,
                    )
                    fields = (tag, payload)
            else:
                fields = (tag,)
        else:
            fields = tuple(
                _from_ctypes_result(
                    el_t,
                    getattr(res, f"f{i}"),
                    keepalive=keepalive,
                    type_handlers=type_handlers,
                    context=context,
                )
                for i, el_t in enumerate(llvm_t.elements)
            )
        if type_handlers is not None and isinstance(llvm_t, ir.IdentifiedStructType):
            if llvm_t.name in type_handlers:
                return type_handlers[llvm_t.name](fields)
            if monad_info is not None and monad_info[0] in type_handlers:
                return type_handlers[monad_info[0]](fields)
        return fields
    if llvm_is_pointer(llvm_t):
        try:
            rt = llvm_type_fun(llvm_t)
        except TypeError:
            return res
        if not res:
            return None
        if context is not None:
            return context.wrap_returned_funptr(
                rt, res, keepalive=keepalive, type_handlers=type_handlers
            )
        return llvm_funptr(rt, res, keepalive=keepalive, type_handlers=type_handlers)
    return res


def llvm_rt_value(llvm_t: ir.Type, py_v: Any) -> ir.Constant:
    if llvm_is_int(llvm_t):
        return ir.Constant(llvm_t, int(py_v))
    if llvm_is_number(llvm_t):
        return ir.Constant(llvm_t, float(py_v))
    if isinstance(llvm_t, ir.ArrayType) and llvm_t.element == LLVMType.int(8):
        raw = py_v.encode("utf-8") if isinstance(py_v, str) else py_v
        raw = raw + b"\x00"
        return ir.Constant(ir.ArrayType(LLVMType.int(8), len(raw)), bytearray(raw))
    raise NotImplementedError()


def llvm_funptr(
    llvm_t: ir.FunctionType,
    ptr: int,
    keepalive: Any = None,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
    context: LLVMContext | None = None,
) -> Callable[..., Any]:
    cproto = ctypes.CFUNCTYPE(
        ctypes_type(llvm_t.return_type),
        *(ctypes_type(t) for t in llvm_t.args),
    )
    cfunc = cproto(ptr)
    arg_types = tuple(llvm_t.args)
    ret_type = llvm_t.return_type

    def wrapper(*args: Any) -> Any:
        cargs = [_to_ctypes_arg(t, a) for t, a in zip(arg_types, args, strict=True)]
        res = cfunc(*cargs)
        return _from_ctypes_result(
            ret_type,
            res,
            keepalive=keepalive,
            type_handlers=type_handlers,
            context=context,
        )

    wrapper._jit_keepalive = keepalive  # type: ignore[attr-defined]
    return wrapper


def _needs_c_abi_trampoline(fn_ty: ir.FunctionType) -> bool:
    return isinstance(fn_ty.return_type, ir.BaseStructType) or any(
        isinstance(arg_t, ir.BaseStructType) for arg_t in fn_ty.args
    )


def _emit_c_abi_trampoline_body(
    tramp: ir.Function,
    fn_ty: ir.FunctionType,
    make_callee: Callable[[ir.IRBuilder], ir.Value],
) -> None:
    for i, arg_t in enumerate(fn_ty.args):
        if isinstance(arg_t, ir.BaseStructType):
            tramp.args[i].add_attribute("captures(none)")
    has_sret = isinstance(fn_ty.return_type, ir.BaseStructType)
    if has_sret:
        tramp.args[-1].add_attribute("captures(none)")

    bb = tramp.append_basic_block("entry")
    builder = ir.IRBuilder(bb)
    call_args = [
        builder.load(tramp.args[i]) if isinstance(arg_t, ir.BaseStructType) else tramp.args[i]
        for i, arg_t in enumerate(fn_ty.args)
    ]
    callee = make_callee(builder)
    res = builder.call(callee, call_args)
    if has_sret:
        builder.store(res, tramp.args[-1])
        builder.ret_void()
    elif isinstance(fn_ty.return_type, ir.VoidType):
        builder.ret_void()
    else:
        builder.ret(res)


def _c_abi_trampoline_type(fn_ty: ir.FunctionType) -> ir.FunctionType:
    param_tys = [LLVMType.pointer(t) if isinstance(t, ir.BaseStructType) else t for t in fn_ty.args]
    if isinstance(fn_ty.return_type, ir.BaseStructType):
        return LLVMType.function(LLVMType.void(), [*param_tys, LLVMType.pointer(fn_ty.return_type)])
    return LLVMType.function(fn_ty.return_type, param_tys)


def _make_c_abi_trampoline(
    unit: CompilationUnit, llvm_fun: ir.Function, fn_ty: ir.FunctionType
) -> ir.Function:
    tramp_ty = _c_abi_trampoline_type(fn_ty)
    tramp_name = unit.module.get_unique_name(f"{llvm_fun.name}__c_abi")
    tramp = unit.add_function(tramp_ty, tramp_name)
    _emit_c_abi_trampoline_body(tramp, fn_ty, lambda _b: llvm_fun)
    return tramp


def _make_indirect_c_abi_trampoline(
    unit: CompilationUnit, addr: int, fn_ty: ir.FunctionType
) -> ir.Function:
    tramp_ty = _c_abi_trampoline_type(fn_ty)
    tramp_name = unit.module.get_unique_name("fnptr__c_abi")
    tramp = unit.add_function(tramp_ty, tramp_name)
    ptr_ty = LLVMType.pointer(fn_ty)
    addr_const = ir.Constant(LLVMType.int(64), addr)
    _emit_c_abi_trampoline_body(tramp, fn_ty, lambda b: b.inttoptr(addr_const, ptr_ty))
    return tramp


def _wrap_c_abi_trampoline(
    fn_ty: ir.FunctionType,
    addr: int,
    keepalive: Any,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None,
    context: LLVMContext | None,
) -> Callable[..., Any]:
    c_param_types = [
        ctypes.POINTER(ctypes_type(t)) if isinstance(t, ir.BaseStructType) else ctypes_type(t)
        for t in fn_ty.args
    ]
    arg_types = tuple(fn_ty.args)
    ret_type = fn_ty.return_type
    has_sret = isinstance(ret_type, ir.BaseStructType)

    if has_sret:
        out_struct_cls = ctypes_type(ret_type)
        cproto = ctypes.CFUNCTYPE(None, *c_param_types, ctypes.POINTER(out_struct_cls))
        cfunc = cproto(addr)

        def sret_wrapper(*args: Any) -> Any:
            cargs = [
                _to_ctypes_arg(t, a, byref_structs=True)
                for t, a in zip(arg_types, args, strict=True)
            ]
            out = out_struct_cls()
            cfunc(*cargs, ctypes.byref(out))
            return _from_ctypes_result(
                ret_type,
                out,
                keepalive=keepalive,
                type_handlers=type_handlers,
                context=context,
            )

        sret_wrapper._jit_keepalive = keepalive  # type: ignore[attr-defined]
        return sret_wrapper

    cproto = ctypes.CFUNCTYPE(ctypes_type(ret_type), *c_param_types)
    cfunc = cproto(addr)

    def arg_tramp_wrapper(*args: Any) -> Any:
        cargs = [
            _to_ctypes_arg(t, a, byref_structs=True) for t, a in zip(arg_types, args, strict=True)
        ]
        res = cfunc(*cargs)
        return _from_ctypes_result(
            ret_type,
            res,
            keepalive=keepalive,
            type_handlers=type_handlers,
            context=context,
        )

    arg_tramp_wrapper._jit_keepalive = keepalive  # type: ignore[attr-defined]
    return arg_tramp_wrapper


class EnhancedBuilder(ir.IRBuilder):
    def __init__(self, basic_block: ir.Block, unit: CompilationUnit) -> None:
        super().__init__(basic_block)
        self._unit = unit

    @staticmethod
    def new(basic_block: ir.Block, unit: CompilationUnit) -> EnhancedBuilder:
        return EnhancedBuilder(basic_block, unit)

    def coerce(self, llvm_t: ir.Type, llvm_v: ir.Value, name: str = "") -> ir.Value:
        if llvm_t == llvm_v.type:
            return llvm_v
        if isinstance(llvm_t, ir.IntType) and llvm_t.width == 1:
            return self.cmp("ne", llvm_v, llvm_rt_value(llvm_v.type, 0), name)
        if isinstance(llvm_t, ir.IntType):
            if isinstance(llvm_v.type, ir.IntType):
                if llvm_v.type.width <= llvm_t.width:
                    if llvm_v.type.width > 1:
                        return self.sext(llvm_v, llvm_t, name=name)
                    return self.zext(llvm_v, llvm_t, name=name)
                return self.trunc(llvm_v, llvm_t, name=name)
            if llvm_is_number(llvm_v.type):
                return self.fptosi(llvm_v, llvm_t, name=name)
            return llvm_v
        if llvm_is_number(llvm_t):
            if llvm_is_int(llvm_v.type):
                if llvm_v.type.width > 1:
                    return self.sitofp(llvm_v, llvm_t, name=name)
                return self.uitofp(llvm_v, llvm_t, name=name)
            if llvm_is_number(llvm_v.type):
                if isinstance(llvm_t, ir.DoubleType) and isinstance(llvm_v.type, ir.FloatType):
                    return self.fpext(llvm_v, llvm_t, name=name)
                if isinstance(llvm_t, ir.FloatType) and isinstance(llvm_v.type, ir.DoubleType):
                    return self.fptrunc(llvm_v, llvm_t, name=name)
            return llvm_v
        if isinstance(llvm_t, ir.PointerType) and isinstance(llvm_v.type, ir.ArrayType):
            if isinstance(llvm_v, ir.Constant):
                llvm_v = self._unit.create_global_constant(llvm_v)
            zero = llvm_rt_value(LLVMType.int(32), 0)
            return self.gep(llvm_v, [zero, zero], name=name)
        dst_monad = llvm_monad_info(llvm_t)
        src_monad = llvm_monad_info(llvm_v.type)
        if dst_monad is not None and src_monad is not None and dst_monad[0] == src_monad[0]:
            assert isinstance(llvm_t, ir.IdentifiedStructType)
            if llvm_is_unresolved(src_monad[1]):
                return get_monad_descriptor(dst_monad[0]).emit_propagate(self, llvm_v, llvm_t)
            if isinstance(src_monad[1], ir.VoidType) or isinstance(dst_monad[1], ir.VoidType):
                raise TypeError(f"Cannot convert {llvm_v.type} to {llvm_t}")
            # Coerce payload between compatible monad types (e.g. StatusOr<i32> -> StatusOr<double>)
            tag = self.extract_value(llvm_v, 0)
            payload = self.coerce(dst_monad[1], self.extract_value(llvm_v, 1), name=name)
            agg: ir.Value = ir.Constant(llvm_t, ir.Undefined)
            agg = self.insert_value(agg, tag, 0)
            return self.insert_value(agg, payload, 1)
        if (
            isinstance(llvm_t, ir.LiteralStructType)
            and isinstance(llvm_v.type, ir.LiteralStructType)
            and len(llvm_t.elements) == len(llvm_v.type.elements)
        ):
            agg_s: ir.Value = ir.Constant(llvm_t, ir.Undefined)
            for i, dst_el in enumerate(llvm_t.elements):
                src_el = self.extract_value(llvm_v, i)
                agg_s = self.insert_value(agg_s, self.coerce(dst_el, src_el, name=name), i)
            return agg_s
        raise TypeError(f"Cannot convert {llvm_v.type} to {llvm_t}")

    def neg(self, llvm_v: ir.Value, name: str = "") -> ir.Value:
        if llvm_is_int(llvm_v.type):
            return super().neg(llvm_v, name=name)
        if llvm_is_number(llvm_v.type):
            return self.fneg(llvm_v, name=name)
        raise NotImplementedError()

    def abs(self, llvm_v: ir.Value, name: str = "") -> ir.Value:
        if llvm_is_int(llvm_v.type):
            neg_v = self.neg(llvm_v)
            pos = self.icmp_signed(">=", llvm_v, ir.Constant(llvm_v.type, 0))
            return self.select(pos, llvm_v, neg_v, name=name)
        if llvm_is_number(llvm_v.type):
            neg_v = self.neg(llvm_v)
            pos = self.fcmp_ordered(">=", llvm_v, ir.Constant(llvm_v.type, 0.0))
            return self.select(pos, llvm_v, neg_v, name=name)
        raise NotImplementedError()

    def add(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().add(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fadd(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def sub(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().sub(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fsub(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def mul(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().mul(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fmul(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def div(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return self.sdiv(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fdiv(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def floordiv(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            q = self.sdiv(llvm_v1, llvm_v2, name=f"{name}.sdiv")
            r = self.srem(llvm_v1, llvm_v2, name=f"{name}.srem")
            zero = ir.Constant(ty, 0)
            one = ir.Constant(ty, 1)
            r_nz = self.icmp_signed("!=", r, zero)
            diff_sign = self.icmp_signed("<", self.xor(r, llvm_v2), zero)
            adjust = self.and_(r_nz, diff_sign)
            return self.select(adjust, self.sub(q, one), q, name=name)
        if llvm_is_number(ty):
            q = self.fdiv(llvm_v1, llvm_v2, name=f"{name}.fdiv")
            floor_intr = self._unit.intrinsic("llvm.floor", ty)
            return self.call(floor_intr, (q,), name=name)
        raise NotImplementedError()

    def mod(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return self.srem(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.frem(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def divmod(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_number(ty):
            q = self.floordiv(llvm_v1, llvm_v2, f"{name}.quot")
            r = self.sub(llvm_v1, self.mul(q, llvm_v2), f"{name}.rem")
            struct_ty = LLVMType.struct([ty, ty])
            agg: ir.Value = ir.Constant(struct_ty, ir.Undefined)
            agg = self.insert_value(agg, q, 0)
            return self.insert_value(agg, r, 1, name=name)
        raise NotImplementedError()

    def cmp(self, op: str, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        cmpop = {
            "eq": "==",
            "ge": ">=",
            "gt": ">",
            "le": "<=",
            "lt": "<",
            "ne": "!=",
        }[op]
        if llvm_is_int(llvm_v1.type):
            return self.icmp_signed(cmpop, llvm_v1, llvm_v2, name=name)
        if llvm_is_number(llvm_v1.type):
            return self.fcmp_ordered(cmpop, llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def pow(self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "") -> ir.Value:
        pow_intr = self._unit.intrinsic("llvm.pow", llvm_v1.type)
        return self.call(pow_intr, (llvm_v1, llvm_v2), name=name)


class CompiledFunction:
    def __init__(
        self,
        fn: Callable[..., Any],
        llvm_fun: ir.Function,
        arg_types: Iterable[tuple[ir.Type, str]],
        return_type: ir.Type,
    ) -> None:
        self._fn = fn
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_types)
        self.return_t = return_type

    def __call__(self, **args: Any) -> Any:
        ordered_args = [args[name] for (_, name) in self.arg_t]
        return self._fn(*ordered_args)


class CompiledOrderedFunction:
    def __init__(
        self,
        fn: Callable[..., Any],
        llvm_fun: ir.Function,
        arg_types: Iterable[ir.Type],
        return_type: ir.Type,
    ) -> None:
        self._fn = fn
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_types)
        self.return_t = return_type

    def __call__(self, *args: Any) -> Any:
        return self._fn(*args)
