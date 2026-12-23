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
import sys
import threading
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import llvmlite.binding as llvm
import llvmlite.ir as ir

from .ast import (
    ASTType,
    MonadType,
    TypeVisitor,
    _CStringType,
    _InternalFuncType,
    _UnresolvedPayloadType,
    _VoidType,
    array,
    bool_t,
    double_t,
    extern,
    func_type,
    int8_t,
    int32_t,
    int64_t,
    integer,
    pointer,
    real,
    struct,
    uint64_t,
    void_t,
)

llvm.initialize_native_target()
llvm.initialize_native_asmprinter()

_CDATA_BASE: type[Any] = ctypes.c_int.__mro__[-2]
_struct_ctypes_cache: dict[tuple[Any, ...], type[ctypes.Structure]] = {}
_monad_ir_types: dict[ir.IdentifiedStructType, tuple[str, ir.Type]] = {}
_UNRESOLVED_PAYLOAD = ir.global_context.get_identified_type("_UnresolvedPayload")
if _UNRESOLVED_PAYLOAD.is_opaque:
    _UNRESOLVED_PAYLOAD.set_body()


class Py_buffer(ctypes.Structure):
    _fields_ = [
        ("buf", ctypes.c_void_p),
        ("obj", ctypes.py_object),
        ("len", ctypes.c_ssize_t),
        ("itemsize", ctypes.c_ssize_t),
        ("readonly", ctypes.c_int),
        ("ndim", ctypes.c_int),
        ("format", ctypes.c_char_p),
        ("shape", ctypes.POINTER(ctypes.c_ssize_t)),
        ("strides", ctypes.POINTER(ctypes.c_ssize_t)),
        ("suboffsets", ctypes.POINTER(ctypes.c_ssize_t)),
        ("internal", ctypes.c_void_p),
    ]


_PyBUF_WRITABLE = 0x0001
_PyBUF_FORMAT = 0x0004
_PyBUF_ND = 0x0008
_PyBUF_STRIDES = 0x0010 | _PyBUF_ND
_PyBUF_C_CONTIGUOUS = 0x0020 | _PyBUF_STRIDES

_PyObject_CheckBuffer = ctypes.pythonapi.PyObject_CheckBuffer
_PyObject_CheckBuffer.argtypes = [ctypes.py_object]
_PyObject_CheckBuffer.restype = ctypes.c_int

_PyObject_GetBuffer = ctypes.pythonapi.PyObject_GetBuffer
_PyObject_GetBuffer.argtypes = [ctypes.py_object, ctypes.POINTER(Py_buffer), ctypes.c_int]
_PyObject_GetBuffer.restype = ctypes.c_int

_PyBuffer_Release = ctypes.pythonapi.PyBuffer_Release
_PyBuffer_Release.argtypes = [ctypes.POINTER(Py_buffer)]
_PyBuffer_Release.restype = None


class _CallFrame:
    __slots__ = ("buffers", "keepalives", "pending_exception")

    def __init__(self) -> None:
        self.buffers: list[Py_buffer] = []
        self.keepalives: list[Any] = []
        self.pending_exception: BaseException | None = None

    def release(self) -> None:
        while self.buffers:
            view = self.buffers.pop()
            _PyBuffer_Release(ctypes.byref(view))
        self.keepalives.clear()


_tls = threading.local()


def _get_frame_stack() -> list[_CallFrame]:
    stack: list[_CallFrame] | None = getattr(_tls, "frames", None)
    if stack is None:
        stack = []
        _tls.frames = stack
    return stack


def _push_call_frame() -> _CallFrame:
    frame = _CallFrame()
    _get_frame_stack().append(frame)
    return frame


def _pop_call_frame(frame: _CallFrame) -> None:
    stack = _get_frame_stack()
    try:
        if stack and stack[-1] is frame:
            stack.pop()
    finally:
        frame.release()


def _current_call_frame() -> _CallFrame | None:
    stack = _get_frame_stack()
    return stack[-1] if stack else None


class LLVMStatusError(RuntimeError):
    """Non-zero int32 ``StatusOr`` error code raised at or across the Python/JIT boundary."""

    def __init__(self, code: int) -> None:
        if isinstance(code, bool) or not isinstance(code, int):
            raise TypeError(f"Status code must be an int, got {type(code).__name__}")
        if code == 0 or code < -(1 << 31) or code >= (1 << 31):
            raise ValueError(f"Status code must be a non-zero int32, got {code}")
        self.code = code
        super().__init__(f"LLVM function failed with status code {code}")


@dataclass(frozen=True)
class MonadDescriptor:
    """Codegen and Python-marshaling specification for a registered monad family."""

    family: str
    tag_type: ir.Type
    emit_is_ok: Callable[[EnhancedBuilder, ir.Value], ir.Value]
    emit_ok: Callable[[EnhancedBuilder, ir.IdentifiedStructType, ir.Value | None], ir.Value]
    emit_err: Callable[[EnhancedBuilder, ir.IdentifiedStructType, ir.Value | None], ir.Value]
    emit_propagate: Callable[[EnhancedBuilder, ir.Value, ir.IdentifiedStructType], ir.Value]
    default_python_handler: Callable[[tuple[Any, ...]], Any]
    is_ok_tag: Callable[[Any], bool] | None = None
    tag_ast_type: ASTType | None = None
    pack_callback_ok: (
        Callable[[Any, MonadType, Any, _CallFrame, LLVMContext | None], None] | None
    ) = None
    pack_callback_err: Callable[[Any, BaseException, _CallFrame], None] | None = None

    @property
    def resolved_tag_ast_type(self) -> ASTType:
        if self.tag_ast_type is not None:
            return self.tag_ast_type
        if isinstance(self.tag_type, ir.IntType):
            return bool_t if self.tag_type.width == 1 else integer(self.tag_type.width)
        raise TypeError(f"Cannot infer AST tag type for monad {self.family!r}")


_monad_registry: dict[str, MonadDescriptor] = {}


def register_monad(descriptor: MonadDescriptor) -> None:
    """Register a custom ``MonadDescriptor`` globally by ``descriptor.family``."""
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


def _zero_out_struct(out_ptr: Any) -> None:
    struct_obj = out_ptr[0]
    ctypes.memset(out_ptr, 0, ctypes.sizeof(struct_obj))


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


def _status_or_pack_ok(
    out_ptr: Any,
    monad_t: MonadType,
    py_val: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
) -> None:
    _zero_out_struct(out_ptr)
    out_ptr[0].f0 = 0
    if not monad_t.is_void_payload:
        out_ptr[0].f1 = _marshal_struct_field(monad_t.value_type, py_val, frame, context)


def _status_or_pack_err(out_ptr: Any, exc: BaseException, frame: _CallFrame) -> None:
    _zero_out_struct(out_ptr)
    if isinstance(exc, LLVMStatusError):
        code = int(exc.code)
        if code == 0 or code < -(1 << 31) or code >= (1 << 31):
            frame.pending_exception = ValueError(
                f"LLVMStatusError status code must be a non-zero int32, got {code}"
            )
            out_ptr[0].f0 = -1
        else:
            out_ptr[0].f0 = code
        return
    frame.pending_exception = exc
    out_ptr[0].f0 = -1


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


def _maybe_pack_ok(
    out_ptr: Any,
    monad_t: MonadType,
    py_val: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
) -> None:
    _zero_out_struct(out_ptr)
    if monad_t.is_void_payload:
        out_ptr[0].f0 = bool(py_val)
        return
    if py_val is None:
        out_ptr[0].f0 = False
        return
    out_ptr[0].f0 = True
    out_ptr[0].f1 = _marshal_struct_field(monad_t.value_type, py_val, frame, context)


def _maybe_pack_err(out_ptr: Any, exc: BaseException, frame: _CallFrame) -> None:
    _zero_out_struct(out_ptr)
    frame.pending_exception = exc
    out_ptr[0].f0 = False


register_monad(
    MonadDescriptor(
        family="StatusOr",
        tag_type=ir.IntType(32),
        tag_ast_type=int32_t,
        emit_is_ok=_status_or_is_ok,
        emit_ok=_status_or_ok,
        emit_err=_status_or_err,
        emit_propagate=_status_or_propagate,
        default_python_handler=_status_or_python_handler,
        is_ok_tag=lambda tag: tag == 0,
        pack_callback_ok=_status_or_pack_ok,
        pack_callback_err=_status_or_pack_err,
    )
)
register_monad(
    MonadDescriptor(
        family="Maybe",
        tag_type=ir.IntType(1),
        tag_ast_type=bool_t,
        emit_is_ok=_maybe_is_ok,
        emit_ok=_maybe_ok,
        emit_err=_maybe_err,
        emit_propagate=_maybe_propagate,
        default_python_handler=_maybe_python_handler,
        is_ok_tag=bool,
        pack_callback_ok=_maybe_pack_ok,
        pack_callback_err=_maybe_pack_err,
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


class ASTToLLVMTypeVisitor(TypeVisitor[ir.Type]):
    def integer(self, bits: int, signed: bool = True) -> ir.IntType:
        return LLVMType.int(bits)

    def real(self, bits: int) -> ir.Type:
        if bits not in (32, 64):
            raise TypeError(f"no real type with {bits} bits")
        return LLVMType.float() if bits == 32 else LLVMType.double()

    def pointer(self, elem_type: ASTType, readonly: bool = False) -> ir.PointerType:
        return LLVMType.pointer(elem_type._accept(self))

    def cstring(self) -> ir.PointerType:
        return LLVMType.pointer(LLVMType.int(8))

    def array(self, elem_type: ASTType, length: int) -> ir.ArrayType:
        return LLVMType.array(elem_type._accept(self), length)

    def struct(self, field_types: Sequence[ASTType]) -> ir.LiteralStructType:
        return LLVMType.struct([t._accept(self) for t in field_types])

    def void(self) -> ir.VoidType:
        return LLVMType.void()

    def monad(self, monad_type: MonadType) -> ir.IdentifiedStructType:
        val_ir = (
            LLVMType.unresolved_payload()
            if monad_type.is_unresolved_payload
            else monad_type.value_type._accept(self)
        )
        return LLVMType.monad(monad_type.monad_family, val_ir)

    def internal_func(self, return_type: ASTType, param_types: Sequence[ASTType]) -> ir.PointerType:
        return LLVMType.pointer(
            LLVMType.function(return_type._accept(self), [t._accept(self) for t in param_types])
        )

    def func(self, return_type: ASTType, param_types: Sequence[ASTType]) -> ir.PointerType:
        logical_fn = LLVMType.function(
            return_type._accept(self), [t._accept(self) for t in param_types]
        )
        return LLVMType.pointer(_c_abi_trampoline_type(logical_fn))


_ast2llvm_tv = ASTToLLVMTypeVisitor()


def ast2llvm_type(ast_type: ASTType) -> ir.Type:
    if isinstance(ast_type, _UnresolvedPayloadType):
        return LLVMType.unresolved_payload()
    return ast_type._accept(_ast2llvm_tv)


@dataclass(frozen=True)
class _RegisteredCallback:
    name: str
    import_name: str
    cfunc_obj: Any
    addr: int
    return_type: ASTType
    param_types: tuple[ASTType, ...]
    logical_sig: ir.FunctionType
    needs_adapter: bool


# Overloaded intrinsics with a single type suffix but a value x value -> value
# signature (llvmlite's declare_intrinsic would derive a one-argument signature
# or fail on these).
_TWO_ARG_VALUE_INTRINSICS = frozenset({"llvm.maxnum", "llvm.minnum", "llvm.copysign"})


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
        self.imported_symbols: dict[str, int] = {}
        self.new_exports: list[tuple[str, ir.FunctionType, str]] = []

    def intrinsic(self, which: str, *types: ir.Type) -> ir.Function:
        # Overloaded intrinsics whose LLVM name carries a single type suffix but
        # whose signature is value x value -> value (e.g. llvm.maxnum.f64);
        # declare_intrinsic cannot derive these from the type list alone, so the
        # function type is passed explicitly.
        if which in _TWO_ARG_VALUE_INTRINSICS and len(types) == 1:
            fnty = LLVMType.function(types[0], list(types) * 2)
            return self.module.declare_intrinsic(which, list(types), fnty=fnty)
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

    def _emit_registered_callback_adapter(self, reg_cb: _RegisteredCallback) -> ir.Function:
        tramp_sig = _c_abi_trampoline_type(reg_cb.logical_sig)
        raw_fn = self.get_function(tramp_sig, reg_cb.import_name)
        if raw_fn is None:
            raw_fn = self.add_function(tramp_sig, reg_cb.import_name)
            for i, arg_t in enumerate(reg_cb.logical_sig.args):
                if isinstance(arg_t, ir.BaseStructType):
                    raw_fn.args[i].add_attribute("captures(none)")
            if isinstance(reg_cb.logical_sig.return_type, ir.BaseStructType):
                raw_fn.args[-1].add_attribute("captures(none)")

        adapter = self.add_function(reg_cb.logical_sig, reg_cb.name)
        adapter.linkage = "internal"
        bb = adapter.append_basic_block("entry")
        builder = ir.IRBuilder(bb)

        c_args: list[ir.Value] = []
        arg_attrs: dict[int, tuple[str, ...]] = {}
        for i, arg_t in enumerate(reg_cb.logical_sig.args):
            if isinstance(arg_t, ir.BaseStructType):
                slot = builder.alloca(arg_t, name=f"$arg{i}")
                builder.store(adapter.args[i], slot)
                c_args.append(slot)
                arg_attrs[i] = ("captures(none)",)
            else:
                c_args.append(adapter.args[i])

        ret_ty = reg_cb.logical_sig.return_type
        if isinstance(ret_ty, ir.BaseStructType):
            out_slot = builder.alloca(ret_ty, name="$ret")
            out_idx = len(c_args)
            c_args.append(out_slot)
            arg_attrs[out_idx] = ("captures(none)",)
            builder.call(raw_fn, c_args, arg_attrs=arg_attrs)
            builder.ret(builder.load(out_slot, name="$res"))
        elif isinstance(ret_ty, ir.VoidType):
            builder.call(raw_fn, c_args, arg_attrs=arg_attrs)
            builder.ret_void()
        else:
            res = builder.call(raw_fn, c_args, arg_attrs=arg_attrs)
            builder.ret(res)
        return adapter

    def get_or_insert_function(self, sig: ir.FunctionType, name: str) -> ir.Function:
        fun = self.get_function(sig, name)
        if fun is not None:
            return fun
        reg_cb = self.context._registered_callbacks.get(name)
        if reg_cb is not None:
            if sig != reg_cb.logical_sig:
                raise TypeError(f"Wrong signature for function {name}")
            self.imported_symbols[reg_cb.import_name] = reg_cb.addr
            if reg_cb.needs_adapter:
                return self._emit_registered_callback_adapter(reg_cb)
            return self.add_function(sig, name)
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
        self._registered_callbacks: dict[str, _RegisteredCallback] = {}
        self._trackers: list[llvm.ResourceTracker] = []
        self.last_ir: str | None = None
        self.type_handlers: dict[str, Callable[[tuple[Any, ...]], Any]] = {
            family: desc.default_python_handler for family, desc in _monad_registry.items()
        }
        self._funptr_trampoline_cache: dict[tuple[ASTType, int], Callable[..., Any]] = {}

    def register_type_handler(
        self, type_key: str, handler: Callable[[tuple[Any, ...]], Any]
    ) -> None:
        self.type_handlers[type_key] = handler

    def register_callback(
        self,
        name: str,
        py_fn: Callable[..., Any],
        return_type: ASTType,
        param_types: Sequence[ASTType],
    ) -> extern:
        if name in self._registered_callbacks or name in self.exported_functions:
            raise ValueError(f"Symbol {name!r} is already registered in this LLVMContext")
        cfunc_obj = _make_python_callback_cfunc(py_fn, return_type, param_types, context=self)
        addr = ctypes.cast(cfunc_obj, ctypes.c_void_p).value
        assert addr is not None
        logical_sig = LLVMType.function(
            ast2llvm_type(return_type), [ast2llvm_type(t) for t in param_types]
        )
        needs_adapter = _needs_c_abi_trampoline(logical_sig)
        import_name = f"{name}__py_cb" if needs_adapter else name
        self._registered_callbacks[name] = _RegisteredCallback(
            name=name,
            import_name=import_name,
            cfunc_obj=cfunc_obj,
            addr=addr,
            return_type=return_type,
            param_types=tuple(param_types),
            logical_sig=logical_sig,
            needs_adapter=needs_adapter,
        )
        return extern(name, return_type, param_types)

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
        for sym_name, sym_addr in unit.imported_symbols.items():
            builder.import_symbol(sym_name, sym_addr)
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

    def compile_funptr(
        self,
        unit: CompilationUnit,
        llvm_fun: ir.Function,
        arg_ast_types: Sequence[ASTType],
        ret_ast_type: ASTType,
    ) -> Callable[..., Any]:
        fn_ty = llvm_type_fun(llvm_fun.type)
        if _needs_c_abi_trampoline(fn_ty):
            tramp = _make_c_abi_trampoline(unit, llvm_fun, fn_ty)
            addr, tracker = self.link_unit(unit, tramp)
            return _wrap_ast_callable(
                arg_ast_types,
                ret_ast_type,
                addr,
                use_c_abi_tramp=True,
                keepalive=(self, tracker),
                type_handlers=self.type_handlers,
                context=self,
            )

        addr, tracker = self.link_unit(unit, llvm_fun)
        return _wrap_ast_callable(
            arg_ast_types,
            ret_ast_type,
            addr,
            use_c_abi_tramp=False,
            keepalive=(self, tracker),
            type_handlers=self.type_handlers,
            context=self,
        )

    def wrap_returned_funptr(
        self,
        fn_ast_type: func_type | _InternalFuncType,
        addr: int,
        keepalive: Any = None,
        type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
    ) -> Callable[..., Any]:
        active_handlers = self.type_handlers if type_handlers is None else type_handlers
        logical_sig = LLVMType.function(
            ast2llvm_type(fn_ast_type.return_type),
            [ast2llvm_type(t) for t in fn_ast_type.param_types],
        )
        needs_tramp = _needs_c_abi_trampoline(logical_sig)
        if not needs_tramp:
            return _wrap_ast_callable(
                fn_ast_type.param_types,
                fn_ast_type.return_type,
                addr,
                use_c_abi_tramp=False,
                keepalive=keepalive,
                type_handlers=active_handlers,
                context=self,
            )
        if isinstance(fn_ast_type, func_type):
            # func_type pointers already use the C-ABI trampoline calling convention!
            return _wrap_ast_callable(
                fn_ast_type.param_types,
                fn_ast_type.return_type,
                addr,
                use_c_abi_tramp=True,
                keepalive=keepalive,
                type_handlers=active_handlers,
                context=self,
            )
        cache_key = (fn_ast_type, addr)
        if cache_key in self._funptr_trampoline_cache:
            return self._funptr_trampoline_cache[cache_key]
        unit = self.new_unit()
        tramp = _make_indirect_c_abi_trampoline(unit, addr, logical_sig)
        tramp_addr, tracker = self.link_unit(unit, tramp)
        wrapped = _wrap_ast_callable(
            fn_ast_type.param_types,
            fn_ast_type.return_type,
            tramp_addr,
            use_c_abi_tramp=True,
            keepalive=(self, tracker, keepalive),
            type_handlers=active_handlers,
            context=self,
        )
        self._funptr_trampoline_cache[cache_key] = wrapped
        return wrapped


def py_const_ast_type(py_v: Any) -> ASTType:
    if isinstance(py_v, bool):
        return bool_t
    if isinstance(py_v, int):
        if -(1 << 31) <= py_v < (1 << 31):
            return int32_t
        if -(1 << 63) <= py_v < (1 << 63):
            return int64_t
        if 0 <= py_v < (1 << 64):
            return uint64_t
        raise OverflowError(f"Integer constant {py_v} does not fit in 64 bits")
    if isinstance(py_v, float):
        return double_t
    if isinstance(py_v, str):
        return array(int8_t, len(py_v.encode("utf-8")) + 1)
    if isinstance(py_v, bytes):
        return array(int8_t, len(py_v) + 1)
    return void_t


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


def _get_or_create_struct_ctype(field_ctypes: Sequence[Any]) -> type[ctypes.Structure]:
    key = tuple(field_ctypes)
    if key not in _struct_ctypes_cache:
        fields = [(f"f{i}", ct) for i, ct in enumerate(key)]
        _struct_ctypes_cache[key] = type(
            f"LLVMStruct_{len(_struct_ctypes_cache)}",
            (ctypes.Structure,),
            {"_fields_": fields},
        )
    return _struct_ctypes_cache[key]


def ast_ctypes_type(ast_t: ASTType) -> Any:
    if isinstance(ast_t, integer):
        if ast_t.bits == 1:
            return ctypes.c_bool
        if ast_t.signed:
            if ast_t.bits <= 8:
                return ctypes.c_int8
            if ast_t.bits <= 16:
                return ctypes.c_int16
            if ast_t.bits <= 32:
                return ctypes.c_int32
            return ctypes.c_int64
        if ast_t.bits <= 8:
            return ctypes.c_uint8
        if ast_t.bits <= 16:
            return ctypes.c_uint16
        if ast_t.bits <= 32:
            return ctypes.c_uint32
        return ctypes.c_uint64
    if isinstance(ast_t, real):
        return ctypes.c_float if ast_t.bits == 32 else ctypes.c_double
    if isinstance(ast_t, _CStringType):
        return ctypes.c_char_p
    if isinstance(ast_t, pointer):
        elem = ast_t.element
        if isinstance(elem, (_VoidType, func_type, _InternalFuncType)):
            return ctypes.c_void_p
        return ctypes.POINTER(ast_ctypes_type(elem))
    if isinstance(ast_t, (func_type, _InternalFuncType)):
        return ctypes.c_void_p
    if isinstance(ast_t, array):
        return ast_ctypes_type(ast_t.element) * ast_t.length
    if isinstance(ast_t, struct):
        return _get_or_create_struct_ctype([ast_ctypes_type(el) for el in ast_t.types])
    if isinstance(ast_t, MonadType):
        return _get_or_create_struct_ctype([ast_ctypes_type(el) for el in ast_t.fields])
    if isinstance(ast_t, _VoidType):
        return None
    raise TypeError(f"Cannot convert AST type {ast_t} to ctypes")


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
        return _get_or_create_struct_ctype([ctypes_type(el) for el in llvm_t.elements])
    if isinstance(llvm_t, ir.VoidType):
        return None
    raise TypeError(f"Cannot convert llvm type {llvm_t} to ctypes")


_NATIVE_ENDIAN_PREFIX = "<" if sys.byteorder == "little" else ">"
_OPPOSITE_ENDIAN_PREFIXES = (">", "!") if sys.byteorder == "little" else ("<",)


def _expected_buffer_formats(
    elem_t: ASTType, *, readonly: bool = False
) -> tuple[tuple[str, ...], int]:
    if isinstance(elem_t, integer):
        if elem_t.bits == 1:
            return (("?",), 1)
        if elem_t.bits == 8:
            if elem_t.signed:
                return (("b", "B") if readonly else ("b",), 1)
            return (("B",), 1)
        if elem_t.bits == 16:
            return (("h",) if elem_t.signed else ("H",), 2)
        if elem_t.bits == 32:
            return (("i", "l") if elem_t.signed else ("I", "L"), 4)
        if elem_t.bits == 64:
            return (("q", "l", "n") if elem_t.signed else ("Q", "L", "N"), 8)
    if isinstance(elem_t, real):
        if elem_t.bits == 32:
            return (("f",), 4)
        if elem_t.bits == 64:
            return (("d",), 8)
    raise TypeError(
        f"Buffer Protocol marshaling is only supported for scalar pointers, got {elem_t}"
    )


def _validate_buffer_dtype(view: Py_buffer, elem_t: ASTType, *, readonly: bool = False) -> None:
    expected_codes, expected_size = _expected_buffer_formats(elem_t, readonly=readonly)
    raw_fmt = "B" if view.format is None else view.format.decode("ascii", errors="replace")
    fmt = raw_fmt
    if (
        fmt
        and fmt[0] in ("@", "=", "|", _NATIVE_ENDIAN_PREFIX)
        or (fmt and fmt[0] == "!" and sys.byteorder == "big")
    ):
        fmt = fmt[1:]
    elif fmt and fmt[0] in _OPPOSITE_ENDIAN_PREFIXES:
        raise TypeError(
            f"Non-native byte order in buffer format {raw_fmt!r} for element type {elem_t}"
        )
    if fmt not in expected_codes or view.itemsize != expected_size:
        raise TypeError(
            f"Buffer format {raw_fmt!r} (itemsize={view.itemsize}) does not match "
            f"expected element type {elem_t}"
        )


def _acquire_buffer_ptr(py_v: Any, ptr_t: pointer, frame: _CallFrame) -> Any:
    """Acquire a C-contiguous Buffer Protocol view and return a typed raw pointer.

    Note: the returned pointer carries no length metadata; callers must pass
    the element count explicitly to the compiled function.
    """
    flags = _PyBUF_C_CONTIGUOUS | _PyBUF_FORMAT
    if not ptr_t.readonly:
        flags |= _PyBUF_WRITABLE
    view = Py_buffer()
    _PyObject_GetBuffer(py_v, ctypes.byref(view), flags)
    try:
        _validate_buffer_dtype(view, ptr_t.element, readonly=ptr_t.readonly)
        elem_ctype = ast_ctypes_type(ptr_t.element)
        alignment = ctypes.alignment(elem_ctype)
        if view.buf and alignment > 1 and (view.buf % alignment) != 0:
            raise ValueError(
                f"Buffer address {view.buf:#x} is not aligned to {alignment} bytes "
                f"for element type {ptr_t.element}"
            )
    except BaseException:
        _PyBuffer_Release(ctypes.byref(view))
        raise
    frame.buffers.append(view)
    return ctypes.cast(view.buf, ctypes.POINTER(elem_ctype))


def _pack_ast_ctypes_struct(
    ast_t: struct | MonadType,
    py_v: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
) -> ctypes.Structure:
    struct_cls = ast_ctypes_type(ast_t)
    if isinstance(py_v, struct_cls):
        return py_v
    field_types = ast_t.types if isinstance(ast_t, struct) else ast_t.fields
    if isinstance(py_v, Sequence) and not isinstance(py_v, (str, bytes, bytearray)):
        if len(py_v) != len(field_types):
            raise TypeError(
                f"Expected {len(field_types)} fields for struct {ast_t}, got {len(py_v)}"
            )
        packed_fields = [
            _marshal_struct_field(ft, fv, frame, context)
            for ft, fv in zip(field_types, py_v, strict=True)
        ]
        return struct_cls(*packed_fields)
    raise TypeError(
        f"Expected {struct_cls.__name__} or tuple for {ast_t}, got {type(py_v).__name__}"
    )


def _marshal_struct_field(
    field_t: ASTType,
    py_v: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
) -> Any:
    if isinstance(field_t, (struct, MonadType)):
        return _pack_ast_ctypes_struct(field_t, py_v, frame, context)
    val = _to_ast_ctypes_arg(field_t, py_v, frame, context, byref_structs=False)
    if val is None and isinstance(field_t, pointer):
        return ctypes.cast(None, ast_ctypes_type(field_t))
    if isinstance(val, _CDATA_BASE) and isinstance(field_t, pointer):
        expected_ptr_cls = ast_ctypes_type(field_t)
        if isinstance(val, expected_ptr_cls):
            return val
        if isinstance(field_t.element, (_VoidType, func_type, _InternalFuncType)):
            return ctypes.cast(val, expected_ptr_cls)
        elem_ctype = ast_ctypes_type(field_t.element)
        if isinstance(val, ctypes.Array) and val._type_ is elem_ctype:
            return ctypes.cast(val, expected_ptr_cls)
        raise TypeError(
            f"Expected pointer to {field_t.element} in struct field, got {type(val).__name__}"
        )
    return val


def _to_ast_ctypes_arg(
    ast_t: ASTType,
    py_v: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
    byref_structs: bool = False,
) -> Any:
    if isinstance(ast_t, (struct, MonadType)):
        packed = _pack_ast_ctypes_struct(ast_t, py_v, frame, context)
        return ctypes.byref(packed) if byref_structs else packed

    if isinstance(ast_t, _CStringType):
        if isinstance(py_v, str):
            encoded = py_v.encode("utf-8")
            frame.keepalives.append(encoded)
            return encoded
        return py_v

    if isinstance(ast_t, func_type):
        if py_v is None:
            return None
        if isinstance(py_v, _CDATA_BASE):
            return ctypes.cast(py_v, ctypes.c_void_p)
        if isinstance(py_v, int):
            return py_v
        if callable(py_v):
            cfunc_obj = _make_python_callback_cfunc(
                py_v, ast_t.return_type, ast_t.param_types, context=context
            )
            frame.keepalives.append(cfunc_obj)
            return ctypes.cast(cfunc_obj, ctypes.c_void_p)
        raise TypeError(f"Expected callable for {ast_t}, got {type(py_v).__name__}")

    if isinstance(ast_t, pointer):
        if py_v is None:
            return None
        elem = ast_t.element
        if isinstance(elem, (_VoidType, func_type, _InternalFuncType)):
            if isinstance(py_v, (ctypes.Array, ctypes._Pointer)):
                return ctypes.cast(py_v, ctypes.c_void_p)
            return py_v
        elem_ctype = ast_ctypes_type(elem)
        if isinstance(py_v, _CDATA_BASE):
            # Safely decay POINTER(T[N]) -> POINTER(T) when element types match
            if (
                isinstance(py_v, ctypes._Pointer)
                and issubclass(py_v._type_, ctypes.Array)
                and py_v._type_._type_ is elem_ctype
            ):
                return ctypes.cast(py_v, ctypes.POINTER(elem_ctype))
            return py_v
        if _PyObject_CheckBuffer(py_v) == 1:
            return _acquire_buffer_ptr(py_v, ast_t, frame)
        return py_v

    return py_v


def _from_ast_ctypes_result(
    ast_t: ASTType,
    res: Any,
    keepalive: Any = None,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
    context: LLVMContext | None = None,
) -> Any:
    if isinstance(ast_t, _VoidType):
        return None
    if isinstance(ast_t, _CStringType):
        if isinstance(res, bytes):
            return res.decode("utf-8")
        return res
    if isinstance(ast_t, struct):
        return tuple(
            _from_ast_ctypes_result(
                el_t,
                getattr(res, f"f{i}"),
                keepalive=keepalive,
                type_handlers=type_handlers,
                context=context,
            )
            for i, el_t in enumerate(ast_t.types)
        )
    if isinstance(ast_t, MonadType):
        desc = get_monad_descriptor(ast_t.monad_family)
        tag = _from_ast_ctypes_result(
            ast_t.fields[0],
            res.f0,
            keepalive=keepalive,
            type_handlers=type_handlers,
            context=context,
        )
        if len(ast_t.fields) > 1:
            if desc.is_ok_tag is not None and not desc.is_ok_tag(tag):
                fields: tuple[Any, ...] = (tag, None)
            else:
                payload = _from_ast_ctypes_result(
                    ast_t.fields[1],
                    res.f1,
                    keepalive=keepalive,
                    type_handlers=type_handlers,
                    context=context,
                )
                fields = (tag, payload)
        else:
            fields = (tag,)
        if type_handlers is not None:
            ast_key = str(ast_t)
            if ast_key in type_handlers:
                return type_handlers[ast_key](fields)
            ir_t = ast2llvm_type(ast_t)
            if isinstance(ir_t, ir.IdentifiedStructType) and ir_t.name in type_handlers:
                return type_handlers[ir_t.name](fields)
            if ast_t.monad_family in type_handlers:
                return type_handlers[ast_t.monad_family](fields)
        return fields
    if isinstance(ast_t, (func_type, _InternalFuncType)):
        if not res:
            return None
        if context is not None:
            return context.wrap_returned_funptr(
                ast_t, res, keepalive=keepalive, type_handlers=type_handlers
            )
        fn_ir = LLVMType.function(
            ast2llvm_type(ast_t.return_type), [ast2llvm_type(t) for t in ast_t.param_types]
        )
        return llvm_funptr(fn_ir, res, keepalive=keepalive, type_handlers=type_handlers)
    return res


def _callback_restype(ret_t: ASTType) -> Any:
    if isinstance(ret_t, (_VoidType, struct, MonadType)):
        return None
    if isinstance(ret_t, (pointer, _CStringType, func_type, _InternalFuncType)):
        # ctypes callbacks cannot use POINTER(T) subclasses as restype; c_void_p matches C ABI.
        return ctypes.c_void_p
    return ast_ctypes_type(ret_t)


def _callback_zero_return(ret_t: ASTType) -> Any:
    if isinstance(ret_t, _VoidType):
        return None
    if isinstance(ret_t, real):
        return 0.0
    if isinstance(ret_t, integer) and ret_t.bits == 1:
        return False
    return 0


def _to_callback_scalar_return(
    ret_t: ASTType,
    py_res: Any,
    frame: _CallFrame,
    context: LLVMContext | None,
) -> Any:
    if isinstance(ret_t, _VoidType):
        return None
    if isinstance(ret_t, _CStringType):
        if py_res is None:
            return 0
        raw = py_res.encode("utf-8") if isinstance(py_res, str) else bytes(py_res)
        cbuf = ctypes.create_string_buffer(raw)
        frame.keepalives.append(cbuf)
        return ctypes.addressof(cbuf)
    if isinstance(ret_t, (pointer, func_type)):
        c_val = _to_ast_ctypes_arg(ret_t, py_res, frame, context, byref_structs=False)
        if c_val is None:
            return 0
        if isinstance(c_val, int):
            return c_val
        addr = ctypes.cast(c_val, ctypes.c_void_p).value
        return 0 if addr is None else addr
    return py_res


def _from_callback_c_arg(
    param_t: ASTType,
    c_arg: Any,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None,
    context: LLVMContext | None,
) -> Any:
    if isinstance(param_t, (struct, MonadType)):
        return _from_ast_ctypes_result(
            param_t, c_arg[0], type_handlers=type_handlers, context=context
        )
    if isinstance(param_t, (_CStringType, func_type, _InternalFuncType)):
        return _from_ast_ctypes_result(param_t, c_arg, type_handlers=type_handlers, context=context)
    return c_arg


def _contains_pointer_or_cstring(ast_t: ASTType) -> bool:
    if isinstance(ast_t, (pointer, _CStringType)):
        return True
    if isinstance(ast_t, struct):
        return any(_contains_pointer_or_cstring(el) for el in ast_t.types)
    if isinstance(ast_t, MonadType):
        return not ast_t.is_void_payload and _contains_pointer_or_cstring(ast_t.value_type)
    return False


def _report_unraisable(exc: BaseException) -> None:
    def _raiser() -> None:
        raise exc

    ctypes.CFUNCTYPE(None)(_raiser)()


def _make_python_callback_cfunc(
    py_fn: Callable[..., Any],
    ret_t: ASTType,
    param_ts: Sequence[ASTType],
    context: LLVMContext | None,
) -> Any:
    c_param_types = [
        ctypes.POINTER(ast_ctypes_type(pt))
        if isinstance(pt, (struct, MonadType))
        else ast_ctypes_type(pt)
        for pt in param_ts
    ]
    has_sret = isinstance(ret_t, (struct, MonadType))
    returns_borrowed_memory = _contains_pointer_or_cstring(ret_t)
    type_handlers = None if context is None else context.type_handlers

    if has_sret:
        out_cls = ast_ctypes_type(ret_t)
        cproto = ctypes.CFUNCTYPE(None, *c_param_types, ctypes.POINTER(out_cls))
        monad_desc = (
            get_monad_descriptor(ret_t.monad_family) if isinstance(ret_t, MonadType) else None
        )

        def sret_cb(*raw_args: Any) -> None:
            c_in_args, out_ptr = raw_args[:-1], raw_args[-1]
            active_frame = _current_call_frame()
            owns_frame = active_frame is None
            frame = _push_call_frame() if active_frame is None else active_frame
            try:
                if frame.pending_exception is not None:
                    existing = frame.pending_exception
                    if (
                        isinstance(ret_t, MonadType)
                        and monad_desc is not None
                        and monad_desc.pack_callback_err is not None
                    ):
                        monad_desc.pack_callback_err(out_ptr, existing, frame)
                        frame.pending_exception = existing
                    else:
                        _zero_out_struct(out_ptr)
                    return
                try:
                    if owns_frame and returns_borrowed_memory:
                        raise RuntimeError(
                            f"Callback returning {ret_t} cannot be invoked outside an active "
                            f"JIT call frame"
                        )
                    py_args = [
                        _from_callback_c_arg(pt, ca, type_handlers, context)
                        for pt, ca in zip(param_ts, c_in_args, strict=True)
                    ]
                    py_res = py_fn(*py_args)
                    if isinstance(ret_t, MonadType):
                        assert monad_desc is not None
                        if monad_desc.pack_callback_ok is not None:
                            monad_desc.pack_callback_ok(out_ptr, ret_t, py_res, frame, context)
                        else:
                            out_ptr[0] = _pack_ast_ctypes_struct(ret_t, py_res, frame, context)
                    else:
                        assert isinstance(ret_t, struct)
                        out_ptr[0] = _pack_ast_ctypes_struct(ret_t, py_res, frame, context)
                except BaseException as exc:
                    if isinstance(ret_t, MonadType):
                        assert monad_desc is not None
                        if monad_desc.pack_callback_err is not None:
                            monad_desc.pack_callback_err(out_ptr, exc, frame)
                        else:
                            _zero_out_struct(out_ptr)
                            frame.pending_exception = exc
                    else:
                        _zero_out_struct(out_ptr)
                        frame.pending_exception = exc
            finally:
                if owns_frame:
                    pending = frame.pending_exception
                    frame.pending_exception = None
                    _pop_call_frame(frame)
                    if pending is not None:
                        _report_unraisable(pending)

        return cproto(sret_cb)

    cproto = ctypes.CFUNCTYPE(_callback_restype(ret_t), *c_param_types)

    def scalar_cb(*c_in_args: Any) -> Any:
        active_frame = _current_call_frame()
        owns_frame = active_frame is None
        frame = _push_call_frame() if active_frame is None else active_frame
        try:
            if frame.pending_exception is not None:
                return _callback_zero_return(ret_t)
            try:
                if owns_frame and returns_borrowed_memory:
                    raise RuntimeError(
                        f"Callback returning {ret_t} cannot be invoked outside an active "
                        f"JIT call frame"
                    )
                py_args = [
                    _from_callback_c_arg(pt, ca, type_handlers, context)
                    for pt, ca in zip(param_ts, c_in_args, strict=True)
                ]
                py_res = py_fn(*py_args)
                return _to_callback_scalar_return(ret_t, py_res, frame, context)
            except BaseException as exc:
                frame.pending_exception = exc
                return _callback_zero_return(ret_t)
        finally:
            if owns_frame:
                pending = frame.pending_exception
                frame.pending_exception = None
                _pop_call_frame(frame)
                if pending is not None:
                    _report_unraisable(pending)

    return cproto(scalar_cb)


def _wrap_ast_callable(
    arg_ast_types: Sequence[ASTType],
    ret_ast_type: ASTType,
    addr: int,
    use_c_abi_tramp: bool,
    keepalive: Any,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None,
    context: LLVMContext | None,
) -> Callable[..., Any]:
    arg_types_tuple = tuple(arg_ast_types)
    has_sret = use_c_abi_tramp and isinstance(ret_ast_type, (struct, MonadType))
    c_param_types = [
        ctypes.POINTER(ast_ctypes_type(t))
        if (use_c_abi_tramp and isinstance(t, (struct, MonadType)))
        else ast_ctypes_type(t)
        for t in arg_types_tuple
    ]

    if has_sret:
        out_struct_cls = ast_ctypes_type(ret_ast_type)
        cproto = ctypes.CFUNCTYPE(None, *c_param_types, ctypes.POINTER(out_struct_cls))
    else:
        cproto = ctypes.CFUNCTYPE(ast_ctypes_type(ret_ast_type), *c_param_types)
    cfunc = cproto(addr)

    def wrapper(*args: Any) -> Any:
        frame = _push_call_frame()
        try:
            cargs = [
                _to_ast_ctypes_arg(
                    t,
                    a,
                    frame=frame,
                    context=context,
                    byref_structs=use_c_abi_tramp,
                )
                for t, a in zip(arg_types_tuple, args, strict=True)
            ]
            if has_sret:
                out = out_struct_cls()
                cfunc(*cargs, ctypes.byref(out))
                raw_res: Any = out
            else:
                raw_res = cfunc(*cargs)
            if frame.pending_exception is not None:
                exc = frame.pending_exception
                frame.pending_exception = None
                raise exc
            return _from_ast_ctypes_result(
                ret_ast_type,
                raw_res,
                keepalive=keepalive,
                type_handlers=type_handlers,
                context=context,
            )
        finally:
            _pop_call_frame(frame)

    wrapper._jit_keepalive = keepalive  # type: ignore[attr-defined]
    return wrapper


def _from_ir_ctypes_result(
    llvm_t: ir.Type,
    res: Any,
    keepalive: Any = None,
    type_handlers: Mapping[str, Callable[[tuple[Any, ...]], Any]] | None = None,
) -> Any:
    if llvm_t == LLVMType.pointer(LLVMType.int(8)):
        if isinstance(res, bytes):
            return res.decode("utf-8")
        return res
    if isinstance(llvm_t, ir.BaseStructType):
        monad_info = llvm_monad_info(llvm_t)
        if monad_info is not None:
            desc = get_monad_descriptor(monad_info[0])
            tag = _from_ir_ctypes_result(
                llvm_t.elements[0],
                res.f0,
                keepalive=keepalive,
                type_handlers=type_handlers,
            )
            if len(llvm_t.elements) > 1:
                if desc.is_ok_tag is not None and not desc.is_ok_tag(tag):
                    fields: tuple[Any, ...] = (tag, None)
                else:
                    payload = _from_ir_ctypes_result(
                        llvm_t.elements[1],
                        res.f1,
                        keepalive=keepalive,
                        type_handlers=type_handlers,
                    )
                    fields = (tag, payload)
            else:
                fields = (tag,)
        else:
            fields = tuple(
                _from_ir_ctypes_result(
                    el_t,
                    getattr(res, f"f{i}"),
                    keepalive=keepalive,
                    type_handlers=type_handlers,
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
) -> Callable[..., Any]:
    cproto = ctypes.CFUNCTYPE(
        ctypes_type(llvm_t.return_type),
        *(ctypes_type(t) for t in llvm_t.args),
    )
    cfunc = cproto(ptr)
    ret_type = llvm_t.return_type

    def wrapper(*args: Any) -> Any:
        cargs = [
            a.encode("utf-8")
            if (t == LLVMType.pointer(LLVMType.int(8)) and isinstance(a, str))
            else a
            for t, a in zip(llvm_t.args, args, strict=True)
        ]
        res = cfunc(*cargs)
        return _from_ir_ctypes_result(
            ret_type, res, keepalive=keepalive, type_handlers=type_handlers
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


class EnhancedBuilder(ir.IRBuilder):
    def __init__(self, basic_block: ir.Block, unit: CompilationUnit) -> None:
        super().__init__(basic_block)
        self._unit = unit

    @staticmethod
    def new(basic_block: ir.Block, unit: CompilationUnit) -> EnhancedBuilder:
        return EnhancedBuilder(basic_block, unit)

    def alloca_in_entry(self, llvm_t: ir.Type, name: str = "") -> ir.AllocaInstr:
        with self.goto_entry_block():
            return self.alloca(llvm_t, name=name)

    def _coerce_monad(
        self,
        family: str,
        dst_ir: ir.IdentifiedStructType,
        src_is_unresolved: bool,
        src_is_void: bool,
        dst_is_void: bool,
        llvm_v: ir.Value,
        coerce_payload: Callable[[ir.Value], ir.Value],
        src_desc: Any,
        dst_desc: Any,
    ) -> ir.Value:
        if src_is_unresolved:
            return get_monad_descriptor(family).emit_propagate(self, llvm_v, dst_ir)
        if src_is_void or dst_is_void:
            raise TypeError(f"Cannot convert {src_desc} to {dst_desc}")
        tag = self.extract_value(llvm_v, 0)
        payload = coerce_payload(self.extract_value(llvm_v, 1))
        agg: ir.Value = ir.Constant(dst_ir, ir.Undefined)
        agg = self.insert_value(agg, tag, 0)
        return self.insert_value(agg, payload, 1)

    def _coerce_struct(
        self,
        dst_ir: ir.Type,
        llvm_v: ir.Value,
        count: int,
        coerce_elem: Callable[[int, ir.Value], ir.Value],
    ) -> ir.Value:
        agg_s: ir.Value = ir.Constant(dst_ir, ir.Undefined)
        for i in range(count):
            src_el = self.extract_value(llvm_v, i)
            agg_s = self.insert_value(agg_s, coerce_elem(i, src_el), i)
        return agg_s

    def coerce(
        self, llvm_t: ir.Type, llvm_v: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        if llvm_t == llvm_v.type:
            return llvm_v
        if isinstance(llvm_t, ir.IntType) and llvm_t.width == 1:
            if isinstance(llvm_v.type, ir.PointerType):
                return self.icmp_unsigned("!=", llvm_v, ir.Constant(llvm_v.type, None), name=name)
            return self.cmp("ne", llvm_v, llvm_rt_value(llvm_v.type, 0), name)
        if isinstance(llvm_t, ir.IntType):
            if isinstance(llvm_v.type, ir.IntType):
                if llvm_v.type.width <= llvm_t.width:
                    if signed and llvm_v.type.width > 1:
                        return self.sext(llvm_v, llvm_t, name=name)
                    return self.zext(llvm_v, llvm_t, name=name)
                return self.trunc(llvm_v, llvm_t, name=name)
            if llvm_is_number(llvm_v.type):
                return (
                    self.fptosi(llvm_v, llvm_t, name=name)
                    if signed
                    else self.fptoui(llvm_v, llvm_t, name=name)
                )
            return llvm_v
        if llvm_is_number(llvm_t):
            if llvm_is_int(llvm_v.type):
                return (
                    self.sitofp(llvm_v, llvm_t, name=name)
                    if (signed and llvm_v.type.width > 1)
                    else self.uitofp(llvm_v, llvm_t, name=name)
                )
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
            return self._coerce_monad(
                dst_monad[0],
                llvm_t,
                llvm_is_unresolved(src_monad[1]),
                isinstance(src_monad[1], ir.VoidType),
                isinstance(dst_monad[1], ir.VoidType),
                llvm_v,
                lambda val: self.coerce(dst_monad[1], val, name=name),
                llvm_v.type,
                llvm_t,
            )
        if (
            isinstance(llvm_t, ir.LiteralStructType)
            and isinstance(llvm_v.type, ir.LiteralStructType)
            and len(llvm_t.elements) == len(llvm_v.type.elements)
        ):
            return self._coerce_struct(
                llvm_t,
                llvm_v,
                len(llvm_t.elements),
                lambda i, el: self.coerce(llvm_t.elements[i], el, name=name),
            )
        raise TypeError(f"Cannot convert {llvm_v.type} to {llvm_t}")

    def coerce_ast(
        self, dst_t: ASTType, src_t: ASTType, llvm_v: ir.Value, name: str = ""
    ) -> ir.Value:
        dst_ir = ast2llvm_type(dst_t)
        if dst_t == src_t and dst_ir == llvm_v.type:
            return llvm_v
        if isinstance(dst_t, integer) and dst_t.bits == 1:
            return self.coerce(LLVMType.int(1), llvm_v, name=name)
        if isinstance(dst_t, integer) and isinstance(src_t, integer):
            if dst_t.bits == src_t.bits:
                return llvm_v
            return self.coerce(dst_ir, llvm_v, name=name, signed=src_t.signed)
        if isinstance(dst_t, integer) and isinstance(src_t, real):
            return self.coerce(dst_ir, llvm_v, name=name, signed=dst_t.signed)
        if isinstance(dst_t, real) and isinstance(src_t, integer):
            return self.coerce(dst_ir, llvm_v, name=name, signed=src_t.signed)
        if isinstance(dst_t, real) and isinstance(src_t, real):
            return self.coerce(dst_ir, llvm_v, name=name)
        if isinstance(dst_t, pointer):
            if isinstance(src_t, pointer) and dst_t.element == src_t.element:
                if src_t.readonly and not dst_t.readonly:
                    raise TypeError(f"Cannot convert read-only {src_t} to mutable {dst_t}")
                return llvm_v
            if (
                isinstance(src_t, _CStringType)
                and dst_t.readonly
                and isinstance(dst_t.element, integer)
                and dst_t.element.bits == 8
            ):
                return llvm_v
            if isinstance(src_t, array) and dst_t.readonly:
                if dst_t.element == src_t.element or (
                    isinstance(dst_t.element, integer)
                    and dst_t.element.bits == 8
                    and src_t.element == int8_t
                ):
                    return self.coerce(dst_ir, llvm_v, name=name)
            raise TypeError(f"Cannot convert {src_t} to {dst_t}")
        if isinstance(dst_t, _CStringType):
            if isinstance(src_t, array) and src_t.element == int8_t:
                return self.coerce(dst_ir, llvm_v, name=name)
            raise TypeError(f"Cannot convert {src_t} to {dst_t}")
        if (
            isinstance(dst_t, MonadType)
            and isinstance(src_t, MonadType)
            and dst_t.monad_family == src_t.monad_family
        ):
            assert isinstance(dst_ir, ir.IdentifiedStructType)
            return self._coerce_monad(
                dst_t.monad_family,
                dst_ir,
                src_t.is_unresolved_payload,
                isinstance(src_t.value_type, _VoidType),
                isinstance(dst_t.value_type, _VoidType),
                llvm_v,
                lambda val: self.coerce_ast(dst_t.value_type, src_t.value_type, val, name=name),
                src_t,
                dst_t,
            )
        if (
            isinstance(dst_t, struct)
            and isinstance(src_t, struct)
            and len(dst_t.types) == len(src_t.types)
        ):
            return self._coerce_struct(
                dst_ir,
                llvm_v,
                len(dst_t.types),
                lambda i, el: self.coerce_ast(dst_t.types[i], src_t.types[i], el, name=name),
            )
        if (
            isinstance(dst_t, func_type)
            and isinstance(src_t, _InternalFuncType)
            and dst_t.return_type == src_t.return_type
            and dst_t.param_types == src_t.param_types
        ):
            fn_ir = llvm_type_fun(llvm_v.type)
            if not _needs_c_abi_trampoline(fn_ir):
                return llvm_v
            if isinstance(llvm_v, ir.Function):
                return _make_c_abi_trampoline(self._unit, llvm_v, fn_ir)
            raise TypeError(f"Cannot coerce dynamic internal function value to C-ABI {dst_t}")
        raise TypeError(f"Cannot convert {src_t} to {dst_t}")

    def neg(self, llvm_v: ir.Value, name: str = "", signed: bool = True) -> ir.Value:
        if llvm_is_int(llvm_v.type):
            return super().neg(llvm_v, name=name)
        if llvm_is_number(llvm_v.type):
            return self.fneg(llvm_v, name=name)
        raise NotImplementedError()

    def abs(self, llvm_v: ir.Value, name: str = "", signed: bool = True) -> ir.Value:
        if llvm_is_int(llvm_v.type):
            if not signed:
                return llvm_v
            neg_v = self.neg(llvm_v)
            pos = self.icmp_signed(">=", llvm_v, ir.Constant(llvm_v.type, 0))
            return self.select(pos, llvm_v, neg_v, name=name)
        if llvm_is_number(llvm_v.type):
            neg_v = self.neg(llvm_v)
            pos = self.fcmp_ordered(">=", llvm_v, ir.Constant(llvm_v.type, 0.0))
            return self.select(pos, llvm_v, neg_v, name=name)
        raise NotImplementedError()

    def add(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().add(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fadd(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def sub(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().sub(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fsub(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def mul(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return super().mul(llvm_v1, llvm_v2, name=name)
        if llvm_is_number(ty):
            return self.fmul(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def rshift(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        if signed:
            return self.ashr(llvm_v1, llvm_v2, name=name)
        return self.lshr(llvm_v1, llvm_v2, name=name)

    def div(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return (
                self.sdiv(llvm_v1, llvm_v2, name=name)
                if signed
                else self.udiv(llvm_v1, llvm_v2, name=name)
            )
        if llvm_is_number(ty):
            return self.fdiv(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def floordiv(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            if not signed:
                return self.udiv(llvm_v1, llvm_v2, name=name)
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

    def mod(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty):
            return (
                self.srem(llvm_v1, llvm_v2, name=name)
                if signed
                else self.urem(llvm_v1, llvm_v2, name=name)
            )
        if llvm_is_number(ty):
            return self.frem(llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def divmod(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        ty = llvm_v1.type
        if llvm_is_int(ty) and not signed:
            q = self.udiv(llvm_v1, llvm_v2, name=f"{name}.quot")
            r = self.urem(llvm_v1, llvm_v2, name=f"{name}.rem")
            struct_ty = LLVMType.struct([ty, ty])
            agg_u: ir.Value = ir.Constant(struct_ty, ir.Undefined)
            agg_u = self.insert_value(agg_u, q, 0)
            return self.insert_value(agg_u, r, 1, name=name)
        if llvm_is_number(ty):
            q = self.floordiv(llvm_v1, llvm_v2, f"{name}.quot", signed=signed)
            r = self.sub(llvm_v1, self.mul(q, llvm_v2), f"{name}.rem")
            struct_ty = LLVMType.struct([ty, ty])
            agg: ir.Value = ir.Constant(struct_ty, ir.Undefined)
            agg = self.insert_value(agg, q, 0)
            return self.insert_value(agg, r, 1, name=name)
        raise NotImplementedError()

    def cmp(
        self, op: str, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        cmpop = {
            "eq": "==",
            "ge": ">=",
            "gt": ">",
            "le": "<=",
            "lt": "<",
            "ne": "!=",
        }[op]
        if llvm_is_int(llvm_v1.type):
            return (
                self.icmp_signed(cmpop, llvm_v1, llvm_v2, name=name)
                if signed
                else self.icmp_unsigned(cmpop, llvm_v1, llvm_v2, name=name)
            )
        if llvm_is_number(llvm_v1.type):
            return self.fcmp_ordered(cmpop, llvm_v1, llvm_v2, name=name)
        raise NotImplementedError()

    def pow(
        self, llvm_v1: ir.Value, llvm_v2: ir.Value, name: str = "", signed: bool = True
    ) -> ir.Value:
        pow_intr = self._unit.intrinsic("llvm.pow", llvm_v1.type)
        return self.call(pow_intr, (llvm_v1, llvm_v2), name=name)


class CompiledFunction:
    """JIT-compiled callable invoked with keyword arguments matching ``var_types``."""

    def __init__(
        self,
        fn: Callable[..., Any],
        llvm_fun: ir.Function,
        arg_types: Iterable[tuple[ir.Type, str]],
        return_type: ir.Type,
        arg_ast_types: Sequence[ASTType] = (),
        return_ast_type: ASTType = void_t,
    ) -> None:
        self._fn = fn
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_types)
        self.return_t = return_type
        self.arg_ast_types = tuple(arg_ast_types)
        self.return_ast_type = return_ast_type

    def __call__(self, **args: Any) -> Any:
        ordered_args = [args[name] for (_, name) in self.arg_t]
        return self._fn(*ordered_args)


class CompiledOrderedFunction:
    """JIT-compiled callable invoked with positional arguments matching ``var_types`` order."""

    def __init__(
        self,
        fn: Callable[..., Any],
        llvm_fun: ir.Function,
        arg_types: Iterable[ir.Type],
        return_type: ir.Type,
        arg_ast_types: Sequence[ASTType] = (),
        return_ast_type: ASTType = void_t,
    ) -> None:
        self._fn = fn
        self.llvm_fun = llvm_fun
        self.arg_t = list(arg_types)
        self.return_t = return_type
        self.arg_ast_types = tuple(arg_ast_types)
        self.return_ast_type = return_ast_type

    def __call__(self, *args: Any) -> Any:
        return self._fn(*args)
