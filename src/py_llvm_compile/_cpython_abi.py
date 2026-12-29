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

"""CPython C-API integration: Buffer Protocol marshaling and JITted METH_FASTCALL trampolines."""

from __future__ import annotations

import ctypes
import sys
from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING, Any

import llvmlite.binding as llvm
import llvmlite.ir as ir

from .ast import ASTType, _VoidType, integer, pointer, real

if TYPE_CHECKING:
    from .llvm_w import CompilationUnit

_CDATA_BASE: type[Any] = ctypes.c_int.__mro__[-2]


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


class _PyMethodDef(ctypes.Structure):
    _fields_ = [
        ("ml_name", ctypes.c_char_p),
        ("ml_meth", ctypes.c_void_p),
        ("ml_flags", ctypes.c_int),
        ("ml_doc", ctypes.c_char_p),
    ]


_PyBUF_WRITABLE = 0x0001
_PyBUF_FORMAT = 0x0004
_PyBUF_ND = 0x0008
_PyBUF_STRIDES = 0x0010 | _PyBUF_ND
_PyBUF_C_CONTIGUOUS = 0x0020 | _PyBUF_STRIDES

_METH_FASTCALL = 0x0080

_PTR_BITS = ctypes.sizeof(ctypes.c_void_p) * 8
_C_INT_BITS = ctypes.sizeof(ctypes.c_int) * 8
_C_LONG_BITS = ctypes.sizeof(ctypes.c_long) * 8
_C_LL_BITS = ctypes.sizeof(ctypes.c_longlong) * 8
_PY_SSIZE_BITS = ctypes.sizeof(ctypes.c_ssize_t) * 8

_PYBUF_SIZE = ctypes.sizeof(Py_buffer)
_PYBUF_ALIGN = ctypes.alignment(Py_buffer)
_PYBUF_BUF_OFFSET: int = Py_buffer.buf.offset
_PYBUF_ITEMSIZE_OFFSET: int = Py_buffer.itemsize.offset
_PYBUF_FORMAT_OFFSET: int = Py_buffer.format.offset

_NATIVE_ENDIAN_PREFIX = "<" if sys.byteorder == "little" else ">"
_OPPOSITE_ENDIAN_PREFIXES = (">", "!") if sys.byteorder == "little" else ("<",)
_VALID_FMT_PREFIX_BYTES: tuple[int, ...] = (
    (ord("@"), ord("="), ord("|"), ord("<"))
    if sys.byteorder == "little"
    else (ord("@"), ord("="), ord("|"), ord(">"), ord("!"))
)
_FASTCALL_INT_WIDTHS = frozenset({1, 8, 16, 32, 64})
_FASTCALL_REAL_WIDTHS = frozenset({32, 64})

_PyObject_CheckBuffer = ctypes.pythonapi.PyObject_CheckBuffer
_PyObject_CheckBuffer.argtypes = [ctypes.py_object]
_PyObject_CheckBuffer.restype = ctypes.c_int

_PyObject_GetBuffer = ctypes.pythonapi.PyObject_GetBuffer
_PyObject_GetBuffer.argtypes = [ctypes.py_object, ctypes.POINTER(Py_buffer), ctypes.c_int]
_PyObject_GetBuffer.restype = ctypes.c_int

_PyBuffer_Release = ctypes.pythonapi.PyBuffer_Release
_PyBuffer_Release.argtypes = [ctypes.POINTER(Py_buffer)]
_PyBuffer_Release.restype = None


def _resolve_fastcall_capi() -> tuple[dict[str, int], Any] | tuple[None, None]:
    names = (
        "PyObject_GetBuffer",
        "PyBuffer_Release",
        "PyObject_IsTrue",
        "PyLong_AsLongLong",
        "PyLong_AsUnsignedLongLong",
        "PyFloat_AsDouble",
        "PyBool_FromLong",
        "PyLong_FromLongLong",
        "PyLong_FromUnsignedLongLong",
        "PyFloat_FromDouble",
        "Py_IncRef",
        "PyErr_Occurred",
        "PyErr_Clear",
        "PyObject_IsInstance",
        "PyObject_Vectorcall",
    )
    addrs: dict[str, int] = {}
    try:
        for name in names:
            addr = ctypes.cast(getattr(ctypes.pythonapi, name), ctypes.c_void_p).value
            if not addr:
                return None, None
            addrs[name] = int(addr)
        new_ex = ctypes.pythonapi.PyCFunction_NewEx
        new_ex.argtypes = [ctypes.POINTER(_PyMethodDef), ctypes.py_object, ctypes.py_object]
        new_ex.restype = ctypes.py_object
    except (AttributeError, OSError, TypeError):
        return None, None
    return addrs, new_ex


_FASTCALL_CAPI_ADDRS, _PyCFunction_NewEx = _resolve_fastcall_capi()


def scalar_ctypes_type(ast_t: integer | real) -> Any:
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
    return ctypes.c_float if ast_t.bits == 32 else ctypes.c_double


def expected_buffer_formats(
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
    expected_codes, expected_size = expected_buffer_formats(elem_t, readonly=readonly)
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


def check_py_buffer(py_v: Any) -> bool:
    return bool(_PyObject_CheckBuffer(py_v) == 1)


def release_py_buffer(view: Py_buffer) -> None:
    _PyBuffer_Release(ctypes.byref(view))


def acquire_buffer_ptr(py_v: Any, ptr_t: pointer, buffers_out: list[Py_buffer]) -> Any:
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
        assert isinstance(ptr_t.element, (integer, real))
        elem_ctype = scalar_ctypes_type(ptr_t.element)
        alignment = ctypes.alignment(elem_ctype)
        if view.buf and alignment > 1 and (view.buf % alignment) != 0:
            raise ValueError(
                f"Buffer address {view.buf:#x} is not aligned to {alignment} bytes "
                f"for element type {ptr_t.element}"
            )
    except BaseException:
        _PyBuffer_Release(ctypes.byref(view))
        raise
    buffers_out.append(view)
    return ctypes.cast(view.buf, ctypes.POINTER(elem_ctype))


def _is_fastcall_scalar_type(ast_t: ASTType) -> bool:
    if isinstance(ast_t, integer):
        return ast_t.bits in _FASTCALL_INT_WIDTHS
    if isinstance(ast_t, real):
        return ast_t.bits in _FASTCALL_REAL_WIDTHS
    return False


def _is_fastcall_arg_type(ast_t: ASTType) -> bool:
    if _is_fastcall_scalar_type(ast_t):
        return True
    if isinstance(ast_t, pointer):
        return _is_fastcall_scalar_type(ast_t.element)
    return False


def can_emit_fastcall(arg_ast_types: Sequence[ASTType], ret_ast_type: ASTType) -> bool:
    if _FASTCALL_CAPI_ADDRS is None or _PyCFunction_NewEx is None:
        return False
    ret_ok = isinstance(ret_ast_type, _VoidType) or _is_fastcall_scalar_type(ret_ast_type)
    return ret_ok and all(_is_fastcall_arg_type(t) for t in arg_ast_types)


def _import_capi_function(
    unit: CompilationUnit, capi_name: str, sig: ir.FunctionType
) -> ir.Function:
    assert _FASTCALL_CAPI_ADDRS is not None
    sym_name = f"__py_capi_{capi_name}"
    fun = unit.get_function(sig, sym_name)
    if fun is not None:
        return fun
    unit.imported_symbols[sym_name] = _FASTCALL_CAPI_ADDRS[capi_name]
    return unit.add_function(sig, sym_name)


def _emit_byte_in(b: ir.IRBuilder, ch: ir.Value, allowed: Sequence[int]) -> ir.Value:
    i8 = ir.IntType(8)
    acc: ir.Value = b.icmp_unsigned("==", ch, ir.Constant(i8, allowed[0]))
    for byte_val in allowed[1:]:
        acc = b.or_(acc, b.icmp_unsigned("==", ch, ir.Constant(i8, byte_val)))
    return acc


def _fastcall_trampoline_type() -> ir.FunctionType:
    i8p = ir.PointerType(ir.IntType(8))
    i8pp = ir.PointerType(i8p)
    ssize_ir = ir.IntType(_PY_SSIZE_BITS)
    return ir.FunctionType(i8p, [i8p, i8pp, ssize_ir])


def _emit_fastcall_trampoline_body(
    unit: CompilationUnit,
    tramp: ir.Function,
    fn_ty: ir.FunctionType,
    arg_ast_types: Sequence[ASTType],
    ret_ast_type: ASTType,
    make_callee: Callable[[ir.IRBuilder], ir.Value],
) -> None:
    i8 = ir.IntType(8)
    i8p = ir.PointerType(i8)
    i8pp = ir.PointerType(i8p)
    c_int_ir = ir.IntType(_C_INT_BITS)
    c_long_ir = ir.IntType(_C_LONG_BITS)
    c_ll_ir = ir.IntType(_C_LL_BITS)
    ssize_ir = ir.IntType(_PY_SSIZE_BITS)
    uptr_ir = ir.IntType(_PTR_BITS)
    f64_ir = ir.DoubleType()
    void_ir = ir.VoidType()
    pybuf_ir = ir.ArrayType(i8, _PYBUF_SIZE)
    pybuf_ptr_ir = ir.PointerType(pybuf_ir)

    fn_errclr = _import_capi_function(unit, "PyErr_Clear", ir.FunctionType(void_ir, []))
    fn_vcall = _import_capi_function(
        unit, "PyObject_Vectorcall", ir.FunctionType(i8p, [i8p, i8pp, ssize_ir, i8p])
    )

    ptr_params: list[tuple[int, pointer]] = [
        (idx, t) for idx, t in enumerate(arg_ast_types) if isinstance(t, pointer)
    ]
    scalar_params: list[tuple[int, ASTType]] = [
        (idx, t) for idx, t in enumerate(arg_ast_types) if not isinstance(t, pointer)
    ]
    num_buffers = len(ptr_params)

    bb_entry = tramp.append_basic_block("entry")
    b = ir.IRBuilder(bb_entry)
    self_obj, args_ptr, nargs = tramp.args

    views: list[ir.AllocaInstr] = []
    for buf_idx in range(num_buffers):
        slot = b.alloca(pybuf_ir, name=f"$pybuf{buf_idx}")
        slot.align = _PYBUF_ALIGN
        views.append(slot)

    fallbacks = [tramp.append_basic_block(f"fb_{k}") for k in range(num_buffers + 1)]
    bb_arity_ok = tramp.append_basic_block("arity_ok")
    b.cbranch(
        b.icmp_signed("==", nargs, ir.Constant(ssize_ir, len(arg_ast_types))),
        bb_arity_ok,
        fallbacks[0],
    )
    b.position_at_end(bb_arity_ok)

    arg_vals: list[ir.Value | None] = [None] * len(arg_ast_types)

    if num_buffers > 0:
        fn_getbuf = _import_capi_function(
            unit,
            "PyObject_GetBuffer",
            ir.FunctionType(c_int_ir, [i8p, pybuf_ptr_ir, c_int_ir]),
        )
        fn_relbuf = _import_capi_function(
            unit,
            "PyBuffer_Release",
            ir.FunctionType(void_ir, [pybuf_ptr_ir]),
        )

        for m, (param_idx, ptr_t) in enumerate(ptr_params):
            arg_obj = b.load(b.gep(args_ptr, [ir.Constant(ssize_ir, param_idx)]))
            flags = _PyBUF_C_CONTIGUOUS | _PyBUF_FORMAT
            if not ptr_t.readonly:
                flags |= _PyBUF_WRITABLE
            rc = b.call(fn_getbuf, [arg_obj, views[m], ir.Constant(c_int_ir, flags)])
            bb_got = tramp.append_basic_block(f"buf{m}_got")
            b.cbranch(b.icmp_signed("==", rc, ir.Constant(c_int_ir, 0)), bb_got, fallbacks[m])

            b.position_at_end(bb_got)
            raw_view = b.bitcast(views[m], i8p)
            buf_ptr_gep = (
                b.gep(raw_view, [ir.Constant(ssize_ir, _PYBUF_BUF_OFFSET)])
                if _PYBUF_BUF_OFFSET
                else raw_view
            )
            buf_i8p = b.load(b.bitcast(buf_ptr_gep, i8pp), name=f"$buf{m}")

            assert isinstance(ptr_t.element, (integer, real))
            elem_ctype = scalar_ctypes_type(ptr_t.element)
            alignment = ctypes.alignment(elem_ctype)
            expected_codes, expected_size = expected_buffer_formats(
                ptr_t.element, readonly=ptr_t.readonly
            )

            itemsize_gep = b.gep(raw_view, [ir.Constant(ssize_ir, _PYBUF_ITEMSIZE_OFFSET)])
            itemsize = b.load(
                b.bitcast(itemsize_gep, ir.PointerType(ssize_ir)), name=f"$itemsize{m}"
            )
            size_ok: ir.Value = b.icmp_signed("==", itemsize, ir.Constant(ssize_ir, expected_size))
            if alignment > 1:
                buf_int = b.ptrtoint(buf_i8p, uptr_ir)
                aligned = b.icmp_unsigned(
                    "==",
                    b.and_(buf_int, ir.Constant(uptr_ir, alignment - 1)),
                    ir.Constant(uptr_ir, 0),
                )
                size_and_align_ok: ir.Value = b.and_(aligned, size_ok)
            else:
                size_and_align_ok = size_ok

            bb_chk_fmt = tramp.append_basic_block(f"buf{m}_fmt")
            b.cbranch(size_and_align_ok, bb_chk_fmt, fallbacks[m + 1])

            b.position_at_end(bb_chk_fmt)
            fmt_gep = b.gep(raw_view, [ir.Constant(ssize_ir, _PYBUF_FORMAT_OFFSET)])
            fmt_ptr = b.load(b.bitcast(fmt_gep, i8pp), name=f"$fmt{m}")
            bb_fmt_nn = tramp.append_basic_block(f"buf{m}_fmt_nn")
            b.cbranch(
                b.icmp_unsigned("!=", fmt_ptr, ir.Constant(i8p, None)),
                bb_fmt_nn,
                fallbacks[m + 1],
            )

            b.position_at_end(bb_fmt_nn)
            c0 = b.load(fmt_ptr)
            has_prefix = _emit_byte_in(b, c0, _VALID_FMT_PREFIX_BYTES)
            code_idx = b.zext(has_prefix, ssize_ir)
            code_char = b.load(b.gep(fmt_ptr, [code_idx]))
            code_ok = _emit_byte_in(b, code_char, [ord(ec) for ec in expected_codes])
            bb_fmt_nul = tramp.append_basic_block(f"buf{m}_fmt_nul")
            b.cbranch(code_ok, bb_fmt_nul, fallbacks[m + 1])

            b.position_at_end(bb_fmt_nul)
            nul_idx = b.add(code_idx, ir.Constant(ssize_ir, 1))
            nul_char = b.load(b.gep(fmt_ptr, [nul_idx]))
            nul_ok = b.icmp_unsigned("==", nul_char, ir.Constant(i8, 0))
            bb_buf_ok = tramp.append_basic_block(f"buf{m}_ok")

            canonical_code: str = elem_ctype._type_
            if len(expected_codes) > 1:
                bb_chk_canon = tramp.append_basic_block(f"buf{m}_canon")
                bb_chk_cdata = tramp.append_basic_block(f"buf{m}_cdata")
                b.cbranch(nul_ok, bb_chk_canon, fallbacks[m + 1])

                b.position_at_end(bb_chk_canon)
                is_canon = b.icmp_unsigned("==", code_char, ir.Constant(i8, ord(canonical_code)))
                b.cbranch(is_canon, bb_buf_ok, bb_chk_cdata)

                b.position_at_end(bb_chk_cdata)
                fn_isinstance = _import_capi_function(
                    unit, "PyObject_IsInstance", ir.FunctionType(c_int_ir, [i8p, i8p])
                )
                cdata_cls_ptr = b.inttoptr(ir.Constant(uptr_ir, id(_CDATA_BASE)), i8p)
                is_cdata = b.call(fn_isinstance, [arg_obj, cdata_cls_ptr])
                b.cbranch(
                    b.icmp_signed("==", is_cdata, ir.Constant(c_int_ir, 0)),
                    bb_buf_ok,
                    fallbacks[m + 1],
                )
            else:
                b.cbranch(nul_ok, bb_buf_ok, fallbacks[m + 1])

            b.position_at_end(bb_buf_ok)
            arg_vals[param_idx] = b.bitcast(buf_i8p, fn_ty.args[param_idx])

    for param_idx, ast_t in scalar_params:
        arg_obj = b.load(b.gep(args_ptr, [ir.Constant(ssize_ir, param_idx)]))
        target_ir = fn_ty.args[param_idx]
        if isinstance(ast_t, integer) and ast_t.bits == 1:
            fn_istrue = _import_capi_function(
                unit, "PyObject_IsTrue", ir.FunctionType(c_int_ir, [i8p])
            )
            rc_bool = b.call(fn_istrue, [arg_obj])
            bb_ok = tramp.append_basic_block(f"arg{param_idx}_ok")
            b.cbranch(
                b.icmp_signed(">=", rc_bool, ir.Constant(c_int_ir, 0)),
                bb_ok,
                fallbacks[num_buffers],
            )
            b.position_at_end(bb_ok)
            arg_vals[param_idx] = b.icmp_signed("!=", rc_bool, ir.Constant(c_int_ir, 0))
        elif isinstance(ast_t, integer):
            fn_errocc = _import_capi_function(unit, "PyErr_Occurred", ir.FunctionType(i8p, []))
            if ast_t.bits == 64 and not ast_t.signed:
                fn_conv_int = _import_capi_function(
                    unit, "PyLong_AsUnsignedLongLong", ir.FunctionType(c_ll_ir, [i8p])
                )
            else:
                fn_conv_int = _import_capi_function(
                    unit, "PyLong_AsLongLong", ir.FunctionType(c_ll_ir, [i8p])
                )
            val_ll = b.call(fn_conv_int, [arg_obj])
            maybe_err = b.icmp_signed("==", val_ll, ir.Constant(c_ll_ir, -1))
            bb_chk = tramp.append_basic_block(f"arg{param_idx}_chk")
            bb_ok = tramp.append_basic_block(f"arg{param_idx}_ok")
            b.cbranch(maybe_err, bb_chk, bb_ok)

            b.position_at_end(bb_chk)
            err_obj = b.call(fn_errocc, [])
            b.cbranch(
                b.icmp_unsigned("==", err_obj, ir.Constant(i8p, None)),
                bb_ok,
                fallbacks[num_buffers],
            )

            b.position_at_end(bb_ok)
            arg_vals[param_idx] = val_ll if target_ir == c_ll_ir else b.trunc(val_ll, target_ir)
        else:
            assert isinstance(ast_t, real)
            fn_errocc = _import_capi_function(unit, "PyErr_Occurred", ir.FunctionType(i8p, []))
            fn_asdbl = _import_capi_function(
                unit, "PyFloat_AsDouble", ir.FunctionType(f64_ir, [i8p])
            )
            val_f64 = b.call(fn_asdbl, [arg_obj])
            maybe_ferr = b.fcmp_ordered("==", val_f64, ir.Constant(f64_ir, -1.0))
            bb_chk = tramp.append_basic_block(f"arg{param_idx}_chk")
            bb_ok = tramp.append_basic_block(f"arg{param_idx}_ok")
            b.cbranch(maybe_ferr, bb_chk, bb_ok)

            b.position_at_end(bb_chk)
            err_obj = b.call(fn_errocc, [])
            b.cbranch(
                b.icmp_unsigned("==", err_obj, ir.Constant(i8p, None)),
                bb_ok,
                fallbacks[num_buffers],
            )

            b.position_at_end(bb_ok)
            arg_vals[param_idx] = (
                val_f64 if isinstance(target_ir, ir.DoubleType) else b.fptrunc(val_f64, target_ir)
            )

    coerced_args: list[ir.Value] = []
    for v in arg_vals:
        assert v is not None
        coerced_args.append(v)

    callee = make_callee(b)
    raw_res = b.call(callee, coerced_args)

    if num_buffers > 0:
        for slot in reversed(views):
            b.call(fn_relbuf, [slot])

    if isinstance(ret_ast_type, _VoidType):
        fn_incref = _import_capi_function(unit, "Py_IncRef", ir.FunctionType(void_ir, [i8p]))
        none_ptr = b.inttoptr(ir.Constant(uptr_ir, id(None)), i8p)
        b.call(fn_incref, [none_ptr])
        b.ret(none_ptr)
    elif isinstance(ret_ast_type, integer) and ret_ast_type.bits == 1:
        fn_frombool = _import_capi_function(
            unit, "PyBool_FromLong", ir.FunctionType(i8p, [c_long_ir])
        )
        b.ret(b.call(fn_frombool, [b.zext(raw_res, c_long_ir)]))
    elif isinstance(ret_ast_type, integer) and ret_ast_type.bits == 64 and not ret_ast_type.signed:
        fn_fromull = _import_capi_function(
            unit, "PyLong_FromUnsignedLongLong", ir.FunctionType(i8p, [c_ll_ir])
        )
        ext_u = raw_res if raw_res.type == c_ll_ir else b.zext(raw_res, c_ll_ir)
        b.ret(b.call(fn_fromull, [ext_u]))
    elif isinstance(ret_ast_type, integer):
        fn_fromll = _import_capi_function(
            unit, "PyLong_FromLongLong", ir.FunctionType(i8p, [c_ll_ir])
        )
        if raw_res.type == c_ll_ir:
            ext_i: ir.Value = raw_res
        elif ret_ast_type.signed:
            ext_i = b.sext(raw_res, c_ll_ir)
        else:
            ext_i = b.zext(raw_res, c_ll_ir)
        b.ret(b.call(fn_fromll, [ext_i]))
    else:
        assert isinstance(ret_ast_type, real)
        fn_fromdbl = _import_capi_function(
            unit, "PyFloat_FromDouble", ir.FunctionType(i8p, [f64_ir])
        )
        ext_f = raw_res if isinstance(raw_res.type, ir.DoubleType) else b.fpext(raw_res, f64_ir)
        b.ret(b.call(fn_fromdbl, [ext_f]))

    for idx in range(num_buffers, -1, -1):
        b.position_at_end(fallbacks[idx])
        if idx > 0:
            b.call(fn_relbuf, [views[idx - 1]])
            b.branch(fallbacks[idx - 1])
        else:
            b.call(fn_errclr, [])
            fb_res = b.call(fn_vcall, [self_obj, args_ptr, nargs, ir.Constant(i8p, None)])
            b.ret(fb_res)


def maybe_emit_fastcall_trampoline(
    unit: CompilationUnit,
    llvm_fun: ir.Function,
    arg_ast_types: Sequence[ASTType],
    ret_ast_type: ASTType,
) -> ir.Function | None:
    if not can_emit_fastcall(arg_ast_types, ret_ast_type):
        return None
    fn_ty = llvm_fun.function_type
    tramp_name = unit.module.get_unique_name(f"{llvm_fun.name}__py_fastcall")
    tramp = unit.add_function(_fastcall_trampoline_type(), tramp_name)
    _emit_fastcall_trampoline_body(
        unit, tramp, fn_ty, arg_ast_types, ret_ast_type, lambda _b: llvm_fun
    )
    return tramp


def emit_indirect_fastcall_trampoline(
    unit: CompilationUnit,
    addr: int,
    fn_ty: ir.FunctionType,
    arg_ast_types: Sequence[ASTType],
    ret_ast_type: ASTType,
) -> ir.Function:
    tramp_name = unit.module.get_unique_name("fnptr__py_fastcall")
    tramp = unit.add_function(_fastcall_trampoline_type(), tramp_name)
    ptr_ty = ir.PointerType(fn_ty)
    addr_const = ir.Constant(ir.IntType(_PTR_BITS), addr)
    _emit_fastcall_trampoline_body(
        unit,
        tramp,
        fn_ty,
        arg_ast_types,
        ret_ast_type,
        lambda b: b.inttoptr(addr_const, ptr_ty),
    )
    return tramp


def bind_fastcall_trampoline(
    name: str,
    tracker: llvm.ResourceTracker,
    tramp_fun: ir.Function,
    slow_fallback: Callable[..., Any],
) -> Callable[..., Any]:
    assert _PyCFunction_NewEx is not None
    fastcall_addr = tracker[tramp_fun.name]
    if fastcall_addr == 0:
        raise RuntimeError(f"Failed to resolve JIT address for function {tramp_fun.name!r}")
    name_bytes = name.encode("utf-8")
    mdef = _PyMethodDef(name_bytes, fastcall_addr, _METH_FASTCALL, None)
    # PyCFunctionObject holds a strong reference to m_self (slow_fallback), which in turn
    # keeps mdef, name_bytes, and _jit_keepalive (LLVMContext + ResourceTracker) alive
    # without forming any reference cycle.
    slow_fallback._fastcall_keepalive = (mdef, name_bytes)  # type: ignore[attr-defined]
    cfunc_py: Callable[..., Any] = _PyCFunction_NewEx(ctypes.byref(mdef), slow_fallback, None)
    return cfunc_py
