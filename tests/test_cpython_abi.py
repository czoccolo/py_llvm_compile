import array
import ctypes
import sys
from typing import Any

import llvmlite.ir as ir
import numpy as np
import pytest

import py_llvm_compile._cpython_abi as cpython_abi
from py_llvm_compile import (
    Compiler,
    LLVMContext,
    bool_t,
    const_pointer,
    cstring,
    double_t,
    float_t,
    func_type,
    int8_t,
    int16_t,
    int32_t,
    int64_t,
    integer,
    maybe,
    pointer,
    real,
    status_or,
    struct,
    uint8_t,
    uint16_t,
    uint32_t,
    uint64_t,
    variable,
    void_t,
)
from py_llvm_compile import (
    array as ast_array,
)
from py_llvm_compile._cpython_abi import (
    Py_buffer,
    _resolve_fastcall_capi,
    _validate_buffer_dtype,
    acquire_buffer_ptr,
    bind_fastcall_trampoline,
    can_emit_fastcall,
    check_py_buffer,
    emit_indirect_fastcall_trampoline,
    expected_buffer_formats,
    maybe_emit_fastcall_trampoline,
    release_py_buffer,
    scalar_ctypes_type,
)


def test_resolve_fastcall_capi_and_graceful_fallback(monkeypatch: pytest.MonkeyPatch):
    addrs, new_ex = _resolve_fastcall_capi()
    assert addrs is not None and new_ex is not None
    assert len(addrs) == 15
    assert all(isinstance(v, int) and v > 0 for v in addrs.values())

    # Simulate missing C-API attribute on non-CPython runtime
    class FakePythonAPI:
        pass

    monkeypatch.setattr(ctypes, "pythonapi", FakePythonAPI())
    assert _resolve_fastcall_capi() == (None, None)

    # Simulate symbol resolving to NULL (0)
    class NullSymbolAPI:
        def __getattr__(self, _name: str) -> Any:
            return ctypes.c_void_p(0)

    monkeypatch.setattr(ctypes, "pythonapi", NullSymbolAPI())
    assert _resolve_fastcall_capi() == (None, None)


def test_disabled_fastcall_capi_falls_back_to_ctypes_wrapper(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.setattr(cpython_abi, "_FASTCALL_CAPI_ADDRS", None)
    assert not can_emit_fastcall([int32_t], int32_t)

    ctx = LLVMContext()
    unit = ctx.new_unit()
    fn_ir = unit.add_function(ir.FunctionType(ir.IntType(32), [ir.IntType(32)]), "noop_i32")
    bb = fn_ir.append_basic_block("entry")
    ir.IRBuilder(bb).ret(fn_ir.args[0])
    assert maybe_emit_fastcall_trampoline(unit, fn_ir, [int32_t], int32_t) is None

    # End-to-end Compiler still works via _wrap_ast_callable
    compiler = Compiler(context=ctx)
    x, p = variable("x"), variable("p")
    fn = compiler.compile_ordered(p[0] + x, [("p", const_pointer(int32_t)), ("x", int32_t)])
    assert type(fn._fn).__name__ == "function"
    assert fn(np.array([40], dtype=np.int32), 2) == 42


def test_scalar_ctypes_type_exact_and_intermediate_widths():
    assert scalar_ctypes_type(bool_t) is ctypes.c_bool
    assert scalar_ctypes_type(int8_t) is ctypes.c_int8
    assert scalar_ctypes_type(int16_t) is ctypes.c_int16
    assert scalar_ctypes_type(int32_t) is ctypes.c_int32
    assert scalar_ctypes_type(int64_t) is ctypes.c_int64
    assert scalar_ctypes_type(uint8_t) is ctypes.c_uint8
    assert scalar_ctypes_type(uint16_t) is ctypes.c_uint16
    assert scalar_ctypes_type(uint32_t) is ctypes.c_uint32
    assert scalar_ctypes_type(uint64_t) is ctypes.c_uint64
    assert scalar_ctypes_type(float_t) is ctypes.c_float
    assert scalar_ctypes_type(double_t) is ctypes.c_double

    # Intermediate non-standard bitwidths bucket to the enclosing C integer width
    assert scalar_ctypes_type(integer(4, signed=True)) is ctypes.c_int8
    assert scalar_ctypes_type(integer(12, signed=True)) is ctypes.c_int16
    assert scalar_ctypes_type(integer(24, signed=True)) is ctypes.c_int32
    assert scalar_ctypes_type(integer(48, signed=True)) is ctypes.c_int64
    assert scalar_ctypes_type(integer(4, signed=False)) is ctypes.c_uint8
    assert scalar_ctypes_type(integer(12, signed=False)) is ctypes.c_uint16
    assert scalar_ctypes_type(integer(24, signed=False)) is ctypes.c_uint32
    assert scalar_ctypes_type(integer(48, signed=False)) is ctypes.c_uint64


def test_expected_buffer_formats_all_scalars_and_rejections():
    assert expected_buffer_formats(bool_t) == (("?",), 1)
    assert expected_buffer_formats(int8_t, readonly=False) == (("b",), 1)
    assert expected_buffer_formats(int8_t, readonly=True) == (("b", "B"), 1)
    assert expected_buffer_formats(uint8_t, readonly=False) == (("B",), 1)
    assert expected_buffer_formats(uint8_t, readonly=True) == (("B",), 1)
    assert expected_buffer_formats(int16_t) == (("h",), 2)
    assert expected_buffer_formats(uint16_t) == (("H",), 2)
    assert expected_buffer_formats(int32_t) == (("i", "l"), 4)
    assert expected_buffer_formats(uint32_t) == (("I", "L"), 4)
    assert expected_buffer_formats(int64_t) == (("q", "l", "n"), 8)
    assert expected_buffer_formats(uint64_t) == (("Q", "L", "N"), 8)
    assert expected_buffer_formats(float_t) == (("f",), 4)
    assert expected_buffer_formats(double_t) == (("d",), 8)

    for unsupported in (
        integer(24, signed=True),
        real(128),
        void_t,
        cstring,
        pointer(int32_t),
        ast_array(int32_t, 4),
        struct([int32_t]),
        status_or(int32_t),
    ):
        with pytest.raises(TypeError, match="only supported for scalar pointers"):
            expected_buffer_formats(unsupported)


def test_validate_buffer_dtype_synthetic_views():
    def make_view(fmt: bytes | None, itemsize: int) -> Py_buffer:
        v = Py_buffer()
        v.format = fmt
        v.itemsize = itemsize
        return v

    native_prefix = b"<" if sys.byteorder == "little" else b">"
    opposite_prefixes = (b">", b"!") if sys.byteorder == "little" else (b"<",)

    # PEP 3118: NULL format implies unsigned bytes ("B")
    _validate_buffer_dtype(make_view(None, 1), uint8_t, readonly=False)
    _validate_buffer_dtype(make_view(None, 1), int8_t, readonly=True)
    with pytest.raises(TypeError, match="Buffer format"):
        _validate_buffer_dtype(make_view(None, 1), int8_t, readonly=False)

    # All native/standard size prefixes accepted
    for prefix in (b"", b"@", b"=", b"|", native_prefix):
        _validate_buffer_dtype(make_view(prefix + b"d", 8), double_t)
        _validate_buffer_dtype(make_view(prefix + b"i", 4), int32_t)

    # Opposite endianness prefixes rejected
    for bad_prefix in opposite_prefixes:
        with pytest.raises(TypeError, match="Non-native byte order"):
            _validate_buffer_dtype(make_view(bad_prefix + b"d", 8), double_t)

    # Itemsize mismatch or trailing garbage rejected
    with pytest.raises(TypeError, match="Buffer format"):
        _validate_buffer_dtype(make_view(b"d", 4), double_t)
    with pytest.raises(TypeError, match="Buffer format"):
        _validate_buffer_dtype(make_view(b"dd", 8), double_t)
    with pytest.raises(TypeError, match="Buffer format"):
        _validate_buffer_dtype(make_view(b"", 8), double_t)


def test_check_acquire_and_release_py_buffer_pinning_and_rollback():
    assert check_py_buffer(b"abc") is True
    assert check_py_buffer(bytearray(b"abc")) is True
    assert check_py_buffer(memoryview(b"abc")) is True
    assert check_py_buffer(array.array("i", [1, 2])) is True
    assert check_py_buffer(np.zeros(2, dtype=np.float64)) is True
    assert check_py_buffer(123) is False
    assert check_py_buffer("abc") is False
    assert check_py_buffer([1, 2]) is False
    assert check_py_buffer(None) is False

    # Pinning proof: bytearray cannot be resized while Py_buffer is held, and can after release
    ba = bytearray([10, 20, 30])
    held: list[Py_buffer] = []
    ptr = acquire_buffer_ptr(ba, pointer(uint8_t), held)
    assert len(held) == 1
    assert ptr[0] == 10
    ptr[1] = 99
    assert ba[1] == 99

    with pytest.raises(BufferError):
        ba.append(40)

    release_py_buffer(held.pop())
    ba.append(40)
    assert list(ba) == [10, 99, 30, 40]

    # Rollback proof on dtype failure: buffer must be released immediately if validation fails
    ba_err = bytearray(16)
    with pytest.raises(TypeError, match="Buffer format"):
        acquire_buffer_ptr(ba_err, pointer(int8_t), held)
    assert held == []
    ba_err.append(1)  # would raise BufferError if leaked!

    # Rollback proof on alignment failure: unaligned view over bytearray is released on ValueError
    ba_unaligned = bytearray(20)
    unaligned_np = np.frombuffer(ba_unaligned, dtype=np.int32, count=3, offset=1)
    rc_before = sys.getrefcount(unaligned_np)
    with pytest.raises(ValueError, match="not aligned"):
        acquire_buffer_ptr(unaligned_np, const_pointer(int32_t), held)
    assert held == []
    assert sys.getrefcount(unaligned_np) == rc_before
    del unaligned_np
    ba_unaligned.append(1)  # would raise BufferError if Py_buffer kept unaligned_np alive!


def test_can_emit_fastcall_type_matrix():
    assert can_emit_fastcall([], void_t) is True
    assert (
        can_emit_fastcall(
            [
                bool_t,
                int8_t,
                uint8_t,
                int16_t,
                uint16_t,
                int32_t,
                uint32_t,
                int64_t,
                uint64_t,
                float_t,
                double_t,
                pointer(double_t),
                const_pointer(int8_t),
                const_pointer(bool_t),
            ],
            double_t,
        )
        is True
    )

    for bad_arg in (
        integer(24, signed=True),
        real(128),
        cstring,
        ast_array(int32_t, 2),
        struct([int32_t, double_t]),
        status_or(int32_t),
        maybe(int32_t),
        func_type(int32_t, [int32_t]),
        pointer(void_t),
        pointer(pointer(double_t)),
        pointer(struct([int32_t])),
        pointer(integer(24, signed=True)),
    ):
        assert can_emit_fastcall([bad_arg], int32_t) is False

    for bad_ret in (
        integer(24, signed=True),
        real(128),
        cstring,
        pointer(double_t),
        const_pointer(int32_t),
        ast_array(int32_t, 2),
        struct([int32_t]),
        status_or(int32_t),
        maybe(int32_t),
        func_type(int32_t, [int32_t]),
    ):
        assert can_emit_fastcall([int32_t], bad_ret) is False


def test_direct_trampoline_emission_symbol_dedup_and_spy_fallback():
    ctx = LLVMContext(opt_level=2)

    # 1. Pure scalar unit should not import PyObject_GetBuffer / PyBuffer_Release,
    #    and duplicate scalar types should reuse the same __py_capi_* declaration.
    scalar_unit = ctx.new_unit()
    i32 = ir.IntType(32)
    add_fn = scalar_unit.add_function(ir.FunctionType(i32, [i32, i32]), "add2")
    bb = add_fn.append_basic_block("entry")
    b = ir.IRBuilder(bb)
    b.ret(b.add(add_fn.args[0], add_fn.args[1]))

    tramp = maybe_emit_fastcall_trampoline(scalar_unit, add_fn, [int32_t, int32_t], int32_t)
    assert tramp is not None
    assert "__py_capi_PyObject_GetBuffer" not in scalar_unit.imported_symbols
    assert "__py_capi_PyBuffer_Release" not in scalar_unit.imported_symbols
    assert "__py_capi_PyLong_AsLongLong" in scalar_unit.imported_symbols
    assert "__py_capi_PyLong_FromLongLong" in scalar_unit.imported_symbols

    # 2. bind_fastcall_trampoline raises RuntimeError if symbol resolves to 0
    zero_tracker: Any = {tramp.name: 0}
    with pytest.raises(RuntimeError, match="Failed to resolve JIT address"):
        bind_fastcall_trampoline("bad", zero_tracker, tramp, lambda *a: 0)

    # 3. emit_indirect_fastcall_trampoline + spy slow_fallback proves whether fast path
    #    or fallback actually executed AND verifies buffer release prior to fallback!
    @ctypes.CFUNCTYPE(
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_int8),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_int32,
        ctypes.c_double,
    )
    def raw_c_target(p_i8: Any, p_f64: Any, idx: int, scale: float) -> float:
        p_f64[0] = (float(p_i8[0]) + p_f64[0]) * scale + float(idx)
        return float(p_f64[0])

    raw_addr = ctypes.cast(raw_c_target, ctypes.c_void_p).value
    assert raw_addr is not None

    ind_unit = ctx.new_unit()
    fn_ty = ir.FunctionType(
        ir.DoubleType(),
        [
            ir.PointerType(ir.IntType(8)),
            ir.PointerType(ir.DoubleType()),
            ir.IntType(32),
            ir.DoubleType(),
        ],
    )
    arg_ast = [const_pointer(int8_t), pointer(double_t), int32_t, double_t]
    ind_tramp = emit_indirect_fastcall_trampoline(ind_unit, raw_addr, fn_ty, arg_ast, double_t)
    _, ind_tracker = ctx.link_unit(ind_unit, ind_tramp, record_ir=False)

    fallback_calls: list[tuple[Any, ...]] = []
    ba_pin_check: bytearray | None = None

    def spy_fallback(*args: Any) -> str:
        # Must never enter fallback with a lingering CPython exception!
        # Also verify any bytearray acquired in arg 0 was already released before fallback ran!
        if ba_pin_check is not None:
            ba_pin_check.append(0)
            ba_pin_check.pop()
        fallback_calls.append(args)
        return "FALLBACK_SENTINEL"

    fast_fn = bind_fastcall_trampoline("spy_kernel", ind_tracker, ind_tramp, spy_fallback)
    # Keep raw_c_target and ctx alive for the test duration
    _keepalive = (ctx, ind_tracker, raw_c_target)

    out_buf = np.array([2.5], dtype=np.float64)

    # Fast-path hits (spy_fallback MUST NOT be called):
    # - bytes ('B' format on const_pointer(int8_t)) + sentinel -1 and -1.0 scalars
    res1 = fast_fn(b"\x04", out_buf, -1, -1.0)
    assert res1 == pytest.approx((4.0 + 2.5) * -1.0 + (-1.0))
    assert len(fallback_calls) == 0

    # - typed ctypes array (c_int8 * 1) ('<b' canonical format)
    out_buf[0] = 1.0
    res2 = fast_fn((ctypes.c_int8 * 1)(-3), out_buf, 10, 2.0)
    assert res2 == pytest.approx((-3.0 + 1.0) * 2.0 + 10.0)
    assert len(fallback_calls) == 0

    # - stdlib array.array('d') ('d' single-char format without prefix)
    std_out = array.array("d", [5.0])
    res3 = fast_fn(np.array([2], dtype=np.int8), std_out, 0, 3.0)
    assert res3 == pytest.approx(21.0)
    assert std_out[0] == pytest.approx(21.0)
    assert len(fallback_calls) == 0

    # Fallback hits (spy_fallback MUST be called, with 1st buffer already released!):
    ba_pin_check = bytearray([7])

    # - wrong arity
    assert fast_fn(ba_pin_check) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 1

    # - mismatched ctypes (c_uint8 * 1) on const_pointer(int8_t) (rejected by PyObject_IsInstance)
    assert fast_fn((ctypes.c_uint8 * 1)(7), out_buf, 0, 1.0) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 2

    # - 1st buffer (ba_pin_check) acquired, 2nd buffer fails writable check
    ro_out = np.array([1.0], dtype=np.float64)
    ro_out.flags.writeable = False
    assert fast_fn(ba_pin_check, ro_out, 0, 1.0) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 3

    # - 1st buffer acquired, 2nd buffer fails dtype check (float32 vs double)
    assert fast_fn(ba_pin_check, np.ones(1, dtype=np.float32), 0, 1.0) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 4

    # - 1st buffer acquired, 2nd buffer fails alignment check
    raw_ba = bytearray(24)
    unaligned_f64 = np.frombuffer(raw_ba, dtype=np.float64, count=1, offset=1)
    assert fast_fn(ba_pin_check, unaligned_f64, 0, 1.0) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 5

    # - both buffers acquired, 3rd arg (int32) fails conversion
    assert fast_fn(ba_pin_check, out_buf, "bad_int", 1.0) == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 6

    # - both buffers + 3rd arg succeed, 4th arg (double) fails conversion
    assert fast_fn(ba_pin_check, out_buf, -1, "bad_float") == "FALLBACK_SENTINEL"
    assert len(fallback_calls) == 7
    assert _keepalive is not None
