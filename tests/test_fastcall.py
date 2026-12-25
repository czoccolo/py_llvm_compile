import ctypes
import gc
import sys
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import pytest

from py_llvm_compile import (
    CompiledOrderedFunction,
    Compiler,
    bool_t,
    condition,
    const_pointer,
    do,
    double_t,
    extern,
    fix,
    float_t,
    function,
    int8_t,
    int16_t,
    int32_t,
    int64_t,
    intrinsics,
    lamb,
    pointer,
    store,
    uint8_t,
    uint16_t,
    uint32_t,
    uint64_t,
    variable,
)


def test_fastcall_active_for_scalar_and_buffer_kernels():
    compiler = Compiler()
    p = variable("p")
    out = variable("out")
    n = variable("n")

    fn = compiler.compile_ordered(
        condition(n > 0, do(store(out, 0, p[0] * 2.0), out[0]), 0.0),
        [("p", const_pointer(double_t)), ("out", pointer(double_t)), ("n", int32_t)],
    )
    assert isinstance(fn, CompiledOrderedFunction)
    # Fastcall wrapper is a CPython PyCFunction (builtin_function_or_method) whose
    # __self__ is the _wrap_ast_callable fallback closure.
    assert type(fn._fn).__name__ == "builtin_function_or_method"
    assert callable(fn._fn.__self__)
    assert "__py_fastcall" in (compiler.last_ir or "")

    src = np.array([3.25], dtype=np.float64)
    dst = np.zeros(1, dtype=np.float64)
    assert fn(src, dst, 1) == pytest.approx(6.5)
    assert dst[0] == pytest.approx(6.5)

    # NULL pointer (None) transparently falls back to ctypes slow path
    assert fn(None, None, 0) == pytest.approx(0.0)


def test_fastcall_all_scalar_types_and_sentinel_minus_one_values():
    compiler = Compiler()
    x = variable("x")

    # Void return (store) checks Py_None refcount stability
    p = variable("p")
    write_void = compiler.compile_ordered(
        store(p, 0, x),
        [("p", pointer(int32_t)), ("x", int32_t)],
    )
    arr_i32 = np.zeros(1, dtype=np.int32)
    for _ in range(200):
        res = write_void(arr_i32, -1)
        assert res is None
    assert arr_i32[0] == -1

    # Bool parameter and bool return (returns exact Python bool)
    b_id = compiler.compile_ordered(condition(x, True, False), [("x", bool_t)])
    assert b_id.return_ast_type == bool_t
    assert b_id(True) is True
    assert b_id(False) is False
    assert b_id(1) is True
    assert b_id(0) is False

    # Sentinel -1 / all-ones values across all integer widths (exercises PyErr_Occurred branch)
    for ast_t, val, expected in [
        (int8_t, -1, -1),
        (int8_t, -128, -128),
        (uint8_t, 255, 255),
        (uint8_t, -1, 255),
        (int16_t, -1, -1),
        (uint16_t, 65535, 65535),
        (int32_t, -1, -1),
        (uint32_t, 0xFFFFFFFF, 0xFFFFFFFF),
        (uint32_t, -1, 0xFFFFFFFF),
        (int64_t, -1, -1),
        (int64_t, -(1 << 63), -(1 << 63)),
        (uint64_t, (1 << 64) - 1, (1 << 64) - 1),
        (uint64_t, (1 << 63) + 42, (1 << 63) + 42),
        (uint64_t, -1, (1 << 64) - 1),  # falls back cleanly to ctypes c_uint64(-1)
    ]:
        ident = compiler.compile_ordered(x, [("x", ast_t)])
        assert ident(val) == expected

    # Sentinel -1.0 for float_t and double_t, plus ctypes scalar fallback
    f32_id = compiler.compile_ordered(x, [("x", float_t)])
    f64_id = compiler.compile_ordered(x, [("x", double_t)])
    assert f32_id(-1.0) == pytest.approx(-1.0)
    assert f64_id(-1.0) == pytest.approx(-1.0)
    assert f64_id(ctypes.c_double(-1.0)) == pytest.approx(-1.0)

    i32_id = compiler.compile_ordered(x, [("x", int32_t)])
    assert i32_id(ctypes.c_int32(-1)) == -1
    assert i32_id(np.int32(-1)) == -1


def test_fastcall_buffer_release_no_refleak_on_success_and_fallback_errors():
    compiler = Compiler()
    a, b, out, scale, n = (
        variable("a"),
        variable("b"),
        variable("out"),
        variable("scale"),
        variable("n"),
    )
    fn = compiler.compile_ordered(
        do(store(out, 0, (a[0] + b[0]) * scale), n),
        [
            ("a", const_pointer(double_t)),
            ("b", const_pointer(double_t)),
            ("out", pointer(double_t)),
            ("scale", double_t),
            ("n", int32_t),
        ],
    )

    arr_a = np.array([2.0, 3.0], dtype=np.float64)
    arr_b = np.array([4.0, 5.0], dtype=np.float64)
    arr_out = np.zeros(2, dtype=np.float64)
    arr_ro = np.zeros(2, dtype=np.float64)
    arr_ro.flags.writeable = False
    arr_f32 = np.ones(2, dtype=np.float32)

    # Warm up once before measuring reference counts
    assert fn(arr_a, arr_b, arr_out, -1.0, -1) == -1
    assert arr_out[0] == pytest.approx(-6.0)

    rc_a = sys.getrefcount(arr_a)
    rc_b = sys.getrefcount(arr_b)
    rc_out = sys.getrefcount(arr_out)

    for _ in range(200):
        assert fn(arr_a, arr_b, arr_out, 2.5, 2) == 2

        # Fail on 2nd buffer (dtype mismatch after 1st buffer acquired)
        with pytest.raises(TypeError, match="Buffer format"):
            fn(arr_a, arr_f32, arr_out, 1.0, 2)

        # Fail on 3rd buffer (read-only buffer after 1st & 2nd buffers acquired)
        with pytest.raises((BufferError, ValueError)):
            fn(arr_a, arr_b, arr_ro, 1.0, 2)

        # Fail on scalar 4th/5th args after all 3 buffers acquired
        with pytest.raises((ctypes.ArgumentError, TypeError)):
            fn(arr_a, arr_b, arr_out, "not_a_float", 2)
        with pytest.raises((ctypes.ArgumentError, TypeError)):
            fn(arr_a, arr_b, arr_out, 1.0, 3.5)

        # Wrong arity
        with pytest.raises(ValueError):
            fn(arr_a, arr_b)

    assert sys.getrefcount(arr_a) == rc_a
    assert sys.getrefcount(arr_b) == rc_b
    assert sys.getrefcount(arr_out) == rc_out


def test_fastcall_ctypes_pointer_and_const_int8_cdata_compatibility():
    compiler = Compiler()
    p_ro = variable("p_ro")
    p_mut = variable("p_mut")

    read_i8 = compiler.compile_ordered(p_ro[0] + p_ro[1], [("p_ro", const_pointer(int8_t))])
    # Non-ctypes 'B' buffers (bytes, bytearray, uint8 ndarray) accepted on fast path
    assert read_i8(b"\x05\x07") == 12
    assert read_i8(bytearray([5, 7])) == 12
    assert read_i8(np.array([5, 7], dtype=np.uint8)) == 12
    # Typed ctypes (c_int8 * 2) accepted, but mismatched (c_uint8 * 2) still rejected!
    assert read_i8((ctypes.c_int8 * 2)(-5, 12)) == 7
    with pytest.raises(ctypes.ArgumentError):
        read_i8((ctypes.c_uint8 * 2)(5, 7))

    # ctypes.pointer(scalar) and ctypes.pointer(array) work seamlessly via fallback
    add_i64 = compiler.compile_ordered(
        do(store(p_mut, 0, p_mut[0] + 10), p_mut[0]),
        [("p_mut", pointer(int64_t))],
    )
    box64 = ctypes.c_int64(32)
    assert add_i64(ctypes.pointer(box64)) == 42
    assert box64.value == 42

    arr64 = (ctypes.c_int64 * 2)(100, 200)
    assert add_i64(ctypes.pointer(arr64)) == 110
    assert arr64[0] == 110


def test_transitive_registered_callback_disables_fastcall_for_exception_safety():
    compiler = Compiler()
    x = variable("x")

    def boom_if_neg(v: int) -> int:
        if v < 0:
            raise RuntimeError("transitive callback failure")
        return v * 2

    cb = compiler.register_callback("cb_boom", boom_if_neg, int32_t, [int32_t])

    # Unit 1 defines an exported function calling the registered callback
    helper = function("helper_with_cb", [x], [int32_t], cb(x) + 1)
    direct = compiler.compile_ordered(helper(x), [("x", int32_t)])
    assert direct(4) == 9
    with pytest.raises(RuntimeError, match="transitive callback failure"):
        direct(-1)

    # Unit 2 calls Unit 1 via extern without directly referencing cb_boom
    ext_helper = extern("helper_with_cb", int32_t, [int32_t])
    indirect = compiler.compile_ordered(ext_helper(x) * 10, [("x", int32_t)])
    assert indirect(4) == 90
    with pytest.raises(RuntimeError, match="transitive callback failure"):
        indirect(-1)

    # An unrelated pure function in the same Compiler still gets METH_FASTCALL
    pure = compiler.compile_ordered(x + 1, [("x", int32_t)])
    assert type(pure._fn).__name__ == "builtin_function_or_method"
    assert pure(41) == 42


def test_fastcall_multithreaded_and_gc_keepalive():
    compiler = Compiler(opt_level=3)
    arr, out, n, i, loop = (
        variable("arr"),
        variable("out"),
        variable("n"),
        variable("i"),
        variable("loop"),
    )
    kernel_body = fix(
        loop,
        lamb(
            [arr, out, n, i],
            [const_pointer(double_t), pointer(double_t), int32_t, int32_t],
            condition(
                i < n,
                do(
                    store(
                        out,
                        i,
                        condition(intrinsics.isnan(arr[i]), 0.0, arr[i] * 2.0),
                    ),
                    loop(arr, out, n, i + 1),
                ),
                0,
            ),
        ),
    )
    fn = compiler.compile_ordered(
        kernel_body(arr, out, n, 0),
        [
            ("arr", const_pointer(double_t)),
            ("out", pointer(double_t)),
            ("n", int32_t),
        ],
    )

    # Delete Compiler and force GC to verify PyCFunction keepalive chain
    del compiler
    gc.collect()

    def worker(seed: int) -> float:
        src = np.arange(64, dtype=np.float64) + float(seed)
        src[seed % 64] = np.nan
        dst = np.empty_like(src)
        fn(src, dst, len(src))
        expected = np.where(np.isnan(src), 0.0, src * 2.0)
        np.testing.assert_allclose(dst, expected)
        return float(dst.sum())

    with ThreadPoolExecutor(max_workers=4) as pool:
        totals = list(pool.map(worker, range(32)))
    assert len(totals) == 32
