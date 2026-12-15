import array
import ctypes

import numpy as np
import pytest

from py_llvm_compile import (
    Compiler,
    bool_t,
    condition,
    const_pointer,
    do,
    double_t,
    extern,
    float_t,
    function,
    int8_t,
    int16_t,
    int32_t,
    int64_t,
    let,
    pointer,
    store,
    struct,
    uint8_t,
    uint16_t,
    uint32_t,
    uint64_t,
    variable,
)


@pytest.mark.parametrize(
    "np_dtype,ast_t,values",
    [
        (np.int8, int8_t, [-10, 20, -30, 40]),
        (np.uint8, uint8_t, [10, 200, 30, 15]),
        (np.int16, int16_t, [-1000, 2000, -500, 250]),
        (np.uint16, uint16_t, [1000, 40000, 500, 250]),
        (np.int32, int32_t, [-100_000, 250_000, 50_000, -25_000]),
        (np.uint32, uint32_t, [100_000, 3_000_000_000, 50, 25]),
        (np.int64, int64_t, [-(10**11), 2 * 10**11, 5, -5]),
        (np.uint64, uint64_t, [10**11, (1 << 63) + 99, 1, 2]),
        (np.float32, float_t, [1.5, -2.25, 3.0, 0.75]),
        (np.float64, double_t, [1.5, -2.25, 3.125, 0.75]),
    ],
)
def test_numpy_dtypes_read_and_inplace_write(np_dtype, ast_t, values):
    compiler = Compiler()
    p_ro = variable("p_ro")
    p_mut = variable("p_mut")

    sum4 = compiler.compile_ordered(
        p_ro[0] + p_ro[1] + p_ro[2] + p_ro[3],
        [("p_ro", const_pointer(ast_t))],
    )
    arr = np.array(values, dtype=np_dtype)
    expected = sum(int(x) if np.issubdtype(np_dtype, np.integer) else float(x) for x in arr)
    assert sum4(arr) == pytest.approx(expected)

    # Zero-copy in-place mutation via store()
    swap01 = compiler.compile_ordered(
        do(
            store(p_mut, 0, p_ro[1]),
            store(p_mut, 1, p_ro[0]),
            0,
        ),
        [("p_ro", const_pointer(ast_t)), ("p_mut", pointer(ast_t))],
    )
    out = arr.copy()
    swap01(arr, out)
    assert out[0] == pytest.approx(arr[1])
    assert out[1] == pytest.approx(arr[0])


def test_bool_bytes_bytearray_memoryview_and_stdlib_array():
    compiler = Compiler()
    p_bool = variable("p_bool")
    p_u8_ro = variable("p_u8_ro")
    p_u8_mut = variable("p_u8_mut")
    p_f64 = variable("p_f64")

    # NumPy bool array
    count_true = compiler.compile_ordered(
        condition(p_bool[0], 1, 0) + condition(p_bool[1], 1, 0) + condition(p_bool[2], 1, 0),
        [("p_bool", const_pointer(bool_t))],
    )
    b_arr = np.array([True, False, True], dtype=np.bool_)
    assert count_true(b_arr) == 2

    # bytes (read-only), bytearray (writable), memoryview (0 + ... widens uint8 to int32)
    sum_u8 = compiler.compile_ordered(
        0 + p_u8_ro[0] + p_u8_ro[1] + p_u8_ro[2],
        [("p_u8_ro", const_pointer(uint8_t))],
    )
    assert sum_u8(b"\x0a\x14\xc8") == 10 + 20 + 200
    assert sum_u8(bytearray([10, 20, 200])) == 230
    assert sum_u8(memoryview(b"\x01\x02\xff")) == 258

    inc_u8 = compiler.compile_ordered(
        do(store(p_u8_mut, 0, p_u8_mut[0] + uint8_t(5)), 0),
        [("p_u8_mut", pointer(uint8_t))],
    )
    ba = bytearray([10, 20])
    inc_u8(ba)
    assert list(ba) == [15, 20]
    inc_u8(memoryview(ba))
    assert list(ba) == [20, 20]

    # stdlib array.array ('d')
    scale_f64 = compiler.compile_ordered(
        do(store(p_f64, 1, p_f64[1] * 3.0), p_f64[0] + p_f64[1]),
        [("p_f64", pointer(double_t))],
    )
    py_arr = array.array("d", [2.0, 4.0])
    assert scale_f64(py_arr) == pytest.approx(14.0)
    assert list(py_arr) == pytest.approx([2.0, 12.0])


def test_readonly_contiguity_dtype_and_endianness_validation():
    compiler = Compiler()
    p_ro = variable("p_ro")
    p_mut = variable("p_mut")
    n = variable("n")

    read_f64 = compiler.compile_ordered(
        condition(n > 0, p_ro[0], 0.0),
        [("n", int32_t), ("p_ro", const_pointer(double_t))],
    )
    write_f64 = compiler.compile_ordered(
        condition(n > 0, do(store(p_mut, 0, 1.0), 1), 0),
        [("n", int32_t), ("p_mut", pointer(double_t))],
    )

    # Read-only NumPy array: accepted zero-copy by const_pointer, rejected by mutable pointer
    ro_arr = np.array([3.5, 7.0], dtype=np.float64)
    ro_arr.flags.writeable = False
    assert read_f64(2, ro_arr) == pytest.approx(3.5)
    with pytest.raises((BufferError, ValueError)):
        write_f64(2, ro_arr)

    # Read-only bytes rejected by mutable pointer(uint8_t)
    write_u8 = compiler.compile_ordered(
        do(store(p_mut, 0, uint8_t(1)), 0),
        [("p_mut", pointer(uint8_t))],
    )
    with pytest.raises(BufferError):
        write_u8(b"abc")

    # Empty array accepted cleanly
    empty_arr = np.empty(0, dtype=np.float64)
    assert read_f64(0, empty_arr) == pytest.approx(0.0)
    assert write_f64(0, empty_arr) == 0

    # Non-C-contiguous strided slice and Fortran-order transpose rejected
    base = np.arange(10, dtype=np.float64)
    with pytest.raises((BufferError, ValueError)):
        read_f64(5, base[::2])

    mat_t = np.arange(12, dtype=np.float64).reshape(3, 4).T
    assert not mat_t.flags.c_contiguous
    with pytest.raises((BufferError, ValueError)):
        read_f64(12, mat_t)

    # Dtype mismatch (float32 vs double_t)
    f32_arr = np.array([1.0, 2.0], dtype=np.float32)
    with pytest.raises(TypeError, match="Buffer format"):
        read_f64(2, f32_arr)

    # B3: read-only const_pointer(int8_t) accepts format 'B' (bytes/bytearray/uint8),
    # while mutable pointer(int8_t) rejects format 'B'
    read_i8 = compiler.compile_ordered(p_ro[0], [("p_ro", const_pointer(int8_t))])
    assert read_i8(b"ab") == ord("a")
    assert read_i8(bytearray(b"ab")) == ord("a")
    assert read_i8(np.array([1, 2], dtype=np.uint8)) == 1

    write_i8 = compiler.compile_ordered(
        do(store(p_mut, 0, int8_t(1)), 0),
        [("p_mut", pointer(int8_t))],
    )
    with pytest.raises(TypeError, match="Buffer format"):
        write_i8(bytearray(b"ab"))
    with pytest.raises(TypeError, match="Buffer format"):
        write_i8(np.array([1, 2], dtype=np.uint8))

    # B3: unaligned buffer rejected with ValueError
    read_i32 = compiler.compile_ordered(p_ro[0], [("p_ro", const_pointer(int32_t))])
    raw_bytes = bytearray(20)
    unaligned = np.frombuffer(raw_bytes, dtype=np.int32, count=4, offset=1)
    with pytest.raises(ValueError, match="not aligned"):
        read_i32(unaligned)

    # Non-native endianness rejected
    big_endian = np.array([1.0, 2.0], dtype=">f8")
    with pytest.raises(TypeError, match="byte order"):
        read_f64(2, big_endian)


def test_struct_field_pointer_type_safety():
    compiler = Compiler()
    s = variable("s")
    p, n = variable("p"), variable("n")
    box_t = struct([pointer(int32_t), int32_t])

    read_first = compiler.compile_ordered(
        let((p, n), s, p[0] + n),
        [("s", box_t)],
    )

    # Matching ctypes array safely decays to pointer(int32_t) in struct field
    i32_arr = (ctypes.c_int32 * 2)(40, 2)
    assert read_first((i32_arr, 2)) == 42

    # B1: mismatched POINTER(c_double) or (c_double * 2) must be rejected with TypeError
    d_val = ctypes.c_double(1.0)
    with pytest.raises(TypeError, match="Expected pointer"):
        read_first((ctypes.pointer(d_val), 2))
    d_arr = (ctypes.c_double * 2)(1.0, 2.0)
    with pytest.raises(TypeError, match="Expected pointer"):
        read_first((d_arr, 2))


def test_sparse_scalar_product_with_numpy_arrays():
    compiler = Compiler()
    ssp_ext = extern(
        "sparse_scal_prod_np",
        double_t,
        [
            double_t,
            int32_t,
            const_pointer(int32_t),
            const_pointer(double_t),
            int32_t,
            const_pointer(int32_t),
            const_pointer(double_t),
        ],
    )
    acc = variable("acc")
    n0, idx0, val0 = variable("n0"), variable("idx0"), variable("val0")
    n1, idx1, val1 = variable("n1"), variable("idx1"), variable("val1")

    ssp = function(
        "sparse_scal_prod_np",
        [acc, n0, idx0, val0, n1, idx1, val1],
        [
            double_t,
            int32_t,
            const_pointer(int32_t),
            const_pointer(double_t),
            int32_t,
            const_pointer(int32_t),
            const_pointer(double_t),
        ],
        condition(
            (n0 > 0) & (n1 > 0),
            on_true=condition(
                idx0[0] < idx1[0],
                ssp_ext(acc, n0 - 1, idx0.displ(1), val0.displ(1), n1, idx1, val1),
                condition(
                    idx0[0] > idx1[0],
                    ssp_ext(acc, n0, idx0, val0, n1 - 1, idx1.displ(1), val1.displ(1)),
                    ssp_ext(
                        acc + val0[0] * val1[0],
                        n0 - 1,
                        idx0.displ(1),
                        val0.displ(1),
                        n1 - 1,
                        idx1.displ(1),
                        val1.displ(1),
                    ),
                ),
            ),
            on_false=acc,
        ),
    )

    fn = compiler.compile_closed(ssp, "entry_ssp")()
    a_idx = np.array([0, 2, 5, 9], dtype=np.int32)
    a_val = np.array([1.5, 3.0, 4.0, 2.0], dtype=np.float64)
    b_idx = np.array([1, 2, 4, 9], dtype=np.int32)
    b_val = np.array([7.0, 2.5, 8.0, 10.0], dtype=np.float64)
    a_idx.flags.writeable = False
    a_val.flags.writeable = False

    # Overlapping indices: 2 (3.0 * 2.5 = 7.5) + 9 (2.0 * 10.0 = 20.0) = 27.5
    assert fn(0.0, len(a_idx), a_idx, a_val, len(b_idx), b_idx, b_val) == pytest.approx(27.5)
