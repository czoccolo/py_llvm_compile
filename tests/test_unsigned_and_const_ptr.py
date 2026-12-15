import ctypes

import pytest

from py_llvm_compile import (
    Compiler,
    condition,
    const_pointer,
    cstring,
    do,
    double_t,
    evaluate,
    int8_t,
    int16_t,
    int32_t,
    lamb,
    let,
    pointer,
    store,
    uint8_t,
    uint16_t,
    uint32_t,
    uint64_t,
    variable,
)


def test_unsigned_integer_arithmetic_and_comparisons():
    compiler = Compiler()
    a, b = variable("a"), variable("b")
    q, r = variable("q"), variable("r")

    # uint8_t arithmetic & logical right shift vs signed int8_t
    u8_ops = compiler.compile_ordered(
        let((q, r), divmod(a, b), (q * 1000) + (r * 10) + (a >> uint8_t(1))),
        [("a", uint8_t), ("b", uint8_t)],
    )
    # 250 // 100 = 2, 250 % 100 = 50, 250 >> 1 = 125 -> 2000 + 500 + 125 = 2625 -> wraps in uint8?
    # Note: 1000 and 10 are int32_t constants, so uint8_t promotes to int32_t!
    assert u8_ops(250, 100) == 2625
    assert (
        evaluate(
            let((q, r), divmod(a, b), (q * 1000) + (r * 10) + (a >> 1)),
            {"a": uint8_t(250), "b": uint8_t(100)},
        )
        == 2625
    )

    # Pure uint8_t shift without int32 widening
    u8_shr = compiler.compile_ordered(a >> b, [("a", uint8_t), ("b", uint8_t)])
    i8_shr = compiler.compile_ordered(a >> b, [("a", int8_t), ("b", int8_t)])
    assert u8_shr(250, 1) == 125
    assert i8_shr(-6, 1) == -3  # 250 in int8 is -6

    # Unsigned comparisons above signed max (3_000_000_000 > 2^31 - 1)
    u32_cmp = compiler.compile_ordered(
        condition(a > b, a // b, 0), [("a", uint32_t), ("b", uint32_t)]
    )
    assert u32_cmp(3_000_000_000, 1_000_000_000) == 3
    assert u32_cmp(5, 3_000_000_000) == 0

    # abs() on unsigned is identity even when MSB is 1
    u32_abs = compiler.compile_ordered(abs(a), [("a", uint32_t)])
    assert u32_abs(3_000_000_000) == 3_000_000_000

    # uint16_t & int16_t
    u16_add = compiler.compile_ordered(a + b, [("a", uint16_t), ("b", uint16_t)])
    i16_add = compiler.compile_ordered(a + b, [("a", int16_t), ("b", int16_t)])
    assert u16_add(40_000, 20_000) == 60_000
    assert i16_add(-10_000, -5_000) == -15_000

    # uint64_t beyond 2^63 - 1 (including float conversion uitofp / fptoui)
    big_u64 = (1 << 63) + 123_456_789
    u64_div = compiler.compile_ordered(a // b, [("a", uint64_t), ("b", uint64_t)])
    assert u64_div(big_u64, 10) == big_u64 // 10

    u64_to_dbl = compiler.compile_ordered(a * 1.0, [("a", uint64_t)])
    assert u64_to_dbl(1 << 63) == pytest.approx(float(1 << 63))


def test_const_pointer_mutability_and_coercion_rules():
    compiler = Compiler()
    p_mut = variable("p_mut")
    p_ro = variable("p_ro")
    s = variable("s")
    c = variable("c")

    # Reading from const_pointer works
    read_ro = compiler.compile_ordered(p_ro[0] + p_ro[1], [("p_ro", const_pointer(double_t))])
    arr = (ctypes.c_double * 2)(2.5, 4.5)
    assert read_ro(arr) == pytest.approx(7.0)

    # Mutable pointer coerces covariantly to const_pointer (in call and condition)
    sum2 = lamb([p_ro], [const_pointer(double_t)], p_ro[0] + p_ro[1])
    call_with_mut = compiler.compile_ordered(sum2(p_mut), [("p_mut", pointer(double_t))])
    assert call_with_mut(arr) == pytest.approx(7.0)

    pick_ptr = compiler.compile_ordered(
        condition(c > 0, p_mut, p_ro)[0],
        [("c", int32_t), ("p_mut", pointer(double_t)), ("p_ro", const_pointer(double_t))],
    )
    arr2 = (ctypes.c_double * 2)(9.0, 1.0)
    assert pick_ptr(1, arr, arr2) == pytest.approx(2.5)
    assert pick_ptr(-1, arr, arr2) == pytest.approx(9.0)

    # store() into const_pointer or cstring is rejected at compile time
    with pytest.raises(TypeError, match="read-only"):
        compiler.compile_ordered(
            do(store(p_ro, 0, 1.0), 0),
            [("p_ro", const_pointer(double_t))],
        )

    with pytest.raises(TypeError, match="read-only"):
        compiler.compile_ordered(do(store(s, 0, 65), 0), [("s", cstring)])

    # Passing const_pointer to a function expecting mutable pointer is rejected
    write_first = lamb([p_mut], [pointer(double_t)], do(store(p_mut, 0, 99.0), 0))
    with pytest.raises(TypeError, match="Cannot pass argument"):
        compiler.compile_ordered(write_first(p_ro), [("p_ro", const_pointer(double_t))])


def test_cstring_vs_int8_pointer_separation():
    compiler = Compiler()
    p = variable("p")
    i = variable("i")
    s = variable("s")

    # pointer(int8_t) accepts (c_int8 * N) and returns typed POINTER(c_int8), not str!
    read_i8 = compiler.compile_ordered(p[i], [("p", pointer(int8_t)), ("i", int32_t)])
    shift_i8 = compiler.compile_ordered(p.displ(1), [("p", pointer(int8_t))])

    raw_i8 = (ctypes.c_int8 * 3)(-5, -128, 42)
    assert read_i8(raw_i8, 0) == -5
    assert read_i8(raw_i8, 1) == -128

    shifted = shift_i8(raw_i8)
    assert isinstance(shifted, ctypes.POINTER(ctypes.c_int8))
    assert shifted[0] == -128
    assert shifted[1] == 42

    # cstring still marshals Python str <-> UTF-8 char*
    shift_str = compiler.compile_ordered(s.displ(6), [("s", cstring)])
    assert shift_str("hello world") == "world"
