import ctypes
import gc
import math

import pytest

from py_llvm_compile import (
    Compiler,
    bool_t,
    box,
    condition,
    cstring,
    double_t,
    evaluate,
    extern,
    fix,
    float_t,
    function,
    int8_t,
    int32_t,
    int64_t,
    lamb,
    llvm_compile,
    llvm_compile_closed,
    llvm_compile_ordered,
    pointer,
    variable,
)


def test_condition_keyword_and_ordered():
    x = variable("x")
    e = condition(x, 1 + x, x**2)

    compiled_kw = llvm_compile(e, {"x": int32_t})
    assert compiled_kw(x=2) == pytest.approx(3.0)
    assert compiled_kw(x=0) == pytest.approx(0.0)

    compiled_ord = llvm_compile_ordered(e, [("x", int32_t)])
    assert compiled_ord(2) == pytest.approx(3.0)
    assert compiled_ord(0) == pytest.approx(0.0)


def test_recursive_function_factorial():
    x = variable("x")
    fact_ext = extern("fact", int32_t, [int32_t])
    fact = function("fact", [x], [int32_t], condition(x > 0, x * fact_ext(x - 1), 1))

    assert llvm_compile(fact(10), {})() == math.factorial(10)
    assert llvm_compile_closed(fact(10), "z10")() == math.factorial(10)
    assert llvm_compile_ordered(fact(x), [("x", int32_t)])(6) == math.factorial(6)


def test_fix_lambda_factorial():
    x = variable("x")
    f = variable("f")
    fact = fix(f, lamb([x], [int32_t], condition(x > 0, x * f(x - 1), 1)))

    assert llvm_compile(fact(10), {})() == math.factorial(10)
    compiled = llvm_compile_ordered(fact(x), [("x", int32_t)])
    assert compiled(0) == 1
    assert compiled(1) == 1
    assert compiled(10) == math.factorial(10)


def test_extern_libm_trig():
    x = variable("x")
    cos = extern("cos", double_t, [double_t])
    sin = extern("sin", double_t, [double_t])
    expr = cos(x) ** 2 + sin(x) ** 2

    compiled_kw = llvm_compile(expr, {"x": double_t})
    compiled_ord = llvm_compile_ordered(expr, [("x", double_t)])
    for val in (0.0, 0.5, 1.234, -2.5):
        assert compiled_kw(x=val) == pytest.approx(1.0)
        assert compiled_ord(val) == pytest.approx(1.0)


def test_extern_strchr_and_string_constants():
    strchr = extern("strchr", cstring, [cstring, int32_t])
    x = variable("x")
    y = variable("y")

    # Constant string literal
    call_const = llvm_compile(strchr("hello world", y), {"y": int32_t})
    assert call_const(y=ord("w")) == "world"
    assert call_const(y=ord("z")) is None

    # Runtime string argument (keyword & ordered)
    call_kw = llvm_compile(strchr(x, y), {"x": cstring, "y": int32_t})
    assert call_kw(x="echo 1", y=ord("1")) == "1"
    assert call_kw(x="echo 1", y=ord("9")) is None

    call_ord = llvm_compile_ordered(strchr(x, y), [("x", cstring), ("y", int32_t)])
    assert call_ord("echo 1", ord("1")) == "1"


def test_returning_function_pointers():
    # Returning extern function pointer
    strchr = extern("strchr", cstring, [cstring, int32_t])
    fn = llvm_compile(strchr, {})()
    assert fn("abcde", ord("c")) == "cde"

    # Returning JIT-defined function pointer
    one = function("one", [], [], box(1))
    assert llvm_compile(one(), {})() == 1
    one_ptr = llvm_compile(one, {})()
    assert one_ptr() == 1


def test_sparse_scalar_product():
    ssp_ext = extern(
        "sparse_scal_prod",
        double_t,
        [
            double_t,
            int32_t,
            pointer(int32_t),
            pointer(double_t),
            int32_t,
            pointer(int32_t),
            pointer(double_t),
        ],
    )
    acc = variable("acc")
    n0, idx0, val0 = variable("n0"), variable("idx0"), variable("val0")
    n1, idx1, val1 = variable("n1"), variable("idx1"), variable("val1")

    ssp = function(
        "sparse_scal_prod",
        [acc, n0, idx0, val0, n1, idx1, val1],
        [
            double_t,
            int32_t,
            pointer(int32_t),
            pointer(double_t),
            int32_t,
            pointer(int32_t),
            pointer(double_t),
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

    z = llvm_compile_closed(ssp, "test_ssp")()

    # Single overlapping index: idx 1 -> 0.5 * 0.1 = 0.05
    v0 = (ctypes.ARRAY(ctypes.c_int32, 2)(0, 1), ctypes.ARRAY(ctypes.c_double, 2)(0.5, 0.5))
    v1 = (ctypes.ARRAY(ctypes.c_int32, 2)(1, 2), ctypes.ARRAY(ctypes.c_double, 2)(0.1, 1.0))
    assert z(0.0, 2, v0[0], v0[1], 2, v1[0], v1[1]) == pytest.approx(0.05)

    # Multiple overlapping indices: idx 1 (2.0*3.0=6.0) + idx 3 (4.0*5.0=20.0) = 26.0
    a_idx = ctypes.ARRAY(ctypes.c_int32, 3)(0, 1, 3)
    a_val = ctypes.ARRAY(ctypes.c_double, 3)(10.0, 2.0, 4.0)
    b_idx = ctypes.ARRAY(ctypes.c_int32, 3)(1, 2, 3)
    b_val = ctypes.ARRAY(ctypes.c_double, 3)(3.0, 99.0, 5.0)
    assert z(
        0.0,
        3,
        ctypes.pointer(a_idx),
        ctypes.pointer(a_val),
        3,
        ctypes.pointer(b_idx),
        ctypes.pointer(b_val),
    ) == pytest.approx(26.0)


def test_unary_ops():
    x = variable("x")
    d = variable("d")

    assert llvm_compile_ordered(abs(x), [("x", int32_t)])(-7) == 7
    assert llvm_compile_ordered(abs(x), [("x", int32_t)])(7) == 7
    assert llvm_compile_ordered(abs(d), [("d", double_t)])(-3.5) == pytest.approx(3.5)
    assert llvm_compile_ordered(abs(d), [("d", double_t)])(3.5) == pytest.approx(3.5)

    assert llvm_compile_ordered(-x, [("x", int32_t)])(5) == -5
    assert llvm_compile_ordered(-d, [("d", double_t)])(2.5) == pytest.approx(-2.5)
    assert llvm_compile_ordered(+x, [("x", int32_t)])(5) == 5
    assert llvm_compile_ordered(~x, [("x", int32_t)])(0) == -1
    assert llvm_compile_ordered(~x, [("x", int32_t)])(5) == ~5


def test_reverse_binary_ops():
    x = variable("x")

    assert llvm_compile_ordered(10 - x, [("x", int32_t)])(3) == 7
    assert llvm_compile_ordered(10 / x, [("x", int32_t)])(4) == pytest.approx(2.5)
    assert llvm_compile_ordered(10 // x, [("x", int32_t)])(3) == 3
    assert llvm_compile_ordered(2**x, [("x", int32_t)])(5) == pytest.approx(32.0)
    assert llvm_compile_ordered(10 % x, [("x", int32_t)])(3) == 1
    assert llvm_compile_ordered(1 << x, [("x", int32_t)])(4) == 16
    assert llvm_compile_ordered(32 >> x, [("x", int32_t)])(2) == 8


@pytest.mark.parametrize("a,b", [(7, 3), (-7, 3), (7, -3), (-7, -3), (-6, 3), (0, 5)])
def test_floordiv_and_divmod_int(a, b):
    x = variable("x")
    y = variable("y")
    fdiv = llvm_compile_ordered(x // y, [("x", int32_t), ("y", int32_t)])
    dmod = llvm_compile_ordered(divmod(x, y), [("x", int32_t), ("y", int32_t)])

    assert fdiv(a, b) == a // b
    assert dmod(a, b) == divmod(a, b)


@pytest.mark.parametrize("a,b", [(7.5, 2.0), (-7.5, 2.0), (7.5, -2.0), (-7.5, -2.0)])
def test_floordiv_and_divmod_double(a, b):
    x = variable("x")
    y = variable("y")
    fdiv = llvm_compile_ordered(x // y, [("x", double_t), ("y", double_t)])
    dmod = llvm_compile_ordered(divmod(x, y), [("x", double_t), ("y", double_t)])

    assert fdiv(a, b) == pytest.approx(a // b)
    q, r = dmod(a, b)
    eq, er = divmod(a, b)
    assert q == pytest.approx(eq)
    assert r == pytest.approx(er)


def test_integer_and_float_widths():
    a = variable("a")
    b = variable("b")

    # 64-bit integer arithmetic beyond 32-bit range
    add64 = llvm_compile_ordered(a + b, [("a", int64_t), ("b", int64_t)])
    assert add64(10**12, 2 * 10**12) == 3 * 10**12

    # 32-bit float
    addf = llvm_compile_ordered(a + b, [("a", float_t), ("b", float_t)])
    assert addf(1.5, 2.25) == pytest.approx(3.75)

    # 8-bit int and bool
    add8 = llvm_compile_ordered(a + b, [("a", int8_t), ("b", int8_t)])
    assert add8(10, 20) == 30

    sel_bool = llvm_compile_ordered(condition(a, 100, 200), [("a", bool_t)])
    assert sel_bool(True) == 100
    assert sel_bool(False) == 200


def test_eval_vs_jit_equivalence():
    x = variable("x")
    y = variable("y")
    expr = condition(x > y, (x - y) * 2 + (x // (y + 1)), abs(y - x) + 1)

    compiled = llvm_compile_ordered(expr, [("x", int32_t), ("y", int32_t)])
    for xv, yv in [(10, 3), (3, 10), (5, 5), (-4, 2), (2, -4)]:
        assert compiled(xv, yv) == evaluate(expr, {"x": xv, "y": yv})


def test_typed_pointer_safety_and_return():
    p = variable("p")
    i = variable("i")

    read_at = llvm_compile_ordered(p[i], [("p", pointer(int32_t)), ("i", int32_t)])
    advance = llvm_compile_ordered(p.displ(i), [("p", pointer(int32_t)), ("i", int32_t)])

    int_arr = ctypes.ARRAY(ctypes.c_int32, 3)(10, 20, 30)
    dbl_arr = ctypes.ARRAY(ctypes.c_double, 3)(1.0, 2.0, 3.0)

    # Valid typed arguments: array, pointer-to-scalar, pointer-to-array
    assert read_at(int_arr, 1) == 20
    assert read_at(ctypes.pointer(ctypes.c_int32(99)), 0) == 99
    assert read_at(ctypes.pointer(int_arr), 2) == 30

    # Returned pointer is typed ctypes.POINTER(c_int32) and directly indexable
    shifted = advance(int_arr, 1)
    assert isinstance(shifted, ctypes.POINTER(ctypes.c_int32))
    assert shifted[0] == 20
    assert shifted[1] == 30

    # Mismatched pointer types are rejected at the Python call boundary
    with pytest.raises(ctypes.ArgumentError):
        read_at(dbl_arr, 0)
    with pytest.raises(ctypes.ArgumentError):
        read_at(ctypes.pointer(dbl_arr), 0)
    with pytest.raises(ctypes.ArgumentError):
        read_at(ctypes.pointer(ctypes.c_double(1.5)), 0)
    with pytest.raises(ctypes.ArgumentError):
        read_at(12345, 0)


def test_compiler_isolation_and_incremental_linking():
    x = variable("x")

    # Two independent Compiler instances can define the same function name with different signatures
    c1 = Compiler()
    c2 = Compiler()

    f_int = function("shared_name", [x], [int32_t], x + 10)
    f_dbl = function("shared_name", [x], [double_t], x * 2.5)

    assert c1.compile_ordered(f_int(x), [("x", int32_t)])(5) == 15
    assert c2.compile_ordered(f_dbl(x), [("x", double_t)])(4.0) == pytest.approx(10.0)

    # Incremental cross-library call within c1: call previously defined shared_name via extern
    ext_int = extern("shared_name", int32_t, [int32_t])
    caller = c1.compile_ordered(ext_int(x) * 3, [("x", int32_t)])
    assert caller(5) == 45

    # Signature mismatch against previously exported function in same Compiler raises TypeError
    bad_ext = extern("shared_name", double_t, [double_t])
    with pytest.raises(TypeError, match="Wrong signature"):
        c1.compile_ordered(bad_ext(x), [("x", double_t)])

    # Compiled callable keeps its LLJIT / ResourceTracker alive even after Compiler is deleted
    del c1
    gc.collect()
    assert caller(7) == 51
