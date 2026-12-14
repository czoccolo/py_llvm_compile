import ctypes

import pytest

from py_llvm_compile import (
    Compiler,
    LLVMStatusError,
    condition,
    do,
    double_t,
    err,
    evaluate,
    fix,
    int32_t,
    just,
    lamb,
    let,
    nothing,
    ok,
    pointer,
    store,
    struct_val,
    variable,
)


def test_let_plain_and_struct_destructuring():
    compiler = Compiler()
    a, b = variable("a"), variable("b")
    q, r = variable("q"), variable("r")

    # Destructure divmod struct return
    expr = let((q, r), divmod(a, b), q * 100 + r)
    fn = compiler.compile_ordered(expr, [("a", int32_t), ("b", int32_t)])
    assert fn(17, 5) == 302
    assert evaluate(expr, {"a": 17, "b": 5}) == 302

    # Construct and return a custom struct_val (unmapped struct returns raw tuple)
    x = variable("x")
    make_pair = compiler.compile_ordered(struct_val(x + 1, x * 2.5), [("x", int32_t)])
    i_val, d_val = make_pair(4)
    assert i_val == 5
    assert d_val == pytest.approx(10.0)

    # Destructure custom struct_val inside let
    u, v = variable("u"), variable("v")
    destr = let((u, v), struct_val(x + 1, x * 2.5), u + v)
    fn_destr = compiler.compile_ordered(destr, [("x", int32_t)])
    assert fn_destr(4) == pytest.approx(15.0)
    assert evaluate(destr, {"x": 4}) == pytest.approx(15.0)


def test_struct_and_monad_rejected_in_scalar_expressions():
    compiler = Compiler()
    x = variable("x")

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(struct_val(x, x) + 1, [("x", int32_t)])

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(ok(x) + 1, [("x", int32_t)])

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(-just(x), [("x", int32_t)])

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(condition(ok(x), 1, 2), [("x", int32_t)])


def test_status_or_monadic_propagation():
    compiler = Compiler()
    a, b, c = variable("a"), variable("b"), variable("c")
    x, y = variable("x"), variable("y")

    safe_div = lamb([a, b], [int32_t, int32_t], condition(b == 0, err(42), ok(a // b)))

    expr = do(
        (x, safe_div(a, b)),
        (y, safe_div(x, c)),
        ok(y + 1),
    )
    fn = compiler.compile_ordered(expr, [("a", int32_t), ("b", int32_t), ("c", int32_t)])

    assert fn(100, 5, 4) == 6
    with pytest.raises(LLVMStatusError) as exc_info:
        fn(100, 0, 4)
    assert exc_info.value.code == 42

    with pytest.raises(LLVMStatusError) as exc_info2:
        fn(100, 5, 0)
    assert exc_info2.value.code == 42

    # Reference evaluator matches
    assert evaluate(expr, {"a": 100, "b": 5, "c": 4}).value == 6
    assert not evaluate(expr, {"a": 100, "b": 0, "c": 4}).is_ok


def test_status_or_void():
    compiler = Compiler()
    x = variable("x")
    check = compiler.compile_ordered(condition(x >= 0, ok(), err(7)), [("x", int32_t)])
    assert check(5) is None
    with pytest.raises(LLVMStatusError) as exc_info:
        check(-1)
    assert exc_info.value.code == 7


def test_maybe_monadic_propagation():
    compiler = Compiler()
    a, b, c = variable("a"), variable("b"), variable("c")
    x, y = variable("x"), variable("y")

    safe_div = lamb([a, b], [int32_t, int32_t], condition(b == 0, nothing(), just(a // b)))
    expr = do(
        (x, safe_div(a, b)),
        (y, safe_div(x, c)),
        just(x + y),
    )
    fn = compiler.compile_ordered(expr, [("a", int32_t), ("b", int32_t), ("c", int32_t)])

    assert fn(100, 5, 4) == 25  # x=20, y=5
    assert fn(100, 0, 4) is None
    assert fn(100, 5, 0) is None

    # Reference evaluator matches
    assert evaluate(expr, {"a": 100, "b": 5, "c": 4}).value == 25
    assert not evaluate(expr, {"a": 100, "b": 5, "c": 0}).is_ok


def test_monadic_type_checking_errors():
    compiler = Compiler()
    x, y = variable("x"), variable("y")

    # Monadic let on StatusOr inside a plain int32_t function -> TypeError
    with pytest.raises(TypeError, match="StatusOr"):
        compiler.compile_ordered(let(y, ok(x), y + 1), [("x", int32_t)])

    # Monadic let on Maybe inside a plain int32_t function -> TypeError
    with pytest.raises(TypeError, match="Maybe"):
        compiler.compile_ordered(let(y, just(x), y + 1), [("x", int32_t)])

    # Cross-monad mismatch: Maybe inside StatusOr function -> TypeError
    with pytest.raises(TypeError, match="Maybe"):
        compiler.compile_ordered(let(y, just(x), ok(y + 1)), [("x", int32_t)])

    # Cross-monad mismatch: StatusOr inside Maybe function -> TypeError
    with pytest.raises(TypeError, match="StatusOr"):
        compiler.compile_ordered(let(y, ok(x), just(y + 1)), [("x", int32_t)])

    # Unifying StatusOr and Maybe in condition -> TypeError
    with pytest.raises(TypeError, match="Cannot unify"):
        compiler.compile_ordered(condition(x > 0, ok(x), nothing()), [("x", int32_t)])


def test_local_error_handling_via_destructuring():
    compiler = Compiler()
    a, b = variable("a"), variable("b")
    code, val, present = variable("code"), variable("val"), variable("present")

    # Handle StatusOr locally in a plain int32_t function
    safe_div = lamb([a, b], [int32_t, int32_t], condition(b == 0, err(9), ok(a // b)))
    expr_s = let((code, val), safe_div(a, b), condition(code == 0, val, -code))
    fn_s = compiler.compile_ordered(expr_s, [("a", int32_t), ("b", int32_t)])
    assert fn_s(20, 4) == 5
    assert fn_s(20, 0) == -9
    assert evaluate(expr_s, {"a": 20, "b": 4}) == 5
    assert evaluate(expr_s, {"a": 20, "b": 0}) == -9

    # Handle Maybe locally in a plain int32_t function
    safe_div_m = lamb([a, b], [int32_t, int32_t], condition(b == 0, nothing(), just(a // b)))
    expr_m = let((present, val), safe_div_m(a, b), condition(present, val, -1))
    fn_m = compiler.compile_ordered(expr_m, [("a", int32_t), ("b", int32_t)])
    assert fn_m(20, 4) == 5
    assert fn_m(20, 0) == -1
    assert evaluate(expr_m, {"a": 20, "b": 4}) == 5
    assert evaluate(expr_m, {"a": 20, "b": 0}) == -1


def test_custom_type_handler():
    compiler = Compiler()
    # Override StatusOr handler to return raw (code, val) tuple instead of raising
    compiler.register_type_handler("StatusOr", lambda fields: fields)

    x = variable("x")
    fn = compiler.compile_ordered(condition(x > 0, ok(x * 2), err(5)), [("x", int32_t)])
    assert fn(3) == (0, 6)
    code, _val = fn(0)
    assert code == 5


def test_store_and_tail_recursive_monadic_loop():
    compiler = Compiler()
    n = variable("n")
    inp = variable("inp")
    out = variable("out")
    loop = variable("loop")
    i = variable("i")
    v = variable("v")

    # Copy and double elements from inp -> out; fail with err(3) if any element is negative
    check_nonneg = lamb([v], [double_t], condition(v < 0.0, err(3), ok(v * 2.0)))

    fill = fix(
        loop,
        lamb(
            [i, n, inp, out],
            [int32_t, int32_t, pointer(double_t), pointer(double_t)],
            condition(
                i < n,
                do(
                    (v, check_nonneg(inp[i])),
                    store(out, i, v),
                    loop(i + 1, n, inp, out),
                ),
                ok(n),
            ),
        ),
    )

    fn = compiler.compile_ordered(
        fill(0, n, inp, out),
        [("n", int32_t), ("inp", pointer(double_t)), ("out", pointer(double_t))],
    )

    src = ctypes.ARRAY(ctypes.c_double, 4)(1.0, 2.5, 3.0, 4.5)
    dst = ctypes.ARRAY(ctypes.c_double, 4)()
    assert fn(4, src, dst) == 4
    assert list(dst) == pytest.approx([2.0, 5.0, 6.0, 9.0])

    # Negative element at index 2 aborts early with status code 3
    bad_src = ctypes.ARRAY(ctypes.c_double, 4)(1.0, 2.0, -5.0, 4.0)
    bad_dst = ctypes.ARRAY(ctypes.c_double, 4)()
    with pytest.raises(LLVMStatusError) as exc_info:
        fn(4, bad_src, bad_dst)
    assert exc_info.value.code == 3
    assert list(bad_dst)[:2] == pytest.approx([2.0, 4.0])
    assert bad_dst[2] == pytest.approx(0.0)
