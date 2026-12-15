import ctypes

import pytest

from py_llvm_compile import (
    Compiler,
    LLVMStatusError,
    bool_t,
    condition,
    cstring,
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
    status_or,
    store,
    struct,
    struct_val,
    uint8_t,
    uint32_t,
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


def test_recursive_monadic_bind_and_struct_destructuring():
    compiler = Compiler()
    x = variable("x")
    f = variable("f")
    r = variable("r")
    a, b = variable("a"), variable("b")

    # Non-tail recursive monadic factorial with negative input error
    monadic_fact = fix(
        f,
        lamb(
            [x],
            [int32_t],
            condition(
                x < 0,
                err(11),
                condition(x == 0, ok(1), let(r, f(x - 1), ok(r * x))),
            ),
        ),
    )
    fact_fn = compiler.compile_ordered(monadic_fact(x), [("x", int32_t)])
    assert fact_fn(0) == 1
    assert fact_fn(6) == 720
    with pytest.raises(LLVMStatusError) as exc_info:
        fact_fn(-3)
    assert exc_info.value.code == 11
    assert evaluate(monadic_fact(x), {"x": 6}).value == 720
    assert not evaluate(monadic_fact(x), {"x": -3}).is_ok

    # Recursive struct destructuring: fib_pair(n) -> (fib(n), fib(n+1))
    fib_pair = fix(
        f,
        lamb(
            [x],
            [int32_t],
            condition(
                x <= 0,
                struct_val(0, 1),
                let((a, b), f(x - 1), struct_val(b, a + b)),
            ),
        ),
    )
    fib_fn = compiler.compile_ordered(fib_pair(x), [("x", int32_t)])
    assert fib_fn(0) == (0, 1)
    assert fib_fn(7) == (13, 21)
    assert evaluate(fib_pair(x), {"x": 7}) == (13, 21)

    # Recursive function mixing monadic bind with plain base return -> TypeError
    bad_rec = fix(
        f,
        lamb([x], [int32_t], condition(x > 0, do((r, ok(x)), f(x - 1)), 0)),
    )
    with pytest.raises(TypeError, match="StatusOr"):
        compiler.compile_ordered(bad_rec(x), [("x", int32_t)])

    # Infinite recursion with no base case -> TypeError
    inf_rec = fix(f, lamb([x], [int32_t], f(x)))
    with pytest.raises(TypeError, match="Cannot deduce return type"):
        compiler.compile_ordered(inf_rec(x), [("x", int32_t)])


def test_void_monad_soundness_and_maybe_void():
    compiler = Compiler()
    x, code, val = variable("x"), variable("code"), variable("val")

    # Void monad must not unify with non-void monad
    with pytest.raises(TypeError, match="Cannot unify"):
        compiler.compile_ordered(condition(x > 0, ok(), ok(42)), [("x", int32_t)])
    with pytest.raises(TypeError, match="Cannot unify"):
        compiler.compile_ordered(condition(x > 0, just(), just(42)), [("x", int32_t)])

    # Maybe[void] returns True for just() and False for nothing()
    maybe_void_fn = compiler.compile_ordered(condition(x > 0, just(), nothing()), [("x", int32_t)])
    assert maybe_void_fn(5) is True
    assert maybe_void_fn(0) is False

    # StatusOr[void] destructured locally as 1-tuple (code,)
    check_pos = lamb([x], [int32_t], condition(x > 0, ok(), err(7)))
    destr_void = let((code,), check_pos(x), code)
    fn_dv = compiler.compile_ordered(destr_void, [("x", int32_t)])
    assert fn_dv(5) == 0
    assert fn_dv(-1) == 7
    assert evaluate(destr_void, {"x": 5}) == 0
    assert evaluate(destr_void, {"x": -1}) == 7

    # Untyped err(42) cannot be destructured directly without value_type
    with pytest.raises(TypeError, match="value_type"):
        compiler.compile_ordered(let((code, val), err(42), code), [("x", int32_t)])
    fn_typed_err = compiler.compile_ordered(
        let((code, val), err(42, int32_t), condition(code == 0, val, -code)),
        [("x", int32_t)],
    )
    assert fn_typed_err(0) == -42


def test_struct_arguments_promotion_and_returned_monadic_funptr():
    compiler = Compiler()
    p = variable("p")
    a, b = variable("a"), variable("b")
    x = variable("x")

    # Top-level struct argument (8-byte {i32, i32} that packs into 1 SysV register in C)
    pair_t = struct([int32_t, int32_t])
    unpack_fn = compiler.compile_ordered(let((a, b), p, a * 1000 + b), [("p", pair_t)])
    assert unpack_fn((12, 34)) == 12034

    # Struct argument -> struct return round-trip
    swap_scale = compiler.compile_ordered(
        let((a, b), p, struct_val(b * 2.5, a + 1)),
        [("p", pair_t)],
    )
    d_out, i_out = swap_scale((10, 4))
    assert d_out == pytest.approx(10.0)
    assert i_out == 11

    # Element-wise promotion of plain structs across condition branches
    promoted_struct = compiler.compile_ordered(
        condition(x > 0, struct_val(1, 2), struct_val(1.5, 3)),
        [("x", int32_t)],
    )
    assert promoted_struct(1) == pytest.approx((1.0, 2))
    assert promoted_struct(-1) == pytest.approx((1.5, 3))

    # Returning a function pointer to a monadic function and invoking it from Python
    monadic_lamb = lamb([x], [int32_t], condition(x >= 0, ok(x * 10), err(5)))
    get_fn = compiler.compile_closed(monadic_lamb)
    fn_ptr = get_fn()
    assert fn_ptr(5) == 50
    with pytest.raises(LLVMStatusError) as exc_info:
        fn_ptr(-1)
    assert exc_info.value.code == 5


def test_store_and_err_type_validation():
    compiler = Compiler()
    x = variable("x")
    p = variable("p")

    with pytest.raises(TypeError, match="pointer"):
        compiler.compile_ordered(do(store(x, 0, 1), x), [("x", int32_t)])

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(do(store(p, struct_val(1, 2), 1.0), 0), [("p", pointer(double_t))])

    with pytest.raises(TypeError, match="Struct/Monad"):
        compiler.compile_ordered(err(struct_val(1, 2), int32_t), [("x", int32_t)])


def test_status_or_err_zero_and_out_of_range():
    compiler = Compiler()
    x = variable("x")

    # Constant 0 or out-of-int32-range rejected at compile time (M1)
    with pytest.raises(ValueError, match="non-zero int32"):
        compiler.compile_ordered(condition(x > 0, ok(x), err(0)), [("x", int32_t)])
    with pytest.raises(ValueError, match="non-zero int32"):
        compiler.compile_ordered(condition(x > 0, ok(x), err(1 << 32)), [("x", int32_t)])
    with pytest.raises(ValueError, match="non-zero int32"):
        compiler.compile_ordered(condition(x > 0, ok(x), err(-(1 << 31) - 1)), [("x", int32_t)])

    # LLVMStatusError validates code directly
    with pytest.raises(ValueError, match="non-zero int32"):
        LLVMStatusError(0)
    with pytest.raises(ValueError, match="non-zero int32"):
        LLVMStatusError(1 << 32)

    # Dynamic code == 0 at runtime is mapped to non-zero sentinel (1), never ok
    expr_dyn = condition(x > 10, ok(x), err(x))
    fn = compiler.compile_ordered(expr_dyn, [("x", int32_t)])
    assert fn(20) == 20
    with pytest.raises(LLVMStatusError) as exc_zero:
        fn(0)
    assert exc_zero.value.code == 1
    assert evaluate(expr_dyn, {"x": 0}).fields == (1, None)
    with pytest.raises(LLVMStatusError) as exc_nonzero:
        fn(7)
    assert exc_nonzero.value.code == 7

    # Unsigned bool_t (i1) error code zero-extends to +1 rather than sign-extending to -1
    b = variable("b")
    expr_bool_err = err(b, int32_t)
    fn_bool_err = compiler.compile_ordered(expr_bool_err, [("b", bool_t)])
    with pytest.raises(LLVMStatusError) as exc_bool:
        fn_bool_err(True)
    assert exc_bool.value.code == 1
    assert evaluate(expr_bool_err, {"b": True}).fields == (1, None)

    # Unsigned uint8_t error code zero-extends rather than sign-extending
    u = variable("u")
    fn_u8_err = compiler.compile_ordered(err(u, int32_t), [("u", uint8_t)])
    with pytest.raises(LLVMStatusError) as exc_u8:
        fn_u8_err(200)
    assert exc_u8.value.code == 200


def test_lambda_rejects_outer_local_capture():
    compiler = Compiler()
    x, y, a, b = variable("x"), variable("y"), variable("a"), variable("b")
    f = variable("f")

    # Capturing let-bound outer local variable -> TypeError (M3)
    with pytest.raises(TypeError, match="closures are not supported"):
        compiler.compile_ordered(
            let(y, x + 1, lamb([a], [int32_t], a + y)(3)),
            [("x", int32_t)],
        )

    # Capturing outer function parameter -> TypeError (M3)
    with pytest.raises(TypeError, match="closures are not supported"):
        compiler.compile_ordered(
            lamb([a], [int32_t], a + x)(3),
            [("x", int32_t)],
        )

    # Referencing an outer let-bound function IS allowed (module-level ir.Function)
    fn_ok = compiler.compile_ordered(
        let(f, lamb([a], [int32_t], a + 1), lamb([b], [int32_t], f(b) * 2)(x)),
        [("x", int32_t)],
    )
    assert fn_ok(5) == 12

    # Two lambdas with the same body calling different outer let-bound functions do not collide
    fn_distinct = compiler.compile_ordered(
        let(
            f,
            lamb([a], [int32_t], a + 1),
            lamb([b], [int32_t], f(b))(x)
            + let(f, lamb([a], [int32_t], a + 10), lamb([b], [int32_t], f(b))(x)),
        ),
        [("x", int32_t)],
    )
    assert fn_distinct(5) == 21


def test_non_converging_fix_raises_type_error():
    compiler = Compiler()
    x, f = variable("x"), variable("f")

    # Each inference iteration nests another StatusOr[...] -> never converges (M5)
    diverging = fix(
        f,
        lamb([x], [int32_t], condition(x <= 0, err(1), ok(f(x - 1)))),
    )
    with pytest.raises(TypeError, match="did not converge"):
        compiler.compile_ordered(diverging(x), [("x", int32_t)])


def test_monad_err_does_not_decode_payload():
    compiler = Compiler()
    x, s = variable("x"), variable("s")

    # M6: cstring payload on error path must not be dereferenced/decoded
    fn = compiler.compile_ordered(
        condition(x > 0, ok(s), err(3, cstring)), [("x", int32_t), ("s", cstring)]
    )
    assert fn(1, "hi") == "hi"
    with pytest.raises(LLVMStatusError) as exc_info:
        fn(0, "hi")
    assert exc_info.value.code == 3

    # Custom handler sees (code, None) on error without decoding payload
    compiler2 = Compiler()
    compiler2.register_type_handler("StatusOr", lambda fields: fields)
    fn2 = compiler2.compile_ordered(
        condition(x > 0, ok(s), err(3, cstring)), [("x", int32_t), ("s", cstring)]
    )
    assert fn2(1, "hi") == (0, "hi")
    assert fn2(0, "hi") == (3, None)


def test_deep_expression_compiles_linearly():
    compiler = Compiler()
    x = variable("x")

    # G1: deeply nested condition and chained additions compile quickly
    expr = x
    for i in range(150):
        expr = condition(x == i, i * 2, expr)
    fn = compiler.compile_ordered(expr, [("x", int32_t)])
    assert fn(42) == 84
    assert fn(200) == 200

    chain = x
    for _ in range(300):
        chain = chain + 1
    fn_chain = compiler.compile_ordered(chain, [("x", int32_t)])
    assert fn_chain(5) == 305


def test_monad_type_handler_distinguishes_signed_and_unsigned():
    # M7: type handlers keyed by str(MonadType) distinguish StatusOr[int32_t] vs StatusOr[uint32_t]
    compiler = Compiler()
    compiler.register_type_handler(str(status_or(int32_t)), lambda fields: ("signed", fields[1]))
    compiler.register_type_handler(str(status_or(uint32_t)), lambda fields: ("unsigned", fields[1]))

    x = variable("x")
    fn_s = compiler.compile_ordered(ok(x), [("x", int32_t)])
    fn_u = compiler.compile_ordered(ok(x), [("x", uint32_t)])

    assert fn_s(-5) == ("signed", -5)
    assert fn_u(3_000_000_000) == ("unsigned", 3_000_000_000)
