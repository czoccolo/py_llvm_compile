import ctypes
import sys
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import pytest

from py_llvm_compile import (
    Compiler,
    LLVMStatusError,
    condition,
    const_pointer,
    cstring,
    do,
    double_t,
    fix,
    func_type,
    int32_t,
    just,
    lamb,
    let,
    maybe,
    ok,
    pointer,
    status_or,
    store,
    struct,
    variable,
    void_t,
)


def test_registered_callbacks_scalar_struct_maybe_and_status_or():
    compiler = Compiler()
    x, a, b = variable("x"), variable("a"), variable("b")

    # Scalar & cstring registered callbacks
    cb_triple = compiler.register_callback("py_triple", lambda v: v * 3, int32_t, [int32_t])
    cb_len = compiler.register_callback("py_strlen", lambda s: len(s), int32_t, [cstring])

    fn_scalar = compiler.compile_ordered(cb_triple(x) + cb_len("hello"), [("x", int32_t)])
    assert fn_scalar(7) == 26

    # Duplicate callback symbol name is rejected
    with pytest.raises(ValueError, match="already registered"):
        compiler.register_callback("py_triple", lambda v: v, int32_t, [int32_t])

    # Struct-taking and struct-returning registered callback
    pair_t = struct([int32_t, double_t])
    cb_swap = compiler.register_callback(
        "py_swap_pair",
        lambda pair: (pair[1] * 2.0, pair[0] + 1),
        struct([double_t, int32_t]),
        [pair_t],
    )
    fn_swap = compiler.compile_ordered(
        let((a, b), cb_swap(x), a + b),
        [("x", pair_t)],
    )
    assert fn_swap((4, 3.5)) == pytest.approx(12.0)

    # Maybe-returning registered callback
    table = {10: 1.25, 20: 2.5}
    cb_lookup = compiler.register_callback(
        "py_lookup", lambda k: table.get(k), maybe(double_t), [int32_t]
    )
    fn_lookup = compiler.compile_ordered(
        let(a, cb_lookup(x), just(a * 10.0)),
        [("x", int32_t)],
    )
    assert fn_lookup(20) == pytest.approx(25.0)
    assert fn_lookup(99) is None

    # StatusOr-returning registered callback
    def py_checked_sqrt(val: float) -> float:
        if val < 0.0:
            raise ValueError("negative sqrt domain")
        return float(val**0.5)

    cb_sqrt = compiler.register_callback(
        "py_checked_sqrt", py_checked_sqrt, status_or(double_t), [double_t]
    )
    fn_sqrt = compiler.compile_ordered(
        let(a, cb_sqrt(x), ok(a + 1.0)),
        [("x", double_t)],
    )
    assert fn_sqrt(9.0) == pytest.approx(4.0)
    with pytest.raises(ValueError, match="negative sqrt domain"):
        fn_sqrt(-4.0)


def test_dynamic_func_type_callbacks_and_lamb_coercion():
    compiler = Compiler()
    x = variable("x")
    cb = variable("cb")
    use_cb = variable("use_cb")
    v = variable("v")

    # Dynamic scalar callback
    apply_twice = compiler.compile_ordered(
        cb(cb(x)),
        [("x", int32_t), ("cb", func_type(int32_t, [int32_t]))],
    )
    assert apply_twice(3, lambda n: n * 2 + 1) == 15
    assert apply_twice(3, lambda n: n + 10) == 23

    # Coercing / unifying internal lamb with struct-returning func_type
    cb_ty = func_type(status_or(int32_t), [int32_t])
    fallback_lamb = lamb([x], [int32_t], ok(x * 100))
    chosen = condition(use_cb > 0, cb, fallback_lamb)
    run_chosen = compiler.compile_ordered(
        let(v, chosen(x), ok(v + 1)),
        [("use_cb", int32_t), ("x", int32_t), ("cb", cb_ty)],
    )
    assert run_chosen(1, 5, lambda n: n * 3) == 16
    assert run_chosen(0, 5, lambda n: n * 3) == 501


def test_recoverable_status_error_vs_unrecoverable_exception():
    compiler = Compiler()
    x, cb = variable("x"), variable("cb")
    code, val = variable("code"), variable("val")

    cb_ty = func_type(status_or(int32_t), [int32_t])

    # 1. Local recovery in an int32_t-returning function via destructuring let
    recover_fn = compiler.compile_ordered(
        let((code, val), cb(x), condition(code == 0, val, -code * 10)),
        [("x", int32_t), ("cb", cb_ty)],
    )

    def fallible_cb(n: int) -> int:
        if n == -1:
            raise LLVMStatusError(42)  # recoverable numeric code!
        if n == -2:
            raise KeyError("fatal python error")  # unrecoverable exception!
        if n == -3:
            raise LLVMStatusError(0)  # invalid 0 error code -> ValueError!
        return n * 5

    assert recover_fn(4, fallible_cb) == 20
    # Recoverable LLVMStatusError(42) is handled inside LLVM without raising in Python!
    assert recover_fn(-1, fallible_cb) == -420
    # Unrecoverable KeyError is NEVER swallowed by local destructuring!
    with pytest.raises(KeyError, match="fatal python error"):
        recover_fn(-2, fallible_cb)
    # Invalid LLVMStatusError(0) raises ValueError
    with pytest.raises(ValueError, match="non-zero int32"):
        recover_fn(-3, fallible_cb)

    # 2. Monadic propagation of recoverable LLVMStatusError(42) raises LLVMStatusError(42)
    prop_fn = compiler.compile_ordered(
        let(val, cb(x), ok(val + 1)),
        [("x", int32_t), ("cb", cb_ty)],
    )
    assert prop_fn(4, fallible_cb) == 21
    with pytest.raises(LLVMStatusError) as exc_info:
        prop_fn(-1, fallible_cb)
    assert exc_info.value.code == 42

    # 3. Non-monadic callback raising inside a loop: short-circuits callback re-entry
    loop = variable("loop")
    i, n = variable("i"), variable("n")
    void_cb_ty = func_type(void_t, [int32_t])
    run_loop = fix(
        loop,
        lamb(
            [i, n, cb],
            [int32_t, int32_t, void_cb_ty],
            condition(i < n, do(cb(i), loop(i + 1, n, cb)), 0),
        ),
    )
    loop_fn = compiler.compile_ordered(
        run_loop(0, n, cb),
        [("n", int32_t), ("cb", void_cb_ty)],
    )
    calls = 0

    def fail_on_third(idx: int) -> None:
        nonlocal calls
        calls += 1
        if idx == 2:
            raise RuntimeError("boom at 2")

    with pytest.raises(RuntimeError, match="boom at 2"):
        loop_fn(100, fail_on_third)
    assert calls == 3  # called for idx 0, 1, 2 only — skipped 3..99!


def test_tail_recursive_status_or_callback_loop_elimination():
    compiler = Compiler(opt_level=2)
    loop = variable("loop")
    i, n, acc, cb, v = (
        variable("i"),
        variable("n"),
        variable("acc"),
        variable("cb"),
        variable("v"),
    )
    cb_ty = func_type(status_or(int32_t), [int32_t])

    sum_cb = fix(
        loop,
        lamb(
            [i, n, acc, cb],
            [int32_t, int32_t, int32_t, cb_ty],
            condition(
                i < n,
                do((v, cb(i)), loop(i + 1, n, acc + v, cb)),
                ok(acc),
            ),
        ),
    )
    fn = compiler.compile_ordered(sum_cb(0, n, 0, cb), [("n", int32_t), ("cb", cb_ty)])

    # Verify LLVM -O2 eliminated the recursive lambda call into a flat native loop
    opt_ir = compiler.last_ir
    assert opt_ir is not None
    assert "call fastcc" not in opt_ir

    # Run 20,000 iterations without stack overflow
    assert fn(20_000, lambda k: 1) == 20_000


def test_reentrant_and_multithreaded_callbacks():
    compiler = Compiler()
    x, cb = variable("x"), variable("cb")
    v = variable("v")
    cb_ty = func_type(status_or(int32_t), [int32_t])

    inner_fn = compiler.compile_ordered(
        condition(x < 0, ok(-999), let(v, cb(x), ok(v + 1))),
        [("x", int32_t), ("cb", cb_ty)],
    )
    outer_fn = compiler.compile_ordered(
        let(v, cb(x), ok(v * 2)),
        [("x", int32_t), ("cb", cb_ty)],
    )

    def outer_cb(n: int) -> int:
        # Re-entrant JIT call whose exception is caught inside the callback!
        try:
            inner_fn(n, lambda _k: (_ for _ in ()).throw(ValueError("caught inner")))
        except ValueError:
            pass
        return inner_fn(n, lambda k: k * 10)

    assert outer_fn(5, outer_cb) == 102  # inner returns 51, outer returns 102

    # Multi-threaded calls sharing the same compiled function
    def worker(seed: int) -> int:
        if seed % 7 == 0:
            with pytest.raises(RuntimeError, match=f"err-{seed}"):
                outer_fn(seed, lambda _k: (_ for _ in ()).throw(RuntimeError(f"err-{seed}")))
            return -1
        return outer_fn(seed, lambda k: k + 3)

    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(worker, range(1, 40)))
    for idx, seed in enumerate(range(1, 40)):
        expected = -1 if seed % 7 == 0 else (seed + 3) * 2
        assert results[idx] == expected


def test_dynamic_numpy_array_factory_end_to_end():
    n, inp, alloc = variable("n"), variable("inp"), variable("alloc")
    count_fn, fill_fn = variable("count_fn"), variable("fill_fn")
    i, acc, out, j, m = (
        variable("i"),
        variable("acc"),
        variable("out"),
        variable("j"),
        variable("m"),
    )

    count_pos = fix(
        count_fn,
        lamb(
            [i, acc, n, inp],
            [int32_t, int32_t, int32_t, const_pointer(double_t)],
            condition(
                i < n,
                count_fn(i + 1, acc + condition(inp[i] > 0.0, 1, 0), n, inp),
                acc,
            ),
        ),
    )

    fill_pos = fix(
        fill_fn,
        lamb(
            [out, i, j, n, inp],
            [pointer(double_t), int32_t, int32_t, int32_t, const_pointer(double_t)],
            condition(
                i < n,
                condition(
                    inp[i] > 0.0,
                    do(store(out, j, inp[i]), fill_fn(out, i + 1, j + 1, n, inp)),
                    fill_fn(out, i + 1, j, n, inp),
                ),
                0,
            ),
        ),
    )

    expr = do(
        (m, count_pos(0, 0, n, inp)),
        (out, alloc(m)),
        fill_pos(out, 0, 0, n, inp),
        ok(m),
    )

    compiler = Compiler()
    jit_filter = compiler.compile_ordered(
        expr,
        [
            ("n", int32_t),
            ("inp", const_pointer(double_t)),
            ("alloc", func_type(status_or(pointer(double_t)), [int32_t])),
        ],
    )

    def filter_positives(arr: np.ndarray, max_alloc: int | None = None) -> np.ndarray:
        result: list[np.ndarray] = []

        def make_out(size: int) -> np.ndarray:
            if max_alloc is not None and size > max_alloc:
                raise MemoryError(f"requested {size} > {max_alloc}")
            buf = np.empty(size, dtype=np.float64)
            result.append(buf)
            return buf

        count = jit_filter(len(arr), arr, make_out)
        assert count == len(result[0])
        return result[0]

    # Mixed array (read-only input!)
    mixed = np.array([-3.0, 1.5, 0.0, 4.25, -0.5, 9.0], dtype=np.float64)
    mixed.flags.writeable = False
    out_mixed = filter_positives(mixed)
    assert out_mixed.dtype == np.float64
    assert list(out_mixed) == pytest.approx([1.5, 4.25, 9.0])

    # Empty output (0 positives)
    neg_only = np.array([-1.0, -2.0, 0.0], dtype=np.float64)
    out_empty = filter_positives(neg_only)
    assert out_empty.shape == (0,)

    # Empty input
    out_zero = filter_positives(np.empty(0, dtype=np.float64))
    assert out_zero.shape == (0,)

    # All positive
    all_pos = np.array([2.0, 4.0, 8.0], dtype=np.float64)
    assert list(filter_positives(all_pos)) == pytest.approx([2.0, 4.0, 8.0])

    # Factory raises MemoryError -> short-circuits before fill_pos and re-raises MemoryError
    with pytest.raises(MemoryError, match="requested 3 > 2"):
        filter_positives(all_pos, max_alloc=2)

    # Factory returning a read-only buffer for mutable pointer(double_t) fails with BufferError
    def bad_readonly_factory(size: int) -> np.ndarray:
        buf = np.zeros(size, dtype=np.float64)
        buf.flags.writeable = False
        return buf

    with pytest.raises((BufferError, ValueError)):
        jit_filter(len(all_pos), all_pos, bad_readonly_factory)


def test_callback_status_code_truncation_rejected():
    # M2: out-of-range status code (even if mutated past __init__) must not truncate to 0
    compiler = Compiler()
    x, cb = variable("x"), variable("cb")
    cb_ty = func_type(status_or(int32_t), [int32_t])
    v = variable("v")
    fn = compiler.compile_ordered(let(v, cb(x), ok(v)), [("x", int32_t), ("cb", cb_ty)])

    def bad_code_cb(_n: int) -> int:
        exc = LLVMStatusError(1)
        exc.code = 1 << 32
        raise exc

    with pytest.raises(ValueError, match="non-zero int32"):
        fn(1, bad_code_cb)


def test_callback_without_active_frame_unraisable_and_forbids_borrowed_returns():
    # B2: invoking a callback directly with no active JIT call frame
    from py_llvm_compile.llvm_w import _make_python_callback_cfunc, ast_ctypes_type

    captured: list[tuple[type[BaseException], str]] = []
    orig_hook = sys.unraisablehook

    def record_hook(args):
        captured.append((args.exc_type, str(args.exc_value)))

    sys.unraisablehook = record_hook
    try:
        # 1. Scalar callback raising with no frame reports via sys.unraisablehook and returns 0
        c_scalar = _make_python_callback_cfunc(
            lambda _x: (_ for _ in ()).throw(ValueError("no-frame boom")),
            int32_t,
            [int32_t],
            context=None,
        )
        assert c_scalar(5) == 0
        assert len(captured) == 1
        assert captured[0][0] is ValueError
        assert "no-frame boom" in captured[0][1]

        # 2. Callback returning cstring with no frame is forbidden (RuntimeError via unraisablehook)
        captured.clear()
        c_str = _make_python_callback_cfunc(
            lambda: "hello",
            cstring,
            [],
            context=None,
        )
        assert c_str() is None
        assert len(captured) == 1
        assert captured[0][0] is RuntimeError
        assert "outside an active JIT call frame" in captured[0][1]

        # 3. sret callback returning StatusOr[cstring] with no frame is forbidden and sets err=-1
        captured.clear()
        st_ty = status_or(cstring)
        c_sret = _make_python_callback_cfunc(
            lambda: "hello",
            st_ty,
            [],
            context=None,
        )
        out = ast_ctypes_type(st_ty)()
        c_sret(ctypes.byref(out))
        assert out.f0 == -1
        assert len(captured) == 1
        assert captured[0][0] is RuntimeError
    finally:
        sys.unraisablehook = orig_hook
