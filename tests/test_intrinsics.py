import math

import pytest

from py_llvm_compile import (
    Compiler,
    bool_t,
    condition,
    cstring,
    double_t,
    evaluate,
    float_t,
    int32_t,
    intrinsic,
    intrinsics,
    variable,
)


@pytest.mark.parametrize(
    ("ast_ty", "suffix", "tol"),
    [
        (float_t, "f32", 1e-6),
        (double_t, "f64", 1e-12),
    ],
)
def test_unary_intrinsics_fxx(ast_ty, suffix, tol):
    x = variable("x")
    c = Compiler(opt_level=0)

    fn_exp = c.compile_ordered(intrinsics.exp(x), [("x", ast_ty)])
    assert fn_exp.return_ast_type == ast_ty
    assert f"llvm.exp.{suffix}" in (c.context.last_ir or "")
    assert math.isclose(fn_exp(0.0), 1.0, rel_tol=tol, abs_tol=tol)
    assert math.isclose(fn_exp(1.5), math.exp(1.5), rel_tol=tol)
    assert math.isclose(fn_exp(-2.0), math.exp(-2.0), rel_tol=tol)

    fn_log = c.compile_ordered(intrinsics.log(x), [("x", ast_ty)])
    assert fn_log.return_ast_type == ast_ty
    assert f"llvm.log.{suffix}" in (c.context.last_ir or "")
    assert math.isclose(fn_log(1.0), 0.0, rel_tol=tol, abs_tol=tol)
    assert math.isclose(fn_log(math.e), 1.0, rel_tol=tol)
    assert math.isclose(fn_log(10.0), math.log(10.0), rel_tol=tol)


@pytest.mark.parametrize(
    ("ast_ty", "suffix", "tol"),
    [
        (float_t, "f32", 1e-6),
        (double_t, "f64", 1e-12),
    ],
)
def test_binary_intrinsics_fxx(ast_ty, suffix, tol):
    x, y = variable("x"), variable("y")
    c = Compiler(opt_level=0)

    # maxnum / fmax
    fn_max = c.compile_ordered(intrinsics.fmax(x, y), [("x", ast_ty), ("y", ast_ty)])
    assert fn_max.return_ast_type == ast_ty
    assert f"llvm.maxnum.{suffix}" in (c.context.last_ir or "")
    assert math.isclose(fn_max(2.5, -1.5), 2.5, rel_tol=tol)
    assert math.isclose(fn_max(float("nan"), 3.0), 3.0, rel_tol=tol)
    assert math.isclose(fn_max(3.0, float("nan")), 3.0, rel_tol=tol)
    assert math.isnan(fn_max(float("nan"), float("nan")))

    # minnum / fmin
    fn_min = c.compile_ordered(intrinsics.fmin(x, y), [("x", ast_ty), ("y", ast_ty)])
    assert fn_min.return_ast_type == ast_ty
    assert f"llvm.minnum.{suffix}" in (c.context.last_ir or "")
    assert math.isclose(fn_min(2.5, -1.5), -1.5, rel_tol=tol)
    assert math.isclose(fn_min(float("nan"), 3.0), 3.0, rel_tol=tol)
    assert math.isclose(fn_min(3.0, float("nan")), 3.0, rel_tol=tol)
    assert math.isnan(fn_min(float("nan"), float("nan")))

    # copysign
    fn_cs = c.compile_ordered(intrinsics.copysign(x, y), [("x", ast_ty), ("y", ast_ty)])
    assert fn_cs.return_ast_type == ast_ty
    assert f"llvm.copysign.{suffix}" in (c.context.last_ir or "")
    assert math.isclose(fn_cs(3.5, -1.0), -3.5, rel_tol=tol)
    assert math.isclose(fn_cs(-3.5, 1.0), 3.5, rel_tol=tol)
    assert math.copysign(1.0, fn_cs(0.0, -0.0)) == -1.0


@pytest.mark.parametrize(
    ("ast_ty", "llvm_ty", "suffix"),
    [
        (float_t, "float", "f32"),
        (double_t, "double", "f64"),
    ],
)
def test_predicate_intrinsics_fxx(ast_ty, llvm_ty, suffix):
    x = variable("x")
    c = Compiler(opt_level=0)

    fn_isnan = c.compile_ordered(intrinsics.isnan(x), [("x", ast_ty)])
    assert fn_isnan.return_ast_type == bool_t
    assert f"fcmp une {llvm_ty}" in (c.context.last_ir or "")
    assert fn_isnan(float("nan")) is True
    assert fn_isnan(0.0) is False
    assert fn_isnan(-0.0) is False
    assert fn_isnan(float("inf")) is False
    assert fn_isnan(float("-inf")) is False

    fn_isinf = c.compile_ordered(intrinsics.isinf(x), [("x", ast_ty)])
    assert fn_isinf.return_ast_type == bool_t
    assert f"llvm.fabs.{suffix}" in (c.context.last_ir or "")
    assert fn_isinf(float("inf")) is True
    assert fn_isinf(float("-inf")) is True
    assert fn_isinf(float("nan")) is False
    assert fn_isinf(0.0) is False
    assert fn_isinf(1.5) is False

    # Direct composition with condition() and bitwise-or without != 0
    sanitize = c.compile_ordered(
        condition(intrinsics.isnan(x) | intrinsics.isinf(x), ast_ty(0.0), x),
        [("x", ast_ty)],
    )
    assert sanitize(float("nan")) == 0.0
    assert sanitize(float("inf")) == 0.0
    assert sanitize(float("-inf")) == 0.0
    assert math.isclose(sanitize(2.25), 2.25, rel_tol=1e-6)


def test_intrinsic_type_promotion():
    a, b, k = variable("a"), variable("b"), variable("k")
    c = Compiler(opt_level=0)

    # float_t + double_t -> double_t (llvm.maxnum.f64)
    fn_mixed = c.compile_ordered(intrinsics.maxnum(a, b), [("a", float_t), ("b", double_t)])
    assert fn_mixed.return_ast_type == double_t
    assert "llvm.maxnum.f64" in (c.context.last_ir or "")
    assert math.isclose(fn_mixed(1.5, 2.25), 2.25, rel_tol=1e-12)

    # int32_t -> double_t (llvm.exp.f64)
    fn_int = c.compile_ordered(intrinsics.exp(k), [("k", int32_t)])
    assert fn_int.return_ast_type == double_t
    assert "llvm.exp.f64" in (c.context.last_ir or "")
    assert math.isclose(fn_int(2), math.exp(2.0), rel_tol=1e-12)


def test_intrinsic_evaluate_interpreter():
    x, y = variable("x"), variable("y")
    assert math.isclose(evaluate(intrinsics.exp(x), {"x": 1.0}), math.e)
    assert math.isclose(evaluate(intrinsics.log(x), {"x": math.e}), 1.0)
    assert evaluate(intrinsics.maxnum(x, y), {"x": float("nan"), "y": 4.0}) == 4.0
    assert evaluate(intrinsics.minnum(x, y), {"x": 4.0, "y": float("nan")}) == 4.0
    assert evaluate(intrinsics.copysign(x, y), {"x": 3.0, "y": -2.0}) == -3.0
    assert evaluate(intrinsics.isnan(x), {"x": float("nan")}) is True
    assert evaluate(intrinsics.isnan(x), {"x": 1.0}) is False
    assert evaluate(intrinsics.isinf(x), {"x": float("-inf")}) is True
    assert evaluate(intrinsics.isinf(x), {"x": float("nan")}) is False


def test_intrinsic_errors():
    x = variable("x")
    c = Compiler()

    with pytest.raises(ValueError, match="Unknown intrinsic"):
        c.compile_ordered(intrinsic("does_not_exist", x), [("x", double_t)])

    with pytest.raises(TypeError, match="expects 1 argument"):
        c.compile_ordered(intrinsic("exp", x, x), [("x", double_t)])

    with pytest.raises(TypeError, match="requires numeric arguments"):
        c.compile_ordered(intrinsics.exp(x), [("x", cstring)])


def test_extern_not_intercepted_by_intrinsics():
    """User-registered callbacks or externs named 'exp' must not be hijacked."""
    x = variable("x")
    c = Compiler()
    called_with: list[float] = []

    def custom_exp(v: float) -> float:
        called_with.append(v)
        return v + 100.0

    ext_exp = c.register_callback("exp", custom_exp, double_t, [double_t])
    fn = c.compile_ordered(ext_exp(x), [("x", double_t)])
    assert fn(5.0) == 105.0
    assert called_with == [5.0]
