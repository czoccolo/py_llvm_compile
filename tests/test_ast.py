import pytest

from py_llvm_compile.ast import (
    array,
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
    pointer,
    struct,
    variable,
)


def test_condition_and_eval():
    x = variable("x")
    e = condition(x, on_true=1 + x, on_false=x + 2)
    assert str(e) == "x?radd(x,1):add(x,2)"
    assert evaluate(e, {"x": 0}) == 2
    assert evaluate(e, {"x": 5}) == 6


def test_call_eval():
    x = variable("x")
    y = variable("y")
    f = variable("f")
    assert evaluate(f(x, y), {"f": lambda z, w: z + w, "x": 1, "y": 2}) == 3


def test_fix_lambda_eval():
    x = variable("x")
    f = variable("f")
    fact = fix(f, lamb([x], [int32_t], condition(x > 0, x * f(x - 1), 1)))
    assert evaluate(fact(5), {}) == 120
    assert evaluate(fact(0), {}) == 1


def test_function_and_extern_eval():
    x = variable("x")
    y = variable("y")
    e = function("z", [x, y], [int32_t, int32_t], x + y)
    expr = e(1, 2) + extern("z", int32_t, [int32_t, int32_t])(2, 3)
    assert evaluate(expr, {"y": 7}) == 8


def test_type_representations_and_coercions():
    assert str(bool_t) == "bool_t"
    assert str(int8_t) == "int8_t"
    assert str(int32_t) == "int32_t"
    assert str(int64_t) == "int64_t"
    assert str(float_t) == "float_t"
    assert str(double_t) == "double_t"
    assert str(cstring) == "cstring"
    assert str(pointer(int8_t)) == "int8_t*"
    assert str(pointer(int32_t)) == "int32_t*"
    assert str(array(int32_t, 4)) == "int32_t[4]"
    assert str(struct([int32_t, double_t])) == "[int32_t, double_t]"

    assert bool_t(42) == 1
    assert bool_t(0) == 0
    assert int8_t(257) == 1
    assert double_t(3) == pytest.approx(3.0)
    assert struct([int32_t, double_t])([5, 2]) == [5, 2.0]
    assert str(box(42)) == "42"
