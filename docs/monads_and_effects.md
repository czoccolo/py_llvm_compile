# Structs, Monads & Side Effects

`py_llvm_compile` unifies multi-value returns, imperative buffer mutation (`store`), and short-circuiting error propagation (`StatusOr`, `Maybe`) around a single orthogonal construct: **`let`** (and its **`do(...)`** sequencing sugar).

---

## 1. Plain Structs & Tuple Destructuring

Construct anonymous aggregates with `struct_val(e0, e1, ...)` (or built-in `divmod(a, b)`). To keep operator expressions unambiguous, struct and monad values cannot be used directly in arithmetic or `condition` predicates — consume them by destructuring with `let((f0, f1, ...), rhs, body)`:

- **Across the Python boundary**: Struct parameters and return values use portable pointer-based C-ABI trampolines (avoiding platform register-packing mismatches) and marshal naturally as Python `tuple`s (or `ctypes.Structure` instances).

```python
from py_llvm_compile import Compiler, int32_t, let, struct, struct_val, variable

compiler = Compiler()
a, b, q, r = variable("a"), variable("b"), variable("q"), variable("r")

# Destructure divmod inside LLVM IR
quot_rem = compiler.compile_ordered(
    let((q, r), divmod(a, b), struct_val(q, r, q * b + r)),
    [("a", int32_t), ("b", int32_t)],
)
assert quot_rem(17, 5) == (3, 2, 17)

# Pass a Python tuple into a struct parameter
p = variable("p")
pair_t = struct([int32_t, int32_t])
Manhattan = compiler.compile_ordered(let((a, b), p, abs(a) + abs(b)), [("p", pair_t)])
assert Manhattan((-7, 12)) == 19
```

---

## 2. `let` Semantics & `do(...)` Sequencing Sugar

`let(target, rhs, body)` has three orthogonal forms depending on `target` and `rhs`:

| `let` Form | When `rhs` is... | Behavior |
|---|---|---|
| `let(x, rhs, body)` | Scalar or plain `struct` | Evaluates `rhs` once, binds `x`, evaluates `body`. |
| `let(x, rhs, body)` or `let(None, rhs, body)` | `MonadType` (`StatusOr[T]`, `Maybe[T]`, ...) | **Monadic bind (`>>=`)**: requires enclosing function to return the **same monad family**. Unwraps `x: T` on success; immediately returns the propagated error/empty state on failure. |
| `let((f0, f1, ...), rhs, body)` | Plain `struct` **or** `MonadType` | **Explicit destructuring**: extracts raw fields (`(code, val)` for `StatusOr`, `(present, val)` for `Maybe`) without short-circuiting. Allowed in **any** function for local error recovery. |

### `do(*steps)` Sugar & `store(ptr, index, value)`

`do(*steps)` desugars right-to-left into nested `let` expressions:
- A 2-tuple `(target, rhs)` becomes `let(target, rhs, rest)`.
- Any bare expression `step` (such as `store(ptr, i, val)`, which has type `void_t`, or a `StatusOr[void_t]` check) becomes `let(None, step, rest)`.
- The final item in `do(...)` is the body expression.

Because monadic failure branches emit an immediate `ret`, the success path stays in **tail position**, preserving LLVM tail-call elimination on monadic loops!

---

## 3. Built-in Monads: `StatusOr` and `Maybe`

### `status_or(T)` — Fallible Computations with Error Codes

- **Constructors**:
  - `ok(val)` -> `StatusOr[T]` with `status == 0`; `ok()` -> `StatusOr[void_t]`.
  - `err(code, value_type=None)` -> `StatusOr[T]` with a **non-zero `int32_t`** status code (`code == 0` or out-of-range constants raise `ValueError` at compile time; dynamic `0` at runtime maps to `1`). `value_type` is inferred automatically when unified with a sibling `ok(...)` branch.
- **Default Python return handler**:
  - When `status == 0`: returns the unwrapped Python value (or `None` for `status_or(void_t)`).
  - When `status != 0`: raises `LLVMStatusError(code)` (with `.code` set to the `int`).

```python
import pytest
from py_llvm_compile import (
    Compiler,
    LLVMStatusError,
    condition,
    do,
    err,
    int32_t,
    lamb,
    let,
    ok,
    variable,
)

compiler = Compiler()
a, b, c = variable("a"), variable("b"), variable("c")
x, y, code, val = variable("x"), variable("y"), variable("code"), variable("val")

safe_div = lamb([a, b], [int32_t, int32_t], condition(b == 0, err(42), ok(a // b)))

# Auto-propagating monadic pipeline
pipeline = compiler.compile_ordered(
    do(
        (x, safe_div(a, b)),
        (y, safe_div(x, c)),
        ok(y + 1),
    ),
    [("a", int32_t), ("b", int32_t), ("c", int32_t)],
)
assert pipeline(100, 5, 4) == 6
with pytest.raises(LLVMStatusError) as exc_info:
    pipeline(100, 0, 4)
assert exc_info.value.code == 42

# Local error recovery inside a plain int32_t function via tuple destructuring
div_or_default = compiler.compile_ordered(
    let((code, val), safe_div(a, b), condition(code == 0, val, -1)),
    [("a", int32_t), ("b", int32_t)],
)
assert div_or_default(20, 4) == 5
assert div_or_default(20, 0) == -1
```

### `maybe(T)` — Optional Values

- **Constructors**:
  - `just(val)` -> `Maybe[T]`; `just()` -> `Maybe[void_t]`.
  - `nothing(value_type=None)` -> empty `Maybe[T]`.
- **Default Python return handler**:
  - For `maybe(T)` (`T != void_t`): returns unwrapped `T` when present, or `None` when empty.
  - For `maybe(void_t)`: returns `True` for `just()` and `False` for `nothing()`.

```python
from py_llvm_compile import Compiler, condition, do, int32_t, just, lamb, nothing, variable

compiler = Compiler()
a, b, x = variable("a"), variable("b"), variable("x")

half_even = lamb([a], [int32_t], condition((a % 2) == 0, just(a // 2), nothing()))
quarter = compiler.compile_ordered(
    do((x, half_even(a)), half_even(x)),
    [("a", int32_t)],
)
assert quarter(20) == 5
assert quarter(10) is None
```

---

## 4. Custom Type Handlers & Custom Monads

You can override how any monad is converted back to Python on a per-`Compiler` basis using `compiler.register_type_handler(key, fn)`:

- Keys are matched from most specific to general:
  1. Exact AST type string `str(MonadType)` (e.g. `"StatusOr[uint32_t]"` vs `"StatusOr[int32_t]"`).
  2. LLVM identified struct name (e.g. `"StatusOr.i32"`).
  3. Monad family name (e.g. `"StatusOr"` or `"Maybe"`).
- On error paths, payload fields are not decoded and arrive as `(tag, None)`.

```python
from py_llvm_compile import Compiler, condition, err, int32_t, ok, status_or, uint32_t, variable

compiler = Compiler()
compiler.register_type_handler(
    str(status_or(uint32_t)),
    lambda fields: ("ok", fields[1]) if fields[0] == 0 else ("err", fields[0]),
)

x = variable("x")
fn = compiler.compile_ordered(
    condition(x > uint32_t(0), ok(x * uint32_t(2)), err(7)),
    [("x", uint32_t)],
)
assert fn(15) == ("ok", 30)
assert fn(0) == ("err", 7)
```

For entirely new monad families, define a `MonadDescriptor` and register it with `register_monad(descriptor)`, then construct values in AST expressions via `monad_ok(family, value)` and `monad_err(family, code, value_type)`.
