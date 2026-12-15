# Zero-Copy Buffers & Python Callbacks

`py_llvm_compile` bridges native LLVM loops with Python memory and Python functions without requiring Cython, C extensions, or a hard runtime dependency on NumPy.

---

## 1. Zero-Copy Buffer Protocol Marshaling

Any non-`ctypes` Python object implementing the [CPython Buffer Protocol](https://docs.python.org/3/c-api/buffer.html) (`numpy.ndarray`, `array.array`, `bytes`, `bytearray`, `memoryview`) can be passed directly to `const_pointer(T)` or `pointer(T)` parameters where `T` is a scalar (`bool_t`, `int8_t`..`int64_t`, `uint8_t`..`uint64_t`, `float_t`, `double_t`).

### Safety & Validation Contract

At each call, `py_llvm_compile` acquires a `Py_buffer` view pinned for the duration of the JIT call (and released automatically in a `finally:` block):

1. **`const_pointer(T)` vs mutable `pointer(T)`**:
   - `const_pointer(T)` accepts both writable and **read-only** buffers zero-copy (`bytes`, `memoryview(b"...")`, `np.ndarray` with `flags.writeable = False`), while forbidding `store()` at compile time.
   - `pointer(T)` requests `PyBUF_WRITABLE`, rejecting read-only buffers with `BufferError` / `ValueError`.
2. **C-contiguity (`PyBUF_C_CONTIGUOUS`)**: Non-contiguous slices (`arr[::2]`) and Fortran-order / transposed arrays (`mat.T`) are rejected with `BufferError` / `ValueError`.
3. **Exact dtype & signedness (`PyBUF_FORMAT`)**: Format character and `itemsize` must match `T` (`float32` is rejected for `double_t`; `uint8` / `'B'` is rejected for mutable `pointer(int8_t)`, though read-only `const_pointer(int8_t)` also accepts `'B'` for convenient `bytes`/`bytearray` inspection).
4. **Native endianness & natural alignment**: Non-native byte-order buffers (e.g. `'>f8'` on little-endian hosts) raise `TypeError`; unaligned buffers (e.g. `np.frombuffer(..., offset=1)` for `int32_t`) raise `ValueError`.
5. **Explicit length**: Raw pointers carry no length metadata; always pass the element count `n` alongside the buffer.

```python
import array
from py_llvm_compile import Compiler, const_pointer, do, double_t, int32_t, pointer, store, variable

compiler = Compiler()
src, dst = variable("src"), variable("dst")

kernel = compiler.compile_ordered(
    do(store(dst, 0, src[0] + src[1]), dst[0]),
    [("src", const_pointer(double_t)), ("dst", pointer(double_t))],
)

in_buf = array.array("d", [1.25, 2.75])
out_buf = array.array("d", [0.0])
assert kernel(in_buf, out_buf) == 4.0
assert out_buf[0] == 4.0
```

---

## 2. Calling Python Callbacks from LLVM

You can invoke Python callables from compiled LLVM code in two ways:

### A. Dynamic Per-Call Closures (`func_type(return_type, param_types)`)

Declare a parameter with `func_type(ret, params)` and pass any Python callable (or closure!) at call time. Wrapping uses `ctypes.CFUNCTYPE` with **zero per-call JIT compilation overhead**. You can also pass or unify an internal `lamb` where a `func_type` is expected.

### B. Registered Named Callbacks (`Compiler.register_callback`)

Register a Python callable once on a `Compiler` instance via `compiler.register_callback(name, py_fn, return_type, param_types) -> extern`. The symbol is linked directly into ORC `LLJIT` via `import_symbol` and can be called from any expression compiled by that `Compiler`.

```python
from py_llvm_compile import Compiler, condition, func_type, int32_t, lamb, maybe, variable

compiler = Compiler()
x, cb = variable("x"), variable("cb")

# 1. Registered callback returning Maybe[int32_t] (None -> Nothing, int -> Just)
weights = {1: 10, 2: 25}
lookup_cb = compiler.register_callback(
    "lookup_weight", lambda k: weights.get(k), maybe(int32_t), [int32_t]
)
get_weight = compiler.compile_ordered(lookup_cb(x), [("x", int32_t)])
assert get_weight(2) == 25
assert get_weight(9) is None

# 2. Dynamic per-call closure via func_type
apply_cb = compiler.compile_ordered(
    cb(x) + cb(x + 1),
    [("x", int32_t), ("cb", func_type(int32_t, [int32_t]))],
)
bias = 100
assert apply_cb(5, lambda v: v + bias) == 211
```

### Preserving Tail-Call Optimization with Struct/Monad Callbacks

Callbacks returning or accepting structs/monads use portable out-pointer trampolines with entry-block `alloca` slots marked `captures(none)`. As a result, tail-recursive `fix` loops calling `StatusOr` or `Maybe` callbacks still optimize at `-O2` into flat native loops with $O(1)$ stack usage.

---

## 3. Two-Tier Error & Exception Propagation

Inside a `status_or(T)` Python callback:

1. **Normal return `val`**: Marshals `val` (including acquiring a `Py_buffer` if `T` is a pointer!) and returns `{ status = 0, value = val }`.
2. **Recoverable numeric error (`raise LLVMStatusError(code)`)**:
   - `code` must be a non-zero 32-bit signed integer.
   - Returns `{ status = code }` to LLVM **without** stashing a fatal Python exception.
   - LLVM code can inspect `code` and recover locally via `let((code, val), cb(x), ...)`, or propagate it upward via monadic `let` (raising `LLVMStatusError(code)` at the outer boundary).
3. **Unrecoverable Python exceptions (`MemoryError`, `ValueError`, `KeyboardInterrupt`, ...)**:
   - Stashes the exception on the active thread-local call frame and returns `{ status = -1 }` so monadic `let` aborts immediately.
   - At the outer Python call boundary, the stashed exception is **unconditionally re-raised** — even if the outer function returns `int32_t` or destructured `StatusOr` locally!
   - Non-monadic callbacks that raise inside a loop also short-circuit subsequent callback invocations on that call frame and re-raise once the JIT function returns.

```python
import pytest
from py_llvm_compile import (
    Compiler,
    LLVMStatusError,
    condition,
    func_type,
    int32_t,
    let,
    status_or,
    variable,
)

compiler = Compiler()
x, cb, code, val = variable("x"), variable("cb"), variable("code"), variable("val")

# Local recovery from LLVMStatusError inside a plain int32_t JIT function
run_with_fallback = compiler.compile_ordered(
    let((code, val), cb(x), condition(code == 0, val, -code)),
    [("x", int32_t), ("cb", func_type(status_or(int32_t), [int32_t]))],
)


def parse_positive(n: int) -> int:
    if n == 0:
        raise LLVMStatusError(7)  # recoverable status code
    if n < 0:
        raise ValueError("negative input forbidden")  # fatal Python exception
    return n * 10


assert run_with_fallback(3, parse_positive) == 30
assert run_with_fallback(0, parse_positive) == -7  # recovered in LLVM!
with pytest.raises(ValueError, match="negative input forbidden"):
    run_with_fallback(-5, parse_positive)  # original ValueError re-raised!
```

---

## 4. Buffer Lifetimes & Re-Entrancy Rules

- **Thread safety & re-entrancy**: Each Python→JIT call pushes an isolated thread-local `_CallFrame`, so multi-threaded calls and nested `JIT -> Python callback -> JIT` calls (including catching inner JIT exceptions inside a Python callback) are completely safe.
- **Call-scoped buffer pins**: When a callback returns a Buffer Protocol object (such as `np.empty(m, dtype=np.float64)`) for a `pointer(T)` / `status_or(pointer(T))` return type, its `Py_buffer` pin is held until the **enclosing JIT call returns**.
  - **Always retain a Python reference** to any newly allocated buffer that must outlive the JIT call (e.g. `holder.append(buf)` in the factory closure) and return count/status from the JIT function rather than returning a raw `ctypes` pointer to a transient callback allocation.
  - Callbacks returning pointers or `cstring` cannot be invoked directly from raw C outside an active JIT call frame.
