# `py_llvm_compile`

`py_llvm_compile` is an expression-oriented embedded DSL for defining, optimizing, and invoking native machine-code functions directly from Python using LLVM's ORC `LLJIT` engine (via `llvmlite`).

It requires **no external C compiler** and has **no runtime dependency on NumPy**, while interoperating zero-copy with `numpy.ndarray`, `array.array`, `bytes`, `bytearray`, `memoryview`, `ctypes`, C standard library symbols, and Python callbacks.

---

## Key Features

- **Symbolic Python AST & Static Type Deduction**: Build native functions with standard Python operators (`+`, `-`, `*`, `/`, `//`, `%`, `divmod`, `**`, bitwise ops, comparisons, `p[i]`), lazy `condition`, local `let` / `do` bindings, and automatic return-type deduction.
- **Isolated ORC `LLJIT` & Tail-Call Optimization**: Each `Compiler` instance owns an isolated ORC `LLJIT` context with `-O2` optimization, incremental cross-module linking, and tail-recursion elimination (`fix` / `function` compile into tight native loops).
- **Signed/Unsigned Integers & Pointer Mutability Safety**: Fixed-width signed (`int8_t`..`int64_t`) and unsigned (`uint8_t`..`uint64_t`) integers, distinct UTF-8 `cstring`, and compile-time mutability checking between `const_pointer(T)` (read-only OK, `store()` forbidden) and mutable `pointer(T)`.
- **Multi-Value Structs & Monadic Error Propagation**: Return and destructure tuples/structs portably across C-ABI, or propagate errors and optional values with `status_or(T)` (`ok` / `err` / `LLVMStatusError`) and `maybe(T)` (`just` / `nothing`) using monadic `let` / `do`.
- **Zero-Copy Buffer Protocol & Python Callbacks**: Pass C-contiguous buffers zero-copy with strict dtype, endianness, alignment, and writability checks; call Python closures (`func_type`) or registered callbacks (`Compiler.register_callback`) from JIT code with full Python exception propagation.
- **Reference AST Interpreter**: `evaluate(expr, env)` executes AST expressions in pure Python for rapid testing and equivalence checking against JIT-compiled code.

---

## Installation & Setup

Requirements: **Python 3.10+** (`llvmlite` bundles LLVM; no separate system LLVM installation is needed).

### Using `uv`

```bash
uv sync
.venv/bin/pytest -v
```

### Using `venv` + `pip`

```bash
python3 -m venv .venv
.venv/bin/pip install -e .
# Optional dev tools (pytest, ruff, numpy for buffer tests):
.venv/bin/pip install pytest ruff numpy
.venv/bin/pytest -v
```

---

## Quickstart

### 1. Expressions, Tail Recursion, and C `extern` Functions

```python
import math
from py_llvm_compile import Compiler, condition, double_t, extern, fix, int64_t, lamb, variable

compiler = Compiler(opt_level=2)

# Call C libm functions directly
x = variable("x")
cos = extern("cos", double_t, [double_t])
sin = extern("sin", double_t, [double_t])
norm_sq = compiler.compile_ordered(cos(x) ** 2 + sin(x) ** 2, [("x", double_t)])
assert math.isclose(norm_sq(1.234), 1.0)

# Tail-recursive factorial (optimized by LLVM -O2 into a native loop)
n, acc, loop = variable("n"), variable("acc"), variable("loop")
fact_loop = fix(
    loop,
    lamb(
        [n, acc],
        [int64_t, int64_t],
        condition(n > 1, loop(n - 1, acc * n), acc),
    ),
)
factorial = compiler.compile_ordered(fact_loop(n, 1), [("n", int64_t)])
assert factorial(20) == math.factorial(20)
```

### 2. Zero-Copy Buffer Kernels (`const_pointer`, `pointer`, and `store`)

Any C-contiguous Buffer Protocol exporter (`numpy.ndarray`, `array.array`, `bytes`, `bytearray`, `memoryview`) can be passed directly to `const_pointer(T)` or mutable `pointer(T)`:

```python
import numpy as np
from py_llvm_compile import (
    Compiler,
    condition,
    const_pointer,
    do,
    double_t,
    fix,
    int32_t,
    lamb,
    pointer,
    store,
    variable,
)

compiler = Compiler()
i, n, scale, src, dst, step = (
    variable("i"),
    variable("n"),
    variable("scale"),
    variable("src"),
    variable("dst"),
    variable("step"),
)

axpy = fix(
    step,
    lamb(
        [i, n, scale, src, dst],
        [int32_t, int32_t, double_t, const_pointer(double_t), pointer(double_t)],
        condition(
            i < n,
            do(
                store(dst, i, dst[i] + scale * src[i]),
                step(i + 1, n, scale, src, dst),
            ),
            0,
        ),
    ),
)

run_axpy = compiler.compile_ordered(
    axpy(0, n, scale, src, dst),
    [
        ("n", int32_t),
        ("scale", double_t),
        ("src", const_pointer(double_t)),
        ("dst", pointer(double_t)),
    ],
)

x_arr = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float64)
x_arr.flags.writeable = False  # read-only arrays work zero-copy with const_pointer!
y_arr = np.array([10.0, 20.0, 30.0, 40.0], dtype=np.float64)

run_axpy(len(x_arr), 2.5, x_arr, y_arr)
assert np.allclose(y_arr, [12.5, 25.0, 37.5, 50.0])
```

### 3. Monadic `StatusOr` & Dynamic NumPy Array Factory Callbacks

Combine monadic `do(...)` bindings with a `func_type` Python callback to allocate a NumPy array of runtime-computed size inside Python's GC and fill it in native code:

```python
import numpy as np
from py_llvm_compile import (
    Compiler,
    condition,
    const_pointer,
    do,
    double_t,
    fix,
    func_type,
    int32_t,
    lamb,
    ok,
    pointer,
    status_or,
    store,
    variable,
)

n, inp, alloc = variable("n"), variable("inp"), variable("alloc")
count_fn, fill_fn = variable("count_fn"), variable("fill_fn")
i, acc, out, j, m = variable("i"), variable("acc"), variable("out"), variable("j"), variable("m")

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

compiler = Compiler()
jit_filter = compiler.compile_ordered(
    do(
        (m, count_pos(0, 0, n, inp)),
        (out, alloc(m)),  # monadic bind: short-circuits if Python callback raises!
        fill_pos(out, 0, 0, n, inp),
        ok(m),
    ),
    [
        ("n", int32_t),
        ("inp", const_pointer(double_t)),
        ("alloc", func_type(status_or(pointer(double_t)), [int32_t])),
    ],
)


def filter_positives(arr: np.ndarray) -> np.ndarray:
    holder: list[np.ndarray] = []

    def make_out(size: int) -> np.ndarray:
        buf = np.empty(size, dtype=np.float64)
        holder.append(buf)
        return buf

    jit_filter(len(arr), arr, make_out)
    return holder[0]


data = np.array([-2.0, 3.5, 0.0, 7.25, -1.0], dtype=np.float64)
assert np.allclose(filter_positives(data), [3.5, 7.25])
```

---

## Documentation

- **[Language & Type System Guide](docs/language_guide.md)** — Expressions, operators, signed/unsigned types, pointers, `cstring`, functions, recursion, incremental linking, and IR inspection.
- **[Structs, Monads & Side Effects](docs/monads_and_effects.md)** — Multi-value `struct_val` returns, `let` / `do` bindings, `StatusOr` & `Maybe` monadic propagation, local error recovery, `store()`, and custom monad/type handlers.
- **[Zero-Copy Buffers & Python Callbacks](docs/buffers_and_callbacks.md)** — Buffer Protocol rules, `const_pointer` vs `pointer`, dynamic `func_type` closures, `Compiler.register_callback`, recoverable `LLVMStatusError` codes vs Python exceptions, and lifetime rules.
- **[API Reference](docs/api_reference.md)** — Complete reference of all exported types, AST constructors, monad helpers, and compiler classes.

---

## License

GNU General Public License v3.0 or later — see [LICENSE](LICENSE).
