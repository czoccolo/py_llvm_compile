# Language & Type System Guide

`py_llvm_compile` builds LLVM IR from symbolic Python expression trees. Because expressions are constructed via overloaded Python operators, native kernels look like ordinary mathematical Python expressions while compiling to statically typed machine code.

---

## 1. Expressions, Literals, and Operators

Symbolic variables are created with `variable(name=None)`. Python literals (`bool`, `int`, `float`, `str`, `bytes`) are wrapped automatically via `box(...)` (`const(...)`) whenever they interact with an `expression`.

### Supported Operators

| Category | Python Syntax | Semantics |
|---|---|---|
| Arithmetic | `a + b`, `a - b`, `a * b`, `-a`, `+a`, `abs(a)` | Signed/unsigned integer or floating-point arithmetic (`abs` on unsigned is identity). |
| True division & power | `a / b`, `a ** b` | Promotes operands to `double_t` (`fdiv` / `llvm.pow` intrinsic). |
| Floor division, modulo, `divmod` | `a // b`, `a % b`, `divmod(a, b)` | Python floor division towards $-\infty$ (`udiv`/`urem` for unsigned); `divmod` returns a 2-field `struct([T, T])`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `~a`, `a << b`, `a >> b` | Bitwise logic; `>>` emits arithmetic shift (`ashr`) for signed and logical shift (`lshr`) for unsigned. |
| Comparisons | `==`, `!=`, `<`, `<=`, `>`, `>=` | Signed (`icmp slt`), unsigned (`icmp ult`), or ordered float (`fcmp_ordered`) yielding `bool_t`. |
| Conditional | `condition(cond, on_true, on_false)` | Lazy branch (`cbranch` + `phi`); only the taken branch executes. |
| Indexing & pointer offset | `ptr[i]`, `ptr.displ(offset)` | Element load (`gep` + `load`) and pointer displacement (`gep`). |
| Local bindings | `let(target, rhs, body)`, `do(*steps)` | Local SSA binding, struct destructuring, or monadic bind (see [Structs, Monads & Side Effects](monads_and_effects.md)). |

> **Note on Python `and` / `or` / `if`:** Python's `and`, `or`, `not`, and `if` keywords eagerly coerce objects to `bool` at AST construction time. Always use `condition(cond, on_true, on_false)` for branching and `&` / `|` / `~` on `bool_t` comparisons (e.g. `(n > 0) & (i < n)`).

```python
from py_llvm_compile import Compiler, condition, evaluate, int32_t, uint32_t, variable

compiler = Compiler()
x, y = variable("x"), variable("y")

expr = condition(x > y, (x - y) * 2 + (x // (y + 1)), abs(y - x) + 1)
fn = compiler.compile_ordered(expr, [("x", int32_t), ("y", int32_t)])

for xv, yv in [(10, 3), (3, 10), (-4, 2)]:
    assert fn(xv, yv) == evaluate(expr, {"x": xv, "y": yv})

# Unsigned logical right shift vs signed arithmetic right shift
u = variable("u")
u_shr = compiler.compile_ordered(u >> uint32_t(1), [("u", uint32_t)])
assert u_shr(3_000_000_000) == 1_500_000_000
```

---

## 2. Type System & Promotion Rules

### Built-in Types

| AST Type | LLVM IR | Python / `ctypes` Boundary | Description |
|---|---|---|---|
| `bool_t` (`integer(1, signed=False)`) | `i1` | `bool` / `c_bool` | 1-bit boolean |
| `int8_t`, `int16_t`, `int32_t`, `int64_t` | `i8`, `i16`, `i32`, `i64` | `int` / `c_int8`..`c_int64` | Signed two's-complement integers |
| `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t` | `i8`, `i16`, `i32`, `i64` | `int` / `c_uint8`..`c_uint64` | Unsigned integers |
| `float_t`, `double_t` | `float`, `double` | `float` / `c_float`, `c_double` | IEEE-754 32-bit and 64-bit floats |
| `void_t` | `void` | `None` | Void return (`store`, void callbacks) |
| `cstring` | `i8*` | `str` / `bytes` (`c_char_p`) | NUL-terminated UTF-8 C string |
| `pointer(T)` | `T*` | `POINTER(c_T)` or writable buffer | Mutable raw pointer (allows `store`) |
| `const_pointer(T)` | `T*` | `POINTER(c_T)` or any buffer | Read-only raw pointer (forbids `store`) |
| `array(T, length)` | `[length x T]` | `c_T * length` | Fixed-size homogeneous array |
| `struct([T0, T1, ...])` | `{ T0, T1, ... }` | `tuple` or `ctypes.Structure` | Multi-value aggregate |
| `status_or(T)`, `maybe(T)` | Identified struct | Unwrapped `T` / `LLVMStatusError` / `None` | Pluggable monadic result types |
| `func_type(ret, params)` | Function pointer | Python callable / `CFUNCTYPE` | C-ABI callback pointer |

### Numeric & Pointer Promotion Rules

1. **Integer literals**: Fit in `int32_t` when in $[-2^{31}, 2^{31}-1]$, `int64_t` in $[-2^{63}, 2^{63}-1]$, and `uint64_t` in $[2^{63}, 2^{64}-1]$.
2. **`bool_t` + integer**: Promotes to the integer type (`zext`).
3. **Same-signedness integers**: Wider bit-width wins (`int8_t + int32_t -> int32_t`, `uint8_t + uint32_t -> uint32_t`).
4. **Mixed signed + unsigned**:
   - If the signed type is strictly wider (`uint8_t + int32_t`), promotes to the wider signed type (`int32_t`) via lossless zero-extension.
   - Otherwise (`uint32_t + int32_t`), promotes to the unsigned type (`uint32_t`), matching C's standard integer conversion while staying closed within 64-bit integers.
5. **Integer + floating-point**: Promotes to `double_t` (`sitofp` for signed, `uitofp` for unsigned).
6. **Pointer mutability covariance**: `pointer(T)` coerces implicitly to `const_pointer(T)` (and `condition(c, mut_ptr, ro_ptr)` unifies to `const_pointer(T)`). Coercing `const_pointer(T)` to mutable `pointer(T)` is a compile-time `TypeError`.
7. **`cstring` vs `pointer(int8_t)`**: `cstring` is distinct from binary `pointer(int8_t)`. Passing or returning `pointer(int8_t)` never invokes UTF-8 string decoding.

---

## 3. Compilation Modes & `Compiler` Isolation

Prefer instantiating `Compiler(opt_level=2)` so your symbols, callbacks, and type handlers live in an isolated ORC `LLJIT` instance (module-level shortcuts `llvm_compile`, `llvm_compile_ordered`, `llvm_compile_closed`, and `llvm_dump_module` delegate to a shared default `Compiler`).

- **`compiler.compile(expr, {"x": int32_t, ...})`** -> `CompiledFunction` called with keyword arguments: `fn(x=5)`.
- **`compiler.compile_ordered(expr, [("x", int32_t), ...])`** -> `CompiledOrderedFunction` called with positional arguments: `fn(5)`.
- **`compiler.compile_closed(expr, name="entry")`** -> zero-argument callable `fn()`.
- **`compiler.last_ir` / `compiler.dump_ir()`** -> inspect or print the optimized LLVM IR produced by the LLVM pass pipeline.

Compiled callables hold a strong reference to their ORC `ResourceTracker`, keeping native code alive even if the `Compiler` object is garbage-collected.

```python
from py_llvm_compile import Compiler, double_t, int32_t, variable

compiler = Compiler(opt_level=2)
a, b = variable("a"), variable("b")

fn_kw = compiler.compile(a * b + 1.0, {"a": int32_t, "b": double_t})
fn_pos = compiler.compile_ordered(a * b + 1.0, [("a", int32_t), ("b", double_t)])

assert fn_kw(a=4, b=2.5) == 11.0
assert fn_pos(4, 2.5) == 11.0
assert compiler.last_ir is not None
```

---

## 4. Functions, Recursion, and Incremental Linking

### Internal Lambdas (`lamb`) and `fix` Recursion

- `lamb(params, param_types, body)` emits an `internal` LLVM function.
- **No lexical closures over local variables**: Because lambdas compile to flat C/LLVM function pointers without hidden environment pointers, referencing an outer function parameter or `let`-bound local scalar inside `lamb` raises a compile-time `TypeError`. Referencing outer module-level functions (`lamb`, `fix`, `function`, `extern`, or a `let` variable bound directly to one) *is* allowed.
- `fix(rec_var, lamb(...))` binds `rec_var` recursively using iterative fixed-point return-type deduction. Put recursive calls in tail position so LLVM `-O2` turns recursion into a native loop.

### Named Exported Functions (`function`) & External Symbols (`extern`)

- `function(name, params, param_types, body)` compiles and exports `name` into the `Compiler`'s ORC `LLJIT` session. Later `compile*` calls on the same `Compiler` can call `name` across modules via `extern(name, return_type, param_types)`!
- `extern(name, return_type, param_types)` also resolves C symbols loaded in the current process (such as `cos`, `sin`, `strchr`).

```python
from py_llvm_compile import Compiler, cstring, extern, function, int32_t, variable

compiler = Compiler()
x = variable("x")

# Define and export 'square_plus_one' in module 0
sq1 = function("square_plus_one", [x], [int32_t], x * x + 1)
assert compiler.compile_ordered(sq1(x), [("x", int32_t)])(5) == 26

# Call 'square_plus_one' from a later compilation unit via extern
sq1_ext = extern("square_plus_one", int32_t, [int32_t])
caller = compiler.compile_ordered(sq1_ext(x) * 10, [("x", int32_t)])
assert caller(5) == 260

# Call libc strchr with cstring
s, ch = variable("s"), variable("ch")
strchr = extern("strchr", cstring, [cstring, int32_t])
find_char = compiler.compile_ordered(strchr(s, ch), [("s", cstring), ("ch", int32_t)])
assert find_char("hello world", ord("w")) == "world"
assert find_char("hello world", ord("z")) is None
```
