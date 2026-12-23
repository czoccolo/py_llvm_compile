# API Reference

All public symbols below are exported directly from `py_llvm_compile`.

---

## 1. Compiler & Runtime

### `Compiler(context: LLVMContext | None = None, opt_level: int = 2)`
Isolated LLVM ORC `LLJIT` compiler session.

- **`compile(expr, var_types: Mapping[str, ASTType]) -> CompiledFunction`**
  Compile `expr` into a callable invoked via keyword arguments (`fn(x=1, y=2)`).
- **`compile_ordered(expr, var_types: Sequence[tuple[str, ASTType]]) -> CompiledOrderedFunction`**
  Compile `expr` into a callable invoked via positional arguments (`fn(1, 2)`).
- **`compile_closed(expr, name: str = "fun_$") -> Callable[[], Any]`**
  Compile a zero-parameter expression into a zero-argument callable (`fn()`).
- **`register_callback(name: str, py_fn: Callable, return_type: ASTType, param_types: Sequence[ASTType]) -> extern`**
  Bind `py_fn` as a named symbol in ORC `LLJIT` and return an `extern` AST node to call it. Symbol names must be unique within a `Compiler`.
- **`register_type_handler(type_key: str, handler: Callable[[tuple[Any, ...]], Any]) -> None`**
  Override Python return marshaling for a specific `str(MonadType)` (e.g. `"StatusOr[uint32_t]"`), LLVM struct name, or monad family (`"StatusOr"`, `"Maybe"`).
- **`last_ir: str | None`** / **`dump_ir() -> None`**
  Inspect or print the optimized LLVM IR of the most recently linked module.

### Module-Level Convenience Functions
Delegate to a shared default `Compiler` instance:
- `llvm_compile(expr, var_types) -> CompiledFunction`
- `llvm_compile_ordered(expr, var_types) -> CompiledOrderedFunction`
- `llvm_compile_closed(expr, name="fun_$") -> Callable[[], Any]`
- `llvm_dump_module() -> None`

### `CompiledFunction` / `CompiledOrderedFunction`
Wrappers returned by `compile` / `compile_ordered`. Expose:
- `llvm_fun: llvmlite.ir.Function`
- `arg_t`, `return_t` (`llvmlite.ir.Type` metadata)
- `arg_ast_types: tuple[ASTType, ...]`, `return_ast_type: ASTType`

### `LLVMContext(opt_level: int = 2)`
Low-level ORC `LLJIT` manager backing `Compiler`. Multiple `Compiler` instances can share an `LLVMContext` if explicitly passed.

### `LLVMStatusError(code: int)`
`RuntimeError` subclass carrying a non-zero signed 32-bit `code` (`-(1 << 31) <= code < (1 << 31)`, `code != 0`).
- Raised at the Python boundary when a `StatusOr`-returning JIT function fails with `code`.
- Can be raised inside a Python `StatusOr` callback to return a recoverable numeric status `code` to LLVM without aborting with an unrecoverable Python exception.

---

## 2. Frontend Types (`ASTType`)

### Scalar & Void Types
- `bool_t`: 1-bit boolean (`integer(1, signed=False)`).
- `int8_t`, `int16_t`, `int32_t`, `int64_t`: Signed fixed-width integers (`integer(bits, signed=True)`).
- `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`: Unsigned fixed-width integers (`integer(bits, signed=False)`).
- `status_t`: Alias for `int32_t`.
- `float_t`, `double_t`: 32-bit and 64-bit IEEE-754 floats (`real(32)`, `real(64)`).
- `void_t`: Void type (`store` result and void function returns).

### Pointer, String, Aggregate, Function, and Monad Types
- `cstring`: NUL-terminated UTF-8 C string (`char*`). Marshals `str` / `bytes` / `None`.
- `pointer(pointee: ASTType, readonly: bool = False)`: Typed raw pointer `T*`. Accepts `ctypes` arrays/pointers, `None` (NULL), and C-contiguous Buffer Protocol objects (requires writable buffer when `readonly=False`).
- `const_pointer(pointee: ASTType) -> pointer`: Shorthand for `pointer(pointee, readonly=True)`. Accepts read-only buffers and forbids `store()` at compile time.
- `array(element: ASTType, length: int)`: Fixed-size array `T[length]`.
- `struct(field_types: Sequence[ASTType])`: Anonymous aggregate `{T0, T1, ...}`. Marshals as Python `tuple` or `ctypes.Structure`.
- `func_type(return_type: ASTType, param_types: Sequence[ASTType])`: First-class C-ABI / Python callback function pointer type.
- `status_or(value_type: ASTType = void_t)`: `StatusOr[T]` monad (`fields = [status_t, T]` or `[status_t]` for `void_t`).
- `maybe(value_type: ASTType = void_t)`: `Maybe[T]` monad (`fields = [bool_t, T]` or `[bool_t]` for `void_t`).

---

## 3. AST Expressions & Builders

- **`variable(name: str | None = None)`**: Symbolic variable (generates a unique name if omitted). `.name() -> str`.
- **`const(value: Any)`** / **`box(expr_or_value: Any) -> expression`**: Literal constant node / idempotent literal wrapper.
- **`condition(cond, on_true, on_false)`**: Lazy conditional branch expression.
- **`let(target, rhs, body)`**:
  - `target` is `variable` (bind scalar/struct or monadic unwrap `>>=`), `None` (discard `void_t` / monad payload), or `tuple[variable, ...]` (explicitly destructure struct or monad fields).
- **`do(*steps) -> expression`**: Desugars a sequence of `(target, rhs)` pairs and bare expressions into nested `let` nodes, ending with the final expression.
- **`store(ptr, index, value)`** (or `ptr.store(index, value)`): Store `value` into mutable `ptr[index]` (returns `void_t`).
- **`ptr.displ(offset)`**: Pointer arithmetic (`ptr + offset`).
- **`lamb(params: Sequence[variable], param_types: Sequence[ASTType], expr: expression)`**: Internal module-level function (does not capture outer local variables).
- **`fix(var: variable, lamb_expr: expression)`**: Recursive fixed-point combinator with automatic return-type deduction.
- **`function(name: str, params: Sequence[variable], param_types: Sequence[ASTType], expr: expression)`**: Named exported LLVM function (supports recursion and cross-unit linking).
- **`extern(name: str, return_type: ASTType, param_types: Sequence[ASTType])`**: External C symbol, previously exported `function`, or registered callback.
- **`intrinsic(name: str, *args)`** / **`intrinsics`**: Built-in type-overloaded math/FP intrinsics (`intrinsics.exp(x)`, `intrinsics.log(x)`, `intrinsics.maxnum(x, y)` / `fmax`, `intrinsics.minnum(x, y)` / `fmin`, `intrinsics.copysign(x, y)`, `intrinsics.isnan(x)`, `intrinsics.isinf(x)`). Overloaded over floating-point types (`float_t`, `double_t`, etc.) based on argument types; predicates return `bool_t`.
- **`struct_val(*elements)`**: Construct a plain `struct` value.
- **`expression`**, **`binop`**, **`unaryop`**, **`callexpr`**: Base AST expression class and operator/call node classes produced by overloaded Python operators.

### Monad Value Constructors & Extension Protocol
- **`ok(value: Any = None)`** / **`err(code: Any, value_type: ASTType | None = None)`**: Construct `StatusOr` values.
- **`just(value: Any = None)`** / **`nothing(value_type: ASTType | None = None)`**: Construct `Maybe` values.
- **`monad_ok(monad_family: str, value: Any = None)`** / **`monad_err(monad_family: str, code: Any = None, value_type: ASTType | None = None)`**: Generic constructors for custom registered monads.
- **`MonadType`**, **`MonadDescriptor`**, **`register_monad(descriptor: MonadDescriptor)`**: Protocol and global registry for defining custom monad families.

---

## 4. Reference Interpreter & Visitors

- **`evaluate(expr: expression, env: Mapping[str, Any], ops: dict[str, Callable] | None = None) -> Any`**:
  Evaluate `expr` in pure Python using variable bindings in `env`. External functions `extern("foo", ...)` look up `ops["$ext.foo"]`.
- **`ASTVisitor[T]`**, **`EvalVisitor`**, **`TypeVisitor[T]`**: Visitor base classes for custom AST and type traversals.
