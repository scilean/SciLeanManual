import VersoManual
import NumLean
import NumLeanAD
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Reading Error Messages" =>
%%%
tag := "errors"
%%%

This appendix is ordered by the message Lean prints. Each entry gives the message, what it means,
the fix, and the section of the manual that shows it. Messages are shortened: metavariable numbers
are written `?m`, and quotes inside a message are dropped. One representative of each group is
checked here; the other entries link to the chapter where the error is checked.

Many messages are generic Lean messages (`failed to synthesize`, `Application type mismatch`) with
a library-specific cause. The class or the types in the first lines usually identify the entry.

```lean -show
namespace ErrorsChapter
```

# Shapes and Literals
%%%
tag := "errors-shapes"
%%%

The scalar of a tensor literal comes from the expected type or the first entry. Integer entries
with neither give a tensor of natural numbers, which has no storage:

```lean +error (name := litNat)
#check ⊞[1, 2, 3]
```
```leanOutput litNat
failed to synthesize instance of type class
  HasDefaultFlatRepr ℕ ?m.11

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The fix is a float entry, `⊞[1.0, 2, 3]`, or a type ascription,
`(⊞[1, 2, 3] : Float64^[3])` ({ref "tensors-building"}[Building tensors]).

A shape is part of the type, so most shape errors are type or instance errors:

:::table +header
*
  * Message
  * Meaning and fix
  * Shown in
*
  * `ill-shaped Tensor literal: expected sub-shape [3], got [1]`
  * The rows of a nested literal differ in length.
  * {ref "tensors-building"}[Building tensors]
*
  * `Tensor literal shape mismatch: expected [2, 3], got [2, 2]`
  * The literal does not have the shape of the expected type.
  * {ref "tensors-building"}[Building tensors]
*
  * `HMul (Float64^[3]) (Float64^[3]) ?m`
  * There is no entry-wise `*` on tensors. Use `x.zipWith (fun a b => a * b) y`; the matrix product is `*ᵥ`.
  * {ref "arithmetic-entrywise"}[Entry-wise arithmetic]
*
  * `HAdd (Float64^[2, 3]) (Float64^[3]) ?m`, `OfScientific (Float64^[3])`
  * No broadcasting. Write the replication: a `map` for a scalar offset, `⊞ i j => A[i, j] + x[j]` for a row added to every row.
  * {ref "arithmetic-broadcasting"}[No broadcasting]
*
  * `VMul (Float64^[2, 3]) (Float64^[2, 3]) ?m`
  * The inner dimensions of `*ᵥ` differ.
  * {ref "arithmetic-products"}[Matrix products]
*
  * `Application type mismatch` … `Float64^[3]` … `expected to have type Float64^[2]`
  * A tensor of the wrong length passed to a function whose dimensions are variables.
  * {ref "arithmetic-generic-dims"}[Generic dimensions]
*
  * `Application type mismatch` … `expected to have type Float64^[?m + 1]` at `maxEntry`
  * `maxEntry` needs a nonempty vector. Take `Float64^[n + 1]`.
  * {ref "arithmetic-reductions"}[Reductions]
*
  * `Type mismatch` … `Float64^[m + n]` … `expected to have type Float64^[n + m]`
  * The sizes are equal only by a proof. Move the tensor with `reindex`, whose default tactic proves `m + n = n + m`.
  * {ref "index-types-dimensions"}[Dimension arithmetic]
*
  * `could not synthesize default value for parameter matching_size using tactics`
  * A `reshape` to a different number of entries.
  * {ref "index-types-reshape"}[Reshaping]
*
  * `unsolved goals` … `⊢ n = n / 2 * 2`
  * A size equation that is false for some `n`. State the size in the type, as `2 * k`.
  * {ref "index-types-dimensions"}[Dimension arithmetic]
*
  * `Could not synthesize a ToExpr, Repr, or ToString instance for type Float64^[UpperTriangularIndex 4]`
  * Printing needs a rectangular index type. Print `U.toArray` or `dense U`.
  * {ref "index-types-triangular"}[Triangular indices]
*
  * `Type mismatch ⊞[1.0, 0, 2]` … `Float^[3]` … `expected to have type Float64^⟦3⟧`
  * Small tensors have no literal. Convert: `Tensor.toSmallTensor (⊞[1.0, 0, 2] : Float64^[3])`.
  * {ref "small-tensors-building"}[Building small tensors]
*
  * `VMul (Float64^⟦3, 3⟧) (Float64^⟦3⟧) ?m`
  * Products of small tensors are methods, such as `M.matVecMul u`.
  * {ref "small-tensors-arithmetic"}[Small-tensor arithmetic]
*
  * `Application type mismatch` … `@Tensor (Float64^⟦3⟧) …` at `sum`, `map`, `mapSum`
  * The kernels take tensors of scalars only. Fold with a small-tensor accumulator.
  * {ref "small-tensors-many"}[Many small tensors]
*
  * `Invalid pattern: Expected a constructor or constant marked with [match_pattern]`
  * `A[i, j] := v` does not parse as an update. Write `A[(i, j)] := v`.
  * {ref "views-let-mut"}[let mut]
*
  * `Application type mismatch` … `expected to have type View Float64 (Fin 4) ?m`
  * `InjectiveView.set` takes a view. Pass the tensor as `u.asView`.
  * {ref "views-writing"}[Writing through views]
:::

# Bounds
%%%
tag := "errors-bounds"
%%%

A `Nat` or numeral index needs a proof that it is in bounds. With a variable index and no
hypothesis, there is none:

```lean +error (name := readNoBound)
def entry (n : Nat) (x : Float64^[n]) (i : Nat) :
    Float64 :=
  x[i]
```
```leanOutput readNoBound
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
n : ℕ
x : Float64^[n]
i : ℕ
⊢ i < n
```

The fixes are a hypothesis `h : i < n` in context, a branch on `i < n`, an index of type `Fin n`,
or `x[i]?` and `x[i]!` with a run-time check ({ref "tensors-reading"}[Reading entries]). The goal
after `⊢` says which bound is missing:

:::table +header
*
  * Message
  * Meaning and fix
  * Shown in
*
  * `failed to prove index is valid` … `⊢ (1, 3).1 < 2 ∧ (1, 3).2 < 3`
  * A numeral index out of range. It fails when the file is checked.
  * {ref "tensors-reading"}[Reading entries]
*
  * `failed to prove index is valid` … `TriangularIndex.Part.upper.Holds 0 (3, 1).1 (3, 1).2`
  * A read below the diagonal of an upper-triangular tensor.
  * {ref "index-types-triangular"}[Triangular indices]
*
  * `failed to prove index is valid` with an `Idx` index in context
  * `idx_bounds` could not prove a shifted read in range: the stencil reaches past the ghost cells. Widen the index type of the input.
  * {ref "index-types-integer"}[Integer indices]
*
  * `OfNat (Fin n) 1` at `x[i + 1]`
  * `Fin n` arithmetic wraps, and `1 : Fin n` needs `n ≠ 0`. `[NeZero n]` gives a periodic shift; a bounded shift is a `Nat` read with its hypothesis, or an `Idx` index.
  * {ref "index-types-dimensions"}[Dimension arithmetic]
*
  * `simp made no progress` at `x[lo:hi]&`
  * A slice with symbolic bounds needs `lo ≤ hi` and `hi ≤ n` in context.
  * {ref "views-slices"}[Slices]
*
  * `Application type mismatch` … `j < (0...n + 1).upper` … `expected to have type j < n`
  * The range of `for_all_fast (i : Fin n)` must end at `n`.
  * {ref "loops-ranges"}[Ranges]
*
  * `the range of the Idx64 loop must fit the width: add a hypothesis that bounds it`
  * Add `hn : n < 2^63`, or use `(i : Idx lo hi)`, which checks once at run time.
  * {ref "loops-ranges"}[Ranges]
*
  * `ForAllIn' (Std.Rco (ℕ × ℕ)) …`
  * `for_all_fast` has no product ranges. Use `for_all`, or the tuple range `0...h(n, m)`.
  * {ref "loops-fold"}[Folds]
*
  * `for_all does not support break`, `for_all is currently supported only in pure Id do-blocks`
  * Early exit and effects need Lean's `for`.
  * {ref "loops-two"}[Two loops]
*
  * `Inhabited (Ragged Float64 3 5)` at `get!`
  * `Ragged` has no default value. Keep the `Option` and map over it.
  * {ref "indirect-sparse-ragged"}[Ragged arrays]
:::

# Missing Instances
%%%
tag := "errors-instances"
%%%

Generic code that maps a kernel needs `TensorKernelOps`, which `RealModelOps` does not provide:

```lean +error (name := noKernel)
def scaleNo {R Rs : Type} [RealModelOps R Rs] {n : Nat}
    (c : R) (x : R^[n]) : R^[n] :=
  x.map fun v => c * v
```
```leanOutput noKernel
failed to synthesize instance of type class
  TensorKernelOps Rs R

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The fix is the second binder, `{R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R]`. The
binder is expected to be temporary ({ref "generic-code-kernels"}[Kernels need a second binder]).
Other missing instances mark something the library does not offer:

:::table +header
*
  * Message
  * Meaning and fix
  * Shown in
*
  * `Inner Float64 Float64`
  * A bare scalar cannot be a state that needs an inner product. Use `Float64^[1]`, or `Optim.minimize1D` for a minimum on an interval.
  * {ref "generic-code-states"}[States], {ref "conventions-states"}[Conventions]
*
  * `LawfulROps Float64`, `LawfulRealModelOps Float64`
  * Exact laws hold only at exact models. State the theorem at a lawful `R` and read it at ℝ; at `Float64` use the error bounds of `LawfulRoundingROps`.
  * {ref "finite-precision-allowed"}[Finite precision], {ref "reasoning-real-float"}[Reasoning at ℝ]
*
  * `ring_nf made no progress on the goal`
  * Mathlib does not see NumLean's classes. `open scoped NumLean.Bridge` with the lawful classes in context; never at `Float64`.
  * {ref "reasoning-real-bridge"}[The bridge]
*
  * `ElementaryFnAccuracy Float64`
  * The accuracy of `exp`, `log`, … is an assumption. Take `[ElementaryFnAccuracy Float64]` as a hypothesis.
  * {ref "finite-precision-elementary"}[Elementary functions]
*
  * `Norm (Float64^[3])`
  * `‖x‖` has values in ℝ. The computed norm is `RNorm.rnorm x`.
  * {ref "arithmetic-norms"}[Norms]
*
  * `HAdd (Float32^[2]) (Float64^[2]) ?m`
  * No promotion between element types. Convert entry by entry with `Float32.toFloat` or `Float.toFloat32`.
  * {ref "tensors-element-types"}[Element types]
*
  * `HAdd (DoubleDouble Float64) (DoubleDouble Float64) ?m`
  * `DoubleDouble` has no notation. Use `DoubleDouble.add`, `mul`, `mulF`.
  * {ref "scalars-double-double"}[Double-double numbers]
*
  * `ROps Complex64` at `map`
  * `map`, `zipWith`, `mapSum`, `mapMax` take real entries. Complex tensors have `cmap`, `czipWith`, ….
  * {ref "scalars-complex-floats"}[Complex floats]
*
  * `ROps K` under `[FieldOps K]`
  * Real functions need `[ROps R]`.
  * {ref "scalars-classes"}[Scalar classes]
*
  * `ComplexModelOps Float64 Float64 ?m`
  * A real scalar is not a complex model. Code generic in a complex `K` needs a second version over `[RealModelOps R Rs]`.
  * {ref "scalars-models"}[Scalar models]
*
  * `SmallTensorOps Complex64 ?m`
  * Complex scalars have no small tensors. Use `Complex64^[n]`.
  * {ref "small-tensors-type"}[Small tensors]
*
  * `ODE.ErrorNorm.Default Float64 (Complex64^[2])`
  * A complex state has no default error norm. Pass `ErrorNorm.normwise` after the method and the config.
  * {ref "ode-states-complex"}[Complex states]
*
  * `failed to compile definition, consider marking it as noncomputable` … `instRealModelOpsReal`
  * `ℝ` and `ℂ` are not computable. Evaluate at `Float64`; read the same code at ℝ in theorems.
  * {ref "scalars-exact"}[Exact scalars]
:::

# Rejected Maps
%%%
tag := "errors-compile-map"
%%%

`map`, `zipWith` and the complex `cmap` compile their lambda with the tactic `compile_map`, run as
the default value of the parameter `hk`. A term outside its fixed set gives two messages, the
generic one first:

```lean +error (name := mapIf)
def relu (v : Float64^[3]) : Float64^[3] :=
  v.map fun t => if t < 0 then 0 else t
```
```leanOutput mapIf
could not synthesize default value for parameter 'hk' using tactics
```
```leanOutput mapIf
compile_map: unsupported term
  if vars 0 < 0 then 0 else vars 0
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`.
```

The second message lists what is supported. The fixes: a supported form (here
`ROps.max t 0`), the body written out instead of a call to another function, or `⊞ i => …`, which
takes any body and compiles no kernel ({ref "arithmetic-map"}[Element-wise functions]). The complex
form, `compile_map: unsupported complex term`, rejects `RCOps.cexp` and the other complex functions
({ref "scalars-complex-floats"}[Complex floats]).

# Native Code
%%%
tag := "errors-native"
%%%

These errors appear when a computation runs, not when it is elaborated. Each is
`Could not find native implementation of external declaration '…'`, and the name in quotes tells
the case:

:::table +header
*
  * Declaration named
  * Meaning and fix
  * Shown in
*
  * A NumLean name, such as `NumLean.FastLiterals.floatOfScientificFast`
  * The file was checked with `lake env lean`, which loads no shared library. Use `lake lean`.
  * {ref "setup-lake-lean"}[Checking a file]
*
  * `M.f.map_1.m1.cert64`
  * `#eval` in the module that defines `f`, at a size where the compiled kernel of the map is used. The C exists only in the compiled module. Evaluate from an importing module or an executable, or use `mapSum`.
  * {ref "performance-maps"}[Maps]
*
  * `_eval.map_1.m1.cert64`
  * The same for a map written directly in `#eval`.
  * {ref "performance-maps"}[Maps]
*
  * `M.k.cert64`, for `@[kernel_extern] def k`
  * `#eval` of a compiled kernel in its own module. Launch it from a module that imports this one.
  * {ref "kernel-language-compiled"}[Compiled code]
:::

A kernel run by the interpreter of the kernel language (`ElemKernel.run`, or a compiled launch that
falls back) stops the program above `semanticsSmall` ($`2^{16}`) work items. The message goes to
standard error, and under `#eval` the `lean` process exits with code 1, so the module does not build.
At this pin `lake lean` shows no message, only the failed exit. The fix is compiled code
(`@[kernel_extern]` with `runHost`), or `NUMLEAN_ALLOW_SEMANTICS=1`, which lets the interpreter
run, slowly ({ref "kernel-language-compiled"}[Compiled code]).

# Derivatives
%%%
tag := "errors-ad"
%%%

```lean -show
section AD
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R
```

The engine has a rule per function. A user `def` has none until one is generated:

```lean
def sigmoid (x : R) : R :=
  1 / (1 + ROps.exp (-x))
```
```lean +error (name := noRule)
def sigmoidGradNo (x : R) : R :=
  ∇! (x' := x), sigmoid x'
```
```leanOutput noRule
failed to transform
  revFDeriv R fun x' => sigmoid x'
data_synth: no rule for @sigmoid among the rules of NumLeanAD.HasRevFDerivUpdate, in
  sigmoid x'
```

The fix is `@[autodiff x]` on `sigmoid` ({ref "own-functions"}[Your own functions]). A failed
derivative leaves `revFDeriv` in the term, and the `!` form then reports a second error:

```leanOutput noRule
assuming: the result depends on the assumptions
  (revFDeriv R (fun x' => sigmoid x') x).2 1
the instance subterm
  rclikeOfOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
```

It follows from the first and goes away with it. The `data_synth` messages name the rule that was
tried and why it failed:

:::table +header
*
  * Message
  * Meaning and fix
  * Shown in
*
  * `This expression uses notation that needs the default scalar`
  * Add `set_default_scalar R`.
  * {ref "derivatives-default-scalar"}[Default scalar]
*
  * `Unknown identifier x` in `∂ (x := a), x * x + …`
  * The body is parsed at the precedence of `*`. Parenthesize it.
  * {ref "derivatives-body"}[The body]
*
  * `∇: a derivative needs the scalar R to be a real field`
  * `R` has only its operations. Compute with `∇!`; for a statement add `[ToReal R] [LawfulRealModelOps R]`.
  * {ref "derivatives-generic"}[Generic code]
*
  * `no rule for @Tensor.mapSum among the rules of …` (also `sum`, `map`, `zipWith`, `RNorm.rnorm`)
  * Library operations without a rule. Rewrite with operations that have one, such as `dot`.
  * {ref "computing-derivatives-unknown"}[Unknown functions]
*
  * `no rule for @sigmoid among the rules of NumLeanAD.HasFwdFDeriv`
  * A hand-written reverse rule does not give forward mode. Write a `HasFwdFDeriv` rule too.
  * {ref "own-functions-by-hand"}[Rules by hand]
*
  * `premise hf on A'.transpose: no rule for @Tensor.transpose` (also `softmax`)
  * An inner function has no rule. For the transpose, `⊞ ((i, j) : Fin n × Fin n) => A'[(j, i)]`.
  * {ref "ad-limits-tensors"}[Tensors], {ref "ad-tensors-loops-missing"}[Missing rules]
*
  * `no rule for f.match_1`
  * A `match` in the body, even on a constant.
  * {ref "ad-limits-branches"}[Branches]
*
  * `ite.arg_te.HasRevFDerivUpdate_rule: the body does not match`
  * A branch on the variable itself. Decide outside the derivative and differentiate with the branch fixed.
  * {ref "ad-limits-branches"}[Branches]
*
  * `no rule for @List.foldl`
  * A `let` of a list, array or `Bool` that depends on the variable. Use a product or a tensor.
  * {ref "ad-limits-lets"}[Lets]
*
  * `no rule for @Tensor.ofVector`
  * A literal `⊞[…]` built from the variable. Use the Jacobian by finite differences.
  * {ref "root-finding-systems-ad"}[Systems]
*
  * `the side condition ∀ x, x.dot x ≠ 0 was not discharged`
  * Prove the condition as a lemma and pass `(disch := tac)`.
  * {ref "own-functions-side"}[Side conditions], {ref "ad-tensors-loops-side"}[Side conditions]
*
  * `the side condition LawfulTensorKernelOps Rs R was not discharged`
  * Add `[LawfulTensorKernelOps Rs R]` to the `assuming` list.
  * {ref "computing-derivatives-kernels"}[Kernels]
*
  * `assuming: the result depends on the assumptions`, alone
  * The derivative was not computed. Add `rewrite_by autodiff`.
  * {ref "computing-derivatives-assuming"}[assuming lawful]
*
  * `data_synth: failed to synthesize Semiring R`
  * A theorem about the derivative needs `letI := rclikeOfOps R`.
  * {ref "computing-derivatives-theorem"}[Program and theorem]
*
  * `data_synth: the synthesized function is not definitionally equal to the given one`
  * A checked rule must match the engine's form up to definitional equality, not as real functions.
  * {ref "own-functions-data-synth"}[Checking a rule]
*
  * `no rule of NumLeanAD.HasFwdFDeriv applies to (rosen.revDerivUpdate x').2 1 0`
  * No second derivatives. Differentiate the gradient by `FinDiff.Derivatives.jacobian`.
  * {ref "optimization-newton"}[Newton]
*
  * `autodiff: 5 named arguments; one to 4 are supported`
  * Group arguments in a pair.
  * {ref "ad-limits-opaque"}[Opaque functions], {ref "own-functions-command"}[The command]
*
  * `autodiff: the argument n of logistic is not an explicit binder`
  * Name only explicit arguments.
  * {ref "own-functions-command"}[The command]
*
  * `autodiff: the named argument p : Particle (R^[3]) R is not a module over the scalar R`
  * Structure arguments are not supported. Mark the function `@[ad_inline]`.
  * {ref "ad-structures-limits"}[Structure limits]
*
  * `(kernel) type checker does not support loose bound variables`
  * `@[autodiff]` on nested calls such as `sq (sq x)`. Name the inner call with a `let`.
  * {ref "ad-limits-opaque"}[Opaque functions]
*
  * `environment already contains _proof_7 from …`, on import
  * Two modules use the command `autodiff f in x`, whose auxiliary names are global. Use the attribute `@[autodiff x]`.
  * {ref "own-functions-command"}[The command]
*
  * `derive_ad_structure: … needs at least two fields`, `name the scalar, (scalar := R)`
  * One-field structures are rejected; with several parameters the scalar is named.
  * {ref "ad-structures-limits"}[Structure limits]
*
  * `Neg ℕ`, `HSMul Float64 NumLean.Float64 ?m` from `derive_ad_structure`
  * A field that is not a vector space, or a concrete scalar. Keep such data outside; derive the generic structure and use it at `Float64`.
  * {ref "ad-structures-limits"}[Structure limits]
*
  * `AddGroupOps (Particle (Float64^[3]) Float64)`
  * State classes are not derived. Write them by hand from the generated operations.
  * {ref "ad-structures-state"}[States]
:::

```lean -show
end AD
```

# Results Without an Error
%%%
tag := "errors-status"
%%%

SciLean's solvers report failure in `status`, never by an error or a panic. The other fields hold
the last point the method reached:

```lean
def noRoot : Roots.Result Float64 :=
  Roots.findZero (fun x => x * x + 1) 0 1
```
```lean (name := noRootEval)
#eval (noRoot.status, noRoot.x, noRoot.fx)
```
```leanOutput noRootEval
(SciLean.Roots.Status.noBracket, 0.000000, 1.000000)
```

`noRoot.x` is a finite number and not a root. Match on the status before reading the result
({ref "conventions-results"}[Options and outcomes]). Cases where the value looks valid:

:::table +header
*
  * Result
  * What it is
  * Shown in
*
  * `Roots.Status.noBracket`
  * No sign change; `x` is the first end of the interval.
  * {ref "conventions-results"}[Options and outcomes]
*
  * ODE result with `succeeded = false`
  * Out of steps; `x` is the state at the time reached, not at `t1`.
  * {ref "conventions-results"}[Options and outcomes]
*
  * `.converged`
  * The stopping test passed. It says nothing more than its docstring and theorem: a Newton step test can pass with a large residual.
  * {ref "conventions-specs-status"}[Status-conditional theorems]
*
  * `.success` of `ODE.solveFixed`
  * The run reached `t1` without `NaN`. The accuracy is not checked.
  * {ref "ode-methods-fixed"}[Fixed steps]
*
  * `LinearAlgebra.Status.breakdown` from `cg`
  * CG on a nonsymmetric operator. Use `gmres`.
  * {ref "linear-algebra-gmres"}[GMRES]
*
  * `LinearAlgebra.Status.maxIter` from `gmres`
  * A small `restart` can stagnate. Raise it.
  * {ref "linear-algebra-gmres"}[GMRES]
*
  * `LinearAlgebra.Status.maxIter` from the Schur iteration
  * The blocks need not have their final form; the eigenvalues are not final.
  * {ref "linear-algebra-schur"}[Schur]
:::

```lean -show
end ErrorsChapter
```
