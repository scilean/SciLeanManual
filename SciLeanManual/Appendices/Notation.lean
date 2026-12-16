import VersoManual
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean
open NumLeanAD

#doc (Manual) "Notation" =>
%%%
tag := "notation"
%%%

This appendix lists the notation the manual uses, with its meaning and the section that explains
it. Each form is written as in the chapters. `X` is an entry type, `R` a scalar, `I`, `J` and `K`
index types, `n` and `m` dimensions, `x`, `y` and `u` vectors, `A` and `B` matrices.

```lean -show
namespace NotationAppendix
```

# Tensor Types and Construction
%%%
tag := "notation-tensors"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `X^[I]`
  * `Tensor X I`: one `X` for every index of type `I`, in one packed buffer
  * {ref "tensors-type"}[Tensors]
*
  * `R^[n, m]`
  * `Tensor R (Fin n × Fin m)`; a numeral or a dimension stands for `Fin n`, commas build products
  * {ref "tensors-type"}[Tensors]
*
  * `X^[[I, J], K]`
  * `Tensor X ((I × J) × K)`; inner brackets group axes
  * {ref "index-types-products"}[Index types]
*
  * `X^[Idx lo hi]`, `X^[Idx64 lo hi]`
  * a tensor over the integers `lo ≤ i < hi`, read in `Int` or in `Int64`
  * {ref "index-types-integer"}[Index types]
*
  * `X^[J]^[I]`
  * `(X^[J])^[I]`, a tensor of tensors; the outer dimension is written last
  * {ref "tensors-nested"}[Tensors]
*
  * `R^⟦s⟧`, `R^⟦m, n⟧`
  * `SmallTensor R h(m, n)`: a tensor of literal shape, at `Float64` and `Float32` a structure with one field per entry
  * {ref "small-tensors-type"}[Small tensors]
*
  * `R^⟦3⟧^[n]`
  * a tensor of small tensors, stored in one buffer like `R^[3]^[n]`
  * {ref "small-tensors-many"}[Small tensors]
*
  * `⊞[1.0, 2, 3]`, `⊞[[1, 2], [3, 4]]`
  * a tensor literal; the shape comes from the brackets, the scalar from the expected type or the first entry
  * {ref "tensors-building"}[Tensors]
*
  * `⊞ i => body`, `⊞ (i : Fin n) (j : Fin m) => body`
  * {name}`Tensor.ofFn`: the tensor with entry `body` at `i`; several binders give the product index
  * {ref "tensors-building"}[Tensors]
*
  * `(⊞ i j => body : R^⟦m, n⟧)`
  * the same binder form at a small-tensor type; small tensors have no literal
  * {ref "small-tensors-building"}[Small tensors]
*
  * `(0 : R^[n])`, `(1 : R^[n])`
  * the tensors of all zeros and all ones; `1` is not the identity matrix
  * {ref "tensors-building"}[Tensors]
*
  * `h(2, 3)`, `h((2, 3), 4)`
  * a hierarchical tuple: a shape (`x.shape`, `x.reshape h(2, 3)`) or a multi-index; printed `h(2,3)`
  * {ref "index-types-reshape"}[Index types]
*
  * `ℝ^[n]`, `ℂ^[n]`
  * exact tensors, stored in an `Array`; not computable, used in statements
  * {ref "tensors-element-types"}[Tensors]
:::

The type notations unfold to {name}`Tensor` and {name}`SmallTensor`, and Lean prints them back in
the short form:

```lean (name := typeForms)
#check (Tensor Float64 ((Fin 2 × Fin 3) × Fin 4),
  SmallTensor Float64 h(3, 3))
```
```leanOutput typeForms
(Float64^[[2, 3], 4], Float64^⟦3, 3⟧) : Type × Type
```

# Indexing and Slicing
%%%
tag := "notation-indexing"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `x[i]`
  * entry `i`; an index of the tensor's own type needs no proof, a numeral or a `Nat` index needs the bound
  * {ref "tensors-reading"}[Tensors]
*
  * `A[i, j]`
  * the pair index `A[(i, j)]`
  * {ref "tensors-reading"}[Tensors]
*
  * `B[i][j]`
  * row `i` of a tensor of tensors (a copy), then its entry `j`
  * {ref "tensors-nested"}[Tensors]
*
  * `x[i]?`
  * the bound checked at run time; an `Option`
  * {ref "tensors-reading"}[Tensors]
*
  * `x[i]!`
  * the bound checked at run time; panics when it fails
  * {ref "tensors-reading"}[Tensors]
*
  * `x[i]'h`
  * core Lean: the bound given as the proof `h`
  * {ref "tensors-reading"}[Tensors]
*
  * `u[-1]`, `u[i + 2]`
  * a read of an `Idx` or `Idx64` tensor; the bounds are proved by `idx_bounds`
  * {ref "index-types-integer"}[Index types]
*
  * `A[1, :]&`
  * a slice: a {name}`Tensor.InjectiveView` of some entries, no copy; a fixed coordinate drops its axis
  * {ref "views-slices"}[Updates and views]
*
  * `A[2:5, :]&`, `A[1:, -2:]&`, `x[1:-1]&`
  * slice axes `lo:hi`, `lo:`, `:hi` (half-open, `-k` counts from the end) and `:` (the whole axis)
  * {ref "views-slices"}[Updates and views]
*
  * `x.set i v`
  * `x` with entry `i` replaced; in place when `x` is not shared
  * {ref "views-values"}[Updates and views]
*
  * `x[i] := v`
  * in a `do` block, `x := setElem x i v`; needs `let mut x`
  * {ref "views-let-mut"}[Updates and views]
*
  * `A[(i, j)] := v`
  * a matrix entry update; the comma form `A[i, j] := v` does not parse
  * {ref "views-let-mut"}[Updates and views]
:::

The comma form of a read is the pair index:

```lean (name := pairIndex)
#check fun (A : Float64^[2, 3]) (i : Fin 2) (j : Fin 3) =>
  A[i, j]
```
```leanOutput pairIndex
fun A i j => A[(i, j)] : Float64^[2, 3] → Fin 2 → Fin 3 → Float64
```

# Operations
%%%
tag := "notation-operations"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `x + y`, `x - y`, `-x`
  * entry by entry, on tensors of the same type; no broadcasting
  * {ref "arithmetic-entrywise"}[Arithmetic]
*
  * `c • x`
  * the scalar action; `c` has the entry type
  * {ref "arithmetic-entrywise"}[Arithmetic]
*
  * `x * y`
  * not defined on tensors; the entry-wise product is `x.zipWith (fun a b => a * b) y`
  * {ref "arithmetic-entrywise"}[Arithmetic]
*
  * `A *ᵥ x`, `x *ᵥ A`, `A *ᵥ B`
  * the matrix–vector, vector–matrix and matrix–matrix products; scoped in `NumLean`
  * {ref "arithmetic-products"}[Arithmetic]
*
  * `A *ᵥ 1`, `1 *ᵥ A`
  * the row sums and the column sums
  * {ref "arithmetic-broadcasting"}[Arithmetic]
*
  * `(A[0:2, 1:3]&).toView *ᵥ x`
  * a product that reads a slice without copying it
  * {ref "views-writing"}[Updates and views]
*
  * `A[1, :]& + u`, `c • A[0:2, :]&`
  * arithmetic written through an injective view into the sliced tensor
  * {ref "views-writing"}[Updates and views]
*
  * `x.dot y`, `inner R x y`
  * the inner product; the prose writes it `⟪x, y⟫`, which is not notation in code
  * {ref "arithmetic-reductions"}[Arithmetic]
*
  * `‖x‖₂`, `‖x‖₂²`
  * the Euclidean norm and its square (`RNorm.rnorm x`, `RNorm.rnormSq x`), values of the scalar; `‖x‖` exists at `ℝ` only
  * {ref "arithmetic-norms"}[Arithmetic]
*
  * `M.matVecMul u`, `M.matMul N`
  * the small-tensor products; `*ᵥ` does not apply to small tensors
  * {ref "small-tensors-arithmetic"}[Small tensors]
:::

# Loops and Ranges
%%%
tag := "notation-loops"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `lo...hi`
  * the range `lo ≤ i < hi`, a `Std.Rco`, in increasing order; counters `Nat`, `Int`, `UInt64`, `USize`, `Int64`, `Int32`
  * {ref "loops-ranges"}[Loops]
*
  * `for_all i in lo...hi do`
  * a loop in a pure `Id` block, elaborated to {name}`NumLean.Fold.fold`; no `break`, no `return`
  * {ref "loops-two"}[Loops]
*
  * `for_all_fast i in lo...hi do`
  * the same loop compiled as a counter loop, elaborated to {name}`NumLean.ForAllIn'.forAllIn'`; the loop NumLeanAD differentiates
  * {ref "loops-fast"}[Loops]
*
  * `for_all_fast (i : Fin n) in lo...n do`
  * the index handed out as a `Fin n`; the upper bound must be `n`
  * {ref "loops-ranges"}[Loops]
*
  * `for_all_fast (i : Idx64 lo hi) in lo...hi do`
  * an `Int64` counter for stencils; also `Idx32`, and `Idx` with a run-time check
  * {ref "loops-ranges"}[Loops]
*
  * `for_all h(i, j) in 0...h(n, m) do`
  * a range of hierarchical tuples, row-major, first index outer
  * {ref "loops-ranges"}[Loops]
*
  * `for_all ij in (lo₁, lo₂)...(hi₁, hi₂) do`
  * a product range, row-major; `for_all` only
  * {ref "loops-fold"}[Loops]
*
  * `for h : i in [0:n] do`
  * core Lean's loop; allows `break` and effects, and `h` gives the bound `i < n`
  * {ref "views-let-mut"}[Updates and views]
:::

# Kernels
%%%
tag := "notation-kernels"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `kernel% (a : real) [x, y] => body`
  * a per-element kernel, a {name}`NumLean.KernelLang.ElemKernel`; scalar parameters in parentheses, buffers in brackets
  * {ref "kernel-language-elem"}[The kernel language]
*
  * `x[gid]`
  * the entry of buffer `x` at the position of the work item
  * {ref "kernel-language-elem"}[The kernel language]
*
  * `real`, `int`, `bool`, `real[d]`
  * kernel types; a `real[d]` value is a `SmallTensor R h(d)` in the model
  * {ref "kernel-language-fn"}[The kernel language]
*
  * `k.run (a, ()) (↑x, ↑y, ()) (Fin n)`
  * launches `k` with one work item per index; parameters and buffers are tuples ending in `()`
  * {ref "kernel-language-launch"}[The kernel language]
*
  * `kernel_fn f (v : real[d]) : real where spec := … impl := … correct := …`
  * a function that kernels call, with its specification and the proof that the body computes it
  * {ref "kernel-language-fn"}[The kernel language]
:::

# Derivatives
%%%
tag := "notation-derivatives"
%%%

The body after the comma of every form is parsed at the precedence of `*`. A body with `+` or `-`
goes in parentheses ({ref "derivatives-body"}[The body]).

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `set_default_scalar R`
  * fixes the scalar of `∂`, `∂>`, `<∂` and `∇` for the section or file
  * {ref "derivatives-default-scalar"}[Derivatives]
*
  * `∂ f`, `∂ x, f x`, `∂ (x := a), f x`
  * the derivative: Mathlib's `deriv` at a scalar variable, `fderiv` otherwise
  * {ref "derivatives-deriv"}[Derivatives]
*
  * `∂ (x := a; dx), f x`
  * the directional derivative `f'(a) dx`
  * {ref "derivatives-deriv"}[Derivatives]
*
  * `∂ (x := a) (y := b), (f x y)`
  * the derivative in the pair `(x, y)` at `(a, b)`
  * {ref "derivatives-several"}[Derivatives]
*
  * `∂> f`, `∂> (x := a; dx), f x`
  * forward mode, {name}`NumLeanAD.fwdFDeriv`: the value and the directional derivative
  * {ref "derivatives-forward"}[Derivatives]
*
  * `<∂ f`, `<∂ (x := a), f x`
  * reverse mode, {name}`NumLeanAD.revFDeriv`: the value and the pullback
  * {ref "derivatives-reverse"}[Derivatives]
*
  * `∇ f`, `∇ (x := a), f x`
  * the gradient, the pullback applied to `1`
  * {ref "derivatives-gradient"}[Derivatives]
*
  * `∂!`, `∂>!`, `<∂!`, `∇!`
  * the computing forms: the plain form followed by `rewrite_by autodiff`; the result is a program
  * {ref "computing-derivatives-forms"}[Computing derivatives]
*
  * `t rewrite_by autodiff`, `conv => lhs; autodiff`
  * the conv tactic `autodiff` applied to a term, or to one side of a goal
  * {ref "computing-derivatives-autodiff"}[Computing derivatives]
*
  * `assuming lawful R in t`
  * elaborates `t` with `R` assumed a model of `ℝ`, then checks that the assumptions are gone; the `!` forms do this at a generic `R`
  * {ref "computing-derivatives-assuming"}[Computing derivatives]
*
  * `@[autodiff x]`, `autodiff f in x`
  * make `f` a primitive of the engine in the argument `x`; the manual uses the attribute
  * {ref "own-functions-command"}[Your own functions]
*
  * `@[ad_inline]`
  * the engine unfolds the definition instead
  * {ref "own-functions-ad-inline"}[Your own functions]
*
  * `derive_ad_structure S`, `derive_ad_structure S (scalar := R)`
  * makes a structure a variable and a value of the derivative forms
  * {ref "ad-structures-derive"}[Structures]
:::

At `ℝ` the plain forms are terms about Mathlib's derivative:

```lean -show
section Derivatives
set_default_scalar ℝ
variable (g : ℝ → ℝ) (a da : ℝ)
```
```lean (name := derivForms)
#check (∂> (x := a; da), g x, <∂ (x := a), g x,
  ∇ (x := a), g x)
```
```leanOutput derivForms
(fwdFDeriv ℝ (fun x => g x) a da, revFDeriv ℝ (fun x => g x) a,
  (revFDeriv ℝ (fun x => g x) a).2 1) : (ℝ × ℝ) × (ℝ × (ℝ → ℝ)) × ℝ
```
```lean -show
end Derivatives
```

# Scopes
%%%
tag := "notation-scopes"
%%%

:::table +header
*
  * Notation
  * Meaning
  * Explained in
*
  * `open NumLean`
  * makes the scoped notation `*ᵥ` available, and the short names `Tensor`, `Float64`, …
  * {ref "arithmetic-products"}[Arithmetic]
*
  * `open scoped NumLean.Bridge`, `open scoped NumLean.Bridge in`
  * Mathlib's `CommRing`, `Field`, `NormedField` and `Module` on a lawful generic scalar, for a section or for one declaration; never at `Float64`
  * {ref "reasoning-real-bridge"}[Reasoning at ℝ]
:::

```lean -show
end NotationAppendix
```
