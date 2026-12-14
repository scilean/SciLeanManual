import VersoManual
import NumLean
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD

#doc (Manual) "Tensors, Loops and Side Conditions" =>
%%%
tag := "ad-tensors-loops"
%%%

NumLeanAD differentiates a tensor program operation by operation. Each operation needs a rule,
and some rules hold only under a condition on the data. This chapter lists the tensor operations
that have rules and the ones that do not, shows how a `for_all_fast` loop is differentiated, and
explains the side conditions of division, `log` and `sqrt`. It ends with the gradient of a small
loss written with loops, checked at `Float64`.

The `!` forms and `assuming lawful` are those of
{ref "computing-derivatives"}[Computing derivatives]. All programs here are generic in the scalar.

```lean -show
namespace TensorsLoopsChapter
```

# Tensor Operations with Rules
%%%
tag := "ad-tensors-loops-rules"
%%%

These operations on `R^[I]` have derivative rules, in forward and reverse mode:

:::table +header
*
  * Operation
  * Gradient or pullback
*
  * `x + y`, `x - y`, `-x`
  * the generic rules of a vector space
*
  * `c • x`, with `c` or `x` or both varying
  * `dy ↦ (x.dot dy, c • dy)`
*
  * `Axpy.axpy a x y`
  * as `a • x + y`
*
  * `x.dot y`
  * `dz ↦ (dz • y, dz • x)`
*
  * `A *ᵥ x` (matrix–vector)
  * `dy ↦ (outer product, dy *ᵥ A)`
*
  * `x *ᵥ A` (vector–matrix)
  * `dy ↦ (A *ᵥ dy, outer product)`
*
  * `A *ᵥ B` (matrix–matrix)
  * products with the transposes
*
  * `x[i]`
  * the one-hot tensor at `i`
*
  * `x.set i v`
  * `dz ↦ (dz.set i 0, dz[i])`
*
  * `⊞ i => f i`
  * one entry's pullback per index
*
  * `Tensor.replicate v`
  * the sum of the entries
*
  * `x.reshape s`, `x.reindex h`
  * the inverse reshape
*
  * `x.sumExp`, `x.logSumExp`
  * `exp` of the entries, `softmax`
:::

The scalar operations under `⊞` and around the tensor operations have rules too: `+`, `-`, `*`,
`/`, `⁻¹`, `^ n`, `ROps.exp`, `ROps.log`, `ROps.sqrt`, `ROps.sin`, `ROps.cos` and `ROps.tanh`.
Reads and writes take any index type.

`sumExp` and `logSumExp` map kernels, so code that uses them takes the binder
`[TensorKernelOps Rs R]` ({ref "computing-derivatives-kernels"}[With TensorKernelOps]).
The other operations need only `[RealModelOps R Rs]`:

```lean
section Rules
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R
```

The pullback of a matrix product forms the transposes it needs as `⊞` tensors. For
`f(A) = ⟨A B, C⟩` the gradient is `C Bᵀ`:

```lean
def gradMatMul {n m k : Nat} (A : R^[n, m]) (B : R^[m, k])
    (C : R^[n, k]) : R^[n, m] :=
  ∇! (A' := A), (A' *ᵥ B).dot C
```
```lean (name := printMatMul)
#print gradMatMul
```
```leanOutput printMatMul
def TensorsLoopsChapter.gradMatMul : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m k : ℕ} → R^[n, m] → R^[m, k] → R^[n, k] → R^[n, m] :=
fun {R Rs} [RealModelOps R Rs] {n m k} A B C =>
  have dy := C;
  have dA := dy *ᵥ ⊞ lj => B[(lj.2, lj.1)];
  dA
```

A tensor built with `⊞` is differentiated entry by entry. The pullback is a loop over the
indices that adds each entry's cotangent into the result in place:

```lean
def gradSinSum {n : Nat} (x : R^[n]) : R^[n] :=
  ∇! (x' := x),
    let y := ⊞ (i : Fin n) => ROps.sin x'[i]
    y.dot (Tensor.replicate 1)
```
```lean (name := printSinSum)
#print gradSinSum
```
```leanOutput printSinSum
def TensorsLoopsChapter.gradSinSum : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have y₁ := Tensor.replicate 1;
  have dy := y₁;
  have dx :=
    Fin.foldl n
      (fun dx i =>
        have y₁ := x[i];
        have dyi := dy[i];
        have dy := dyi * ROps.cos y₁;
        have dx := dx.set i (dx[i] + dy);
        dx)
      0;
  dx
```

The loop is sequential. The pullback of a `⊞` is not a kernel, whatever the forward map was.

```lean -show
end Rules
```

# Operations Without Rules
%%%
tag := "ad-tensors-loops-missing"
%%%

These tensor operations have no rule: `sum`, `mapSum`, `map`, `zipWith`, `RNorm.rnorm`,
`softmax`, and `maxEntry`, `minEntry`, `mapMax`. A function that calls one of them is not
differentiated, and the error names the operation
({ref "computing-derivatives-unknown"}[Functions the engine does not know]). For `softmax`:

```lean
section Missing
variable {R Rs : Type} [RealModelOps R Rs]
  [TensorKernelOps Rs R]
set_default_scalar R
```
```lean +error (name := noSoftmax)
def gradSoftmax {n : Nat} (x y : R^[n + 1]) : R^[n + 1] :=
  ∇! (x' := x), x'.softmax.dot y
```
```leanOutput noSoftmax
failed to transform
  revFDeriv R fun x' => x'.softmax.dot y
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x'.softmax.dot y
  NumLeanAD.Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule: premise hf on x'.softmax: no rule for @Tensor.softmax
```
```leanOutput noSoftmax
assuming: the result depends on the assumptions
  (revFDeriv R (fun x' => x'.softmax.dot y) x).2 1
the instance subterm
  rclikeOfOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
```

`maxEntry` and `minEntry` are not differentiable where two entries tie. The others are smooth,
and each has a rewrite into operations that have rules:

:::table +header
*
  * Without a rule
  * Rewrite
*
  * `x.sum`
  * `x.dot (Tensor.replicate 1)`
*
  * `x.map f`
  * `⊞ i => f x[i]`
*
  * `x.zipWith f y`
  * `⊞ i => f x[i] y[i]`
*
  * `x.mapSum f`
  * `(⊞ i => f x[i]).dot (Tensor.replicate 1)`
*
  * `RNorm.rnorm x`
  * `ROps.sqrt (x.dot x)`, with a side condition ({ref "ad-tensors-loops-side"}[below])
*
  * `x.softmax`
  * `let l := x.logSumExp; ⊞ i => ROps.exp (x[i] - l)`
:::

The `⊞` forms run element by element, with no compiled kernel
({ref "performance"}[Performance]).

The `let` in the `softmax` rewrite matters. Bound once, `logSumExp` is computed once, and its
pullback is one `softmax` after the loop:

```lean
def gradSoftmax' {n : Nat} (x y : R^[n + 1]) : R^[n + 1] :=
  ∇! (x' := x),
    let l := x'.logSumExp
    (⊞ (i : Fin (n + 1)) => ROps.exp (x'[i] - l)).dot y
```
```lean (name := printSoftmax)
#print gradSoftmax'
```
```leanOutput printSoftmax
def TensorsLoopsChapter.gradSoftmax' : {R Rs : Type} →
  [inst : RealModelOps R Rs] → [TensorKernelOps Rs R] → {n : ℕ} → R^[n + 1] → R^[n + 1] → R^[n + 1] :=
fun {R Rs} [RealModelOps R Rs] [TensorKernelOps Rs R] {n} x y =>
  have y₁ := x.logSumExp;
  have dy := y;
  have dx :=
    Fin.foldl (n + 1)
      (fun dx i =>
        have x₁ := x[i];
        have y₁ := x₁ - y₁;
        have y := ROps.exp y₁;
        have dyi := dy[i];
        have dy := dyi * y;
        have dx₁ := dx.1;
        have dx := dx.2;
        have dx₂ := dx.set i (dx[i] + dy);
        have dx := -dy;
        have dx₁ := dx₁ + dx;
        (dx₁, dx₂))
      (0, 0);
  have dy := dx.1;
  have dc := dx.2;
  have dx := dy • x.softmax;
  have dx := dc + dx;
  dx
```

Written inline, `x'.logSumExp` inside the `⊞` is a term of every entry, and the pullback computes
it, and a `softmax`, once per index: quadratic work for a linear function.

With `y` the first unit vector the result is the first row of the Jacobian of `softmax`,
`s₀ (e₀ - s)` with `s = softmax x`:

```lean -show
end Missing
```
```lean (name := evalSoftmax)
#eval
  let x : Float64^[3] := ⊞[0.5, -1.0, 2.0]
  let e₀ : Float64^[3] := ⊞[1.0, 0, 0]
  let s := x.softmax
  (gradSoftmax' x e₀, s[0] • (e₀ - s))
```
```leanOutput evalSoftmax
([0.144564,-0.006856,-0.137708], [0.144564,-0.006856,-0.137708])
```

# Loops
%%%
tag := "ad-tensors-loops-loops"
%%%

A `for_all_fast` loop is differentiated when its range is a counter range, it has one or two
mutable variables, and it is `for_all_fast`, not `for_all` ({ref "loops-fast"}[What for_all_fast
guarantees]). `autodiff` first rewrites the loop to {name}`NumLeanAD.forAllInAcc`, the same loop
with the state as the first argument of the body, which is the form the rules are stated on.

A sum of squares as a loop:

```lean
section Loops
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def gradSumSq {n : Nat} (x : R^[n]) : R^[n] :=
  ∇! (x' := x), Id.run do
    let mut s : R := 0
    for_all_fast (i : Fin n) in 0...n do
      s := s + x'[i] * x'[i]
    return s
```
```lean (name := printSumSq)
#print gradSumSq
```
```leanOutput printSumSq
def TensorsLoopsChapter.gradSumSq : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have x :=
    forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
      have a := adf.1;
      have df := adf.2;
      have i := ⟨i, ⋯⟩;
      have x₁ := x[i];
      have y₁ := x₁ * x₁;
      have y₁ := a + y₁;
      (y₁, fun da dx =>
        have dx₂ := da;
        have dy₁ := x₁ * da;
        have dy₂ := x₁ * da;
        have dx₁₁ := dx.1;
        have dx := dx.2;
        have dx₁₂ := dx.set i (dx[i] + dy₁);
        have dx₁₂ := dx₁₂.set i (dx₁₂[i] + dy₂);
        have x := df dx₂ (dx₁₁, dx₁₂);
        have da := x.1;
        have dx := x.2;
        (da, dx));
  have df := x.2;
  have x := df 1 (0, 0);
  have dx := x.2;
  have dy' := dx.2;
  dy'
```

The program runs the loop forward once. Its state is the running sum `a` and a closure `df`. Each
pass computes its value and wraps `df` in a closure that pulls back this pass, then calls `df`
for the passes before it. Calling the last closure with the seed `1` runs the passes in reverse.
Each closure keeps the values its pass read (here `x₁`), so memory grows with the number of
passes, as for any reverse mode ({ref "derivatives-forward-or-reverse"}[Forward or reverse]).

Forward mode needs no closures. The state is the value and the tangent, side by side:

```lean
def jvpSumSq {n : Nat} (x dx : R^[n]) : R × R :=
  ∂>! (x' := x; dx), Id.run do
    let mut s : R := 0
    for_all_fast (i : Fin n) in 0...n do
      s := s + x'[i] * x'[i]
    return s
```
```lean (name := printJvpSumSq)
#print jvpSumSq
```
```leanOutput printJvpSumSq
def TensorsLoopsChapter.jvpSumSq : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R × R :=
fun {R Rs} [RealModelOps R Rs] {n} x dx =>
  have x :=
    forAllInAcc (0...n) (0, 0) fun ada i h =>
      have a := ada.1;
      have da := ada.2;
      have x₁ := x[⟨i, ⋯⟩];
      have x₂ := dx[⟨i, ⋯⟩];
      have y₁ := x₁ * x₁;
      have y₂ := x₁ * x₂ + x₁ * x₂;
      have y₁ := a + y₁;
      have y₂ := da + y₂;
      (y₁, y₂);
  have a := x.1;
  have da := x.2;
  (a, da)
```

A loop with three mutable variables stops with `no rule for ForAllIn'.forAllIn'`. Two of them go
into one variable of a product type. `∑ xᵢ + ∏ xᵢ + ∑ xᵢ²`, with the product and the sum of squares
packed in `pq`:

```lean
def gradThree {n : Nat} (x : R^[n]) : R^[n] :=
  ∇! (x' := x), Id.run do
    let mut s : R := 0
    let mut pq : R × R := (1, 0)
    for_all_fast (i : Fin n) in 0...n do
      s := s + x'[i]
      pq := (pq.1 * x'[i], pq.2 + x'[i] * x'[i])
    return s + pq.1 + pq.2
```

A `for_all` loop is `Fold.fold`, which has no rule; write it as `for_all_fast`.

```lean -show
end Loops
```

The checks below use central differences, as in
{ref "computing-derivatives-jvp-vjp"}[Forward and reverse programs]:

```lean
def centralDiff {n : Nat} (f : Float64^[n] → Float64)
    (x : Float64^[n]) (h : Float64) : Float64^[n] :=
  ⊞ (i : Fin n) =>
    let e : Float64^[n] :=
      ⊞ (j : Fin n) => if j = i then h else 0
    (f (x + e) - f (x - e)) / (2 * h)

def three {n : Nat} (x : Float64^[n]) : Float64 := Id.run do
  let mut s := 0
  let mut p := 1
  let mut q := 0
  for_all_fast (i : Fin n) in 0...n do
    s := s + x[i]
    p := p * x[i]
    q := q + x[i] * x[i]
  return s + p + q

def x₄ : Float64^[4] := ⊞[0.5, -1.5, 2.0, 0.25]
```

The gradient of `∑ xᵢ + ∏ xᵢ + ∑ xᵢ²` is `1 + ∏_{j ≠ i} xⱼ + 2 xᵢ`; at `x₄` the product is
`-0.375`:

```lean (name := evalThree)
#eval (gradThree x₄, centralDiff three x₄ 1e-6)
```
```leanOutput evalThree
([1.250000,-1.750000,4.812500,0.000000], [1.250000,-1.750000,4.812500,0.000000])
```

# Side Conditions
%%%
tag := "ad-tensors-loops-side"
%%%

Four rules hold only where a value is nonzero: `f x / g x` and `(g x)⁻¹` need `g x ≠ 0`,
`ROps.log (g x)` and `ROps.sqrt (g x)` need `g x ≠ 0`. The condition is stated for every point,
`∀ x, g x ≠ 0`. NumLeanAD has no derivative restricted to a domain.

Division by a value that does not depend on the variable has no condition:

```lean
section Side
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def dDivConst (x y : R) : R :=
  ∂! (x' := x), x' / y
```
```lean (name := printDivConst)
#print dDivConst
```
```leanOutput printDivConst
def TensorsLoopsChapter.dDivConst : {R Rs : Type} → [RealModelOps R Rs] → R → R → R :=
fun {R Rs} [RealModelOps R Rs] x y =>
  have y₂ := 1 / y;
  y₂
```

## How Conditions Are Discharged

`autodiff`, and so every `!` form, tries each condition in order: a hypothesis in the context,
facts about numerals, `decide` on a closed condition, and last `scalar_ne_zero`. That tactic
reads the scalar through `toReal`, pushes `toReal` through `+`, `-`, `*`, `/`, `exp` and `sumExp`,
and calls Mathlib's `positivity`. The softplus `log (1 + eˣ)` goes through, and its derivative is
the logistic function `eˣ / (1 + eˣ)`:

```lean
def dSoftplus (x : R) : R :=
  ∂! (x' := x), ROps.log (1 + ROps.exp x')
```
```lean (name := printSoftplus)
#print dSoftplus
```
```leanOutput printSoftplus
def TensorsLoopsChapter.dSoftplus : {R Rs : Type} → [RealModelOps R Rs] → R → R :=
fun {R Rs} [RealModelOps R Rs] x =>
  have y := ROps.exp x;
  have y₂ := y;
  have y₁ := 1 + y;
  have y₂ := y₂ * y₁⁻¹;
  y₂
```

## When a Condition Fails

A condition that no stage proves stops the rule. The error names the condition and the rule:

```lean +error (name := logDot)
def gradLogNormSq' {n : Nat} (x : R^[n]) : R^[n] :=
  ∇! (x' := x), ROps.log (x'.dot x')
```
```leanOutput logDot
failed to transform
  revFDeriv R fun x' => ROps.log (x'.dot x')
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  ROps.log (x'.dot x')
  NumLeanAD.ROps.log.arg_x.HasRevFDerivUpdate_rule: the side condition ∀ (x : R^[n]), x.dot x ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
```
```leanOutput logDot
assuming: the result depends on the assumptions
  (revFDeriv R (fun x' => ROps.log (x'.dot x')) x).2 1
the instance subterm
  rclikeOfOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
```

This condition is false at `x = 0`, so no tactic proves it. A failing condition is either true
and missed by the discharger, or false somewhere. The two have different fixes.

## A True Condition the Discharger Misses

`1 + ‖x‖² ≠ 0` holds everywhere, but `scalar_ne_zero` does not see through `dot`, and the
gradient of `√(1 + ‖x‖²)` fails like the one above. The fix is a lemma, proved through `toReal`
({ref "reasoning-real"}[Reasoning at ℝ]):

```lean
theorem one_add_dot_ne_zero [ToReal R] [LawfulROps R]
    [LawfulTensorRingOps Rs R] {n : Nat} (x : R^[n]) :
    1 + x.dot x ≠ 0 := by
  refine Scalar.ne_zero_of_toReal_pos ?_
  rw [Scalar.toReal_add, Scalar.toReal_one,
    show x.dot x = inner R x x from rfl,
    Tensor.Lemmas.toReal_inner]
  have := real_inner_self_nonneg (x := x.toRn)
  linarith
```

The conv tactic `autodiff` takes no discharger, but it uses hypotheses in the context. The long
form of `assuming` puts the lemma there, as an assumption with a value:

```lean
def gradSqrtOne {n : Nat} (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], 1 + x.dot x ≠ 0 :=
        one_add_dot_ne_zero) in
    (∇ (x' := x), ROps.sqrt (1 + x'.dot x'))
  rewrite_by autodiff
```
```lean (name := printSqrtOne)
#print gradSqrtOne
```
```leanOutput printSqrtOne
def TensorsLoopsChapter.gradSqrtOne : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  have y₁ := x.dot x;
  have y₁ := 1 + y₁;
  have s := ROps.sqrt y₁;
  have dy := 1 / (2 * s);
  have dz := dy • x;
  have dy := dy • x;
  have dx := dz + dy;
  dx
```

The program is `x / √(1 + ‖x‖²)`, and it does not depend on the lemma. A named function gets its
discharger with `autodiff foo in x (disch := tac)` instead
({ref "own-functions-side"}[Side conditions]).

## A Condition That Fails Somewhere

`log ‖x‖²` has the gradient `2x / ‖x‖²` for `x ≠ 0`, but its condition is false at `0`.
Assuming the condition as a hypothesis without a proof gives the program:

```lean
def gradLogNormSq {n : Nat} (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (_ : RCLike R := rclikeOfOps R)
      (h : ∀ x : R^[n], x.dot x ≠ 0) in
    (∇ (x' := x), ROps.log (x'.dot x'))
  rewrite_by autodiff
```

```lean -show
end Side
```

The hypothesis is false, so nothing is proved about this program: the formula is right away from
`0`, and at `0` the floats give NaN.

```lean (name := evalLogNormSq)
#eval (gradLogNormSq (⊞[1.0, 2] : Float64^[2]),
  gradLogNormSq (⊞[0.0, 0] : Float64^[2]))
```
```leanOutput evalLogNormSq
([0.400000,0.800000], [NaN,NaN])
```

The same holds for `(assuming := …)` of the `autodiff` command. `set_option data_synth.sorrySides
true` closes every unproved condition with `sorry`, with Lean's warning; it is for exploration.

# Example: A Classifier Loss with Loops
%%%
tag := "ad-tensors-loops-example"
%%%

A polynomial classifier with coefficients $`a \in \mathbb{R}^m` assigns to a point $`t` the score

$$`p_a(t) = a_0 t^{m-1} + a_1 t^{m-2} + \dots + a_{m-1}.`

For data $`(t_k, y_k)` with labels $`y_k \in \{-1, 1\}`, the logistic loss and its gradient are

$$`L(a) = \sum_k \log\bigl(1 + e^{-y_k p_a(t_k)}\bigr), \qquad \nabla L(a) = -\sum_k \frac{y_k}{1 + e^{y_k p_a(t_k)}}\, v_k,`

where $`v_k = (t_k^{m-1}, \dots, t_k, 1)` is the gradient of $`p_a(t_k)` in $`a`.

The program evaluates `p_a` by Horner's rule, a loop over the coefficients
({ref "loops-vs-map"}[Loop or whole-tensor operation]), and sums the loss in a loop over the data.
Both helpers are `@[ad_inline]`, so `∇!` unfolds them
({ref "own-functions-ad-inline"}[Unfolding instead]):

```lean
section Example
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[ad_inline]
def horner {m : Nat} (a : R^[m]) (t : R) : R := Id.run do
  let mut p : R := 0
  for_all_fast (i : Fin m) in 0...m do
    p := p * t + a[i]
  return p

@[ad_inline]
def logLoss {n m : Nat} (t y : R^[n]) (a : R^[m]) : R :=
  Id.run do
    let mut s : R := 0
    for_all_fast (k : Fin n) in 0...n do
      let z := y[k] * horner a t[k]
      s := s + ROps.log (1 + ROps.exp (-z))
    return s

def gradLogLoss {n m : Nat} (t y : R^[n]) (a : R^[m]) :
    R^[m] :=
  ∇! (a' := a), logLoss t y a'

end Example
```

The coefficient vector is not called `c`: with Mathlib loaded, `c[i]` parses as cycle notation.

The two loops nest, and each runs forward with its closures as above. The side condition of `log`,
$`1 + e^{-z} \ne 0`, is proved by `scalar_ne_zero` inside the loop body.

Five points on `[-1, 1]` with labels that no line separates, and a quadratic:

```lean
def ts : Float64^[5] := ⊞[-1.0, -0.5, 0, 0.5, 1]
def ys : Float64^[5] := ⊞[-1.0, -1, 1, 1, -1]
def a₀ : Float64^[3] := ⊞[0.5, -1, 0.25]
```
```lean (name := evalLoss)
#eval logLoss ts ys a₀
```
```leanOutput evalLoss
5.043147
```

The gradient program agrees with central differences:

```lean (name := evalGradLoss)
#eval (gradLogLoss ts ys a₀,
  centralDiff (logLoss ts ys) a₀ 1e-6)
```
```leanOutput evalGradLoss
([1.333420,-1.032627,1.026528], [1.333420,-1.032627,1.026528])
```

And with the formula: the rows $`v_k = (t_k^2, t_k, 1)` form a matrix `V`, the weights
$`g_k = -y_k / (1 + e^{y_k p_a(t_k)})` a vector, and the gradient is `Vᵀ g`, written `g *ᵥ V`:

```lean (name := evalGradFormula)
#eval
  let V : Float64^[5, 3] :=
    ⊞ (k : Fin 5) (i : Fin 3) =>
      if i.val = 0 then ts[k] * ts[k]
      else if i.val = 1 then ts[k] else 1
  let g : Float64^[5] := ⊞ (k : Fin 5) =>
    -ys[k] / (1 + ROps.exp (ys[k] * horner a₀ ts[k]))
  g *ᵥ V
```
```leanOutput evalGradFormula
[1.333420,-1.032627,1.026528]
```

```lean -show
end TensorsLoopsChapter
```
