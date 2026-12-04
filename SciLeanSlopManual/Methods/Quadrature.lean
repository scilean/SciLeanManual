import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Quadrature" =>
%%%
tag := "quadrature"
%%%

The task is a definite integral `∫ x in a..b, f x` of a function `f : ℝ → Y`, where `Y` is `ℝ`, a
vector, or any real vector space. SciPy's `scipy.integrate` offers four tools for it: the
composite rules `trapezoid` and `simpson`, the fixed Gauss–Legendre rule `fixed_quad`, and the
adaptive `quad`, which also takes infinite ends. SciLean's `Quad` namespace (module
`SciLean.Quadrature`) has the same four:

:::table +header
*
  * SciPy
  * SciLean
*
  * `trapezoid`, `simpson`
  * `Quad.Rule.composite` with `Quad.Rule.trapezoid`, `Quad.Rule.simpson`
*
  * `fixed_quad`
  * `Quad.Rule.gaussLegendre`, then `apply` or `composite`
*
  * `quad` on `[a, b]`
  * `Quad.integrate`
*
  * `quad` with `np.inf`
  * `Quad.integrateOn`
:::

The adaptive integrators return a result with a `status`, as every solver of
{ref "conventions"}[Conventions] does. The rules return a bare value. Each section ends with the
theorem that states what the function computes at ℝ; the last section says what of it holds at
`Float64`.

```lean -show
namespace QuadratureChapter
```

# Rules on the Reference Interval
%%%
tag := "quadrature-rules"
%%%

A {name}`Quad.Rule` with `n` points is a pair of tensors: nodes `xᵢ` and weights `wᵢ` on
`[-1, 1]`. Simpson's rule has nodes `-1, 0, 1` and weights `1/3, 4/3, 1/3`:

```lean (name := simpsonData)
#eval ((Quad.Rule.simpson (R := Float64)).nodes,
  (Quad.Rule.simpson (R := Float64)).weights)
```
```leanOutput simpsonData
([-1.000000,0.000000,1.000000], [0.333333,1.333333,0.333333])
```

{name}`Quad.Rule.apply` maps the rule onto `[a, b]` and returns
`(b - a)/2 · ∑ᵢ wᵢ f((a + b)/2 + (b - a)/2 · xᵢ)`. Simpson's rule is exact for cubics, so it
returns `∫₀¹ x³ = 1/4`:

```lean (name := simpsonCubic)
#eval (Quad.Rule.simpson (R := Float64)).apply
  (fun x => x * x * x) 0 1
```
```leanOutput simpsonCubic
0.250000
```

{name}`Quad.Rule.composite` applies the rule on `m` equal subintervals and adds the results. This
is SciPy's `trapezoid` and `simpson` on a uniform grid. With `∫₀^π sin x = 2` and `m = 100`:

```lean
def piF : Float64 := ROps.pi
```
```lean (name := trapSin)
#eval (Quad.Rule.trapezoid (R := Float64)).composite 100
  ROps.sin 0 piF
```
```leanOutput trapSin
1.999836
```

Each subinterval is evaluated on its own. A rule with nodes at `±1` calls `f` twice at every
shared end: the composite trapezoid rule makes `2 m` calls, not `m + 1`. It also calls `f` at `a`
and `b`, so an integrand singular at an end gives an infinite or NaN result.

The error of the trapezoid rule falls like `h²` and that of Simpson's rule like `h⁴`. Doubling `m`
divides it by `4` and by `16`:

```lean
def trapErr (m : Nat) : Float64 :=
  (Quad.Rule.trapezoid (R := Float64)).composite m
    ROps.sin 0 piF - 2

def simpErr (m : Nat) : Float64 :=
  (Quad.Rule.simpson (R := Float64)).composite m
    ROps.sin 0 piF - 2
```
```lean (name := rates)
#eval (trapErr 10 / trapErr 20, trapErr 20 / trapErr 40,
  simpErr 10 / simpErr 20, simpErr 20 / simpErr 40)
```
```leanOutput rates
(4.004947, 4.001234, 16.035337, 16.008818)
```

## What Is Proved
%%%
tag := "quadrature-rules-spec"
%%%

At ℝ, `composite` is the sum of `apply` over the subintervals, and `apply` is the weighted sum
above ({name}`Quad.Rule.apply_eq`):

```lean (name := compositeEq)
#check Quad.Rule.composite_eq
```
```leanOutput compositeEq
SciLean.Quad.Rule.composite_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ} (r : Quad.Rule ℝ n) (m : ℕ) (f : ℝ → Y)
  (a b : ℝ) : r.composite m f a b = ∑ k, r.apply f (a + ↑↑k * ((b - a) / ↑m)) (a + (↑↑k + 1) * ((b - a) / ↑m))
```

{name}`Quad.Rule.ExactToDegree` states that a rule integrates every polynomial up to a degree
exactly on `[-1, 1]`. The trapezoid rule is exact to degree 1 and Simpson's rule to degree 3:

```lean (name := simpsonExact)
#check Quad.Rule.simpson_exactToDegree
```
```leanOutput simpsonExact
SciLean.Quad.Rule.simpson_exactToDegree : Quad.Rule.simpson.ExactToDegree 3
```

The error bound of the composite trapezoid rule is the textbook one, `(b - a) h² M / 12` with
`‖f''‖ ≤ M`:

```lean (name := trapError)
#check Quad.Rule.trapezoid_composite_error_le
```
```leanOutput trapError
SciLean.Quad.Rule.trapezoid_composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (m : ℕ) (hm : 0 < m) (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
  (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
  ‖Quad.Rule.trapezoid.composite m f a b - ∫ (x : ℝ) in a..b, f x‖ ≤ (b - a) * ((b - a) / ↑m) ^ 2 / 12 * M
```

For `sin` on `[0, π]` with `m = 10`, `M = 1` and the bound is `π³/1200 ≈ 0.026`. The computed
error is `0.016`:

```lean (name := trapErr10)
#eval trapErr 10
```
```leanOutput trapErr10
-0.016476
```

Any rule exact to degree `d` with nodes in `[-1, 1]` has the bound `O(h^(d+1))` of
{name}`Quad.Rule.composite_error_le`, with a constant that is not sharp.

# Gauss–Legendre Rules
%%%
tag := "quadrature-gauss-legendre"
%%%

The `n`-point Gauss–Legendre rule has the roots of the Legendre polynomial `Pₙ` as nodes and is
exact to degree `2n - 1`. Its nodes are irrational, so a program can only compute them.
{name}`Quad.Rule.gaussLegendre` computes them by Newton's method and then checks the result: around
each node it takes the bracket `[xᵢ - δ, xᵢ + δ]` and tests that `Pₙ` changes sign on it, that the
brackets are disjoint and inside `(-1, 1)`, and that every weight denominator is positive. It
returns a {name}`Quad.CertifiedRule`, the rule together with the outcome:

```lean
def gl5 := Quad.Rule.gaussLegendre 5 (1e-12 : Float64)
```
```lean (name := gl5Status)
#eval gl5.status
```
```leanOutput gl5Status
SciLean.Quad.RuleStatus.success
```
```lean (name := gl5Data)
#eval (gl5.rule.nodes, gl5.rule.weights)
```
```leanOutput gl5Data
([-0.906180,-0.538469,0.000000,0.538469,0.906180], [0.236927,0.478629,0.568889,0.478629,0.236927])
```

Five points integrate `x⁹` exactly and `x¹⁰` not. On `[0, 1]` the exact values are `1/10` and
`1/11`. The errors, scaled by `10¹⁵` and `10⁶`:

```lean
def eMinus1 : Float64 := 1.718281828459045
```
```lean (name := gl5Degree)
#eval ((gl5.rule.apply (fun x => x ^ 9) 0 1 - 0.1) * 1e15,
  (gl5.rule.apply (fun x => x ^ 10) 0 1 - 1 / 11) * 1e6)
```
```leanOutput gl5Degree
(-0.013878, -1.431549)
```

The first error is rounding, `1.4 · 10⁻¹⁷`. The second is the rule's, `1.4 · 10⁻⁶`. On a smooth
integrand five points already give twelve digits. With `∫₀¹ eˣ = e - 1`, the error scaled by
`10¹²`:

```lean (name := gl5Exp)
#eval (gl5.rule.apply ROps.exp 0 1 - eMinus1) * 1e12
```
```leanOutput gl5Exp
-0.653477
```

The check depends on `δ`. Too large, and the brackets near `±1` overlap or leave the interval; too
small, and at `Float64` they round to a single point. The rule is returned either way, with status
`uncertified`:

```lean (name := glDelta)
#eval [(Quad.Rule.gaussLegendre 50 (1e-3 : Float64)).status,
  (Quad.Rule.gaussLegendre 100 (1e-3 : Float64)).status,
  (Quad.Rule.gaussLegendre 2 (1e-18 : Float64)).status,
  (Quad.Rule.gaussLegendre 1000 (1e-12 : Float64)).status]
```
```leanOutput glDelta
[SciLean.Quad.RuleStatus.success,
 SciLean.Quad.RuleStatus.uncertified,
 SciLean.Quad.RuleStatus.uncertified,
 SciLean.Quad.RuleStatus.success]
```

At `Float64`, `δ = 1e-12` works up to `n = 1000`. The cost is `O(n²)`, so compute a rule once and
apply it many times.

Two more rules have the same type. {name}`Quad.Rule.clenshawCurtis` has the Chebyshev extreme
points as nodes, including `±1`, and is exact to degree `n - 1`. {name}`Quad.Rule.gaussKronrod`
returns the pair of rules that `integrate` compares: by default the 7-point Gauss rule and its
15-point Kronrod extension. On `eˣ`, five Clenshaw–Curtis points, exact to degree 5 only, leave
an error of `3.4 · 10⁻⁷`; the Kronrod rule is exact to rounding (errors scaled by `10¹²`):

```lean (name := otherRules)
#eval (((Quad.Rule.clenshawCurtis (R := Float64) 5).apply
    ROps.exp 0 1 - eMinus1) * 1e12,
  ((Quad.Rule.gaussKronrod (R := Float64) 7).2.apply
    ROps.exp 0 1 - eMinus1) * 1e12)
```
```leanOutput otherRules
(-342535.679376, 0.000000)
```

## What Is Proved
%%%
tag := "quadrature-gauss-legendre-spec"
%%%

At ℝ, `.success` means that every node is within `δ` of the exact root of `Pₙ` with the same
index, and that every weight is the classical formula `2 / ((1 - x²) Pₙ'(x)²)` at the computed
node. `Theory.Quad.gaussLegendreNodes n i` is the `i`-th root of `Pₙ` in increasing order:

```lean (name := glCertified)
#check Quad.Rule.gaussLegendre_certified
```
```leanOutput glCertified
SciLean.Quad.Rule.gaussLegendre_certified (n : ℕ) (δ : ℝ)
  (h : (Quad.Rule.gaussLegendre n δ).status = Quad.RuleStatus.success) :
  (∀ (i : Fin n), |(Quad.Rule.gaussLegendre n δ).rule.nodes[i] - Theory.Quad.gaussLegendreNodes n i| < δ) ∧
    ∀ (i : Fin n),
      (Quad.Rule.gaussLegendre n δ).rule.weights[i] =
        Theory.Quad.gaussLegendreWeightFormula n (Quad.Rule.gaussLegendre n δ).rule.nodes[i]
```

From this, a certified rule integrates polynomials of degree below `2n` up to `C δ`:

```lean (name := glExact)
#check Quad.Rule.gaussLegendre_exact
```
```leanOutput glExact
SciLean.Quad.Rule.gaussLegendre_exact (n : ℕ) (hn : 0 < n) (p : Polynomial ℝ) (hp : p.natDegree < 2 * n) (a b : ℝ) :
  ∃ C δ₀,
    0 < δ₀ ∧
      ∀ δ < δ₀,
        (Quad.Rule.gaussLegendre n δ).status = Quad.RuleStatus.success →
          |(Quad.Rule.gaussLegendre n δ).rule.apply (fun x => Polynomial.eval x p) a b -
                ∫ (x : ℝ) in a..b, Polynomial.eval x p| ≤
            C * δ
```

`C` and `δ₀` exist but are not explicit, so the theorem gives no number for a given `n`. The exact
rule, with the true roots and weights, is exact to degree `2n - 1`
({name}`Quad.Rule.exactToDegree_of_gaussLegendre`), and its composite error has the classical
constant `(n!)⁴ / ((2n + 1) ((2n)!)³)` ({name}`Quad.Rule.gaussLegendre_composite_error_le`).

# Adaptive Integration
%%%
tag := "quadrature-adaptive"
%%%

{name}`Quad.integrate` is SciPy's `quad`: adaptive Gauss–Kronrod with the G7K15 pair of QUADPACK.
It bisects the subinterval with the largest error estimate until the total estimate passes the
tolerance. Its signature has the scalar binder of {ref "generic-code"}[Generic Code] and a value
type `Y` with addition, scaling and a size `rnorm`:

```lean (name := integrateSig)
#check @Quad.integrate
```
```leanOutput integrateSig
@Quad.integrate : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Y : Type} →
      [AddGroupOps Y] → [SMul R Y] → [RNorm Y R] → (R → Y) → R → R → optParam (Quad.Config R) { } → Quad.Result R Y
```

The result carries the value, the error estimate, the status, the number of subintervals and the
number of calls of `f`. On `∫₀^π sin x = 2` one subinterval suffices:

```lean (name := integrateSin)
#eval Quad.integrate ROps.sin 0 piF
```
```leanOutput integrateSin
{ value := 2.000000,
  errorEstimate := 0.000000,
  status := SciLean.Quad.Status.converged,
  subintervals := 1,
  evals := 15 }
```

A singular derivative or an integrable singularity at an end costs more subintervals. The
Gauss–Kronrod nodes are interior, so `f` is never called at the ends. With `∫₀¹ √x = 2/3`,
`∫₀¹ 1/√x = 2` and `∫₀¹ log x = -1`:

```lean (name := integrateSingular)
#eval [Quad.integrate ROps.sqrt (0 : Float64) 1,
  Quad.integrate (fun x => 1 / ROps.sqrt x) 0 1,
  Quad.integrate ROps.log 0 1].map
    fun r => (r.value, r.converged, r.subintervals)
```
```leanOutput integrateSingular
[(0.666667, true, 12), (2.000000, true, 45), (-1.000000, true, 21)]
```

The tolerance is set in {name}`Quad.Config`: the test is
`errorEstimate ≤ atol + rtol * rnorm value`, with `atol = 0` and `rtol = 1e-8` by default. The
error of `√x` is `1.5 · 10⁻¹⁰`, inside the relative tolerance (scaled by `10¹²`):

```lean (name := sqrtErr)
#eval ((Quad.integrate ROps.sqrt (0 : Float64) 1).value
  - 2 / 3) * 1e12
```
```leanOutput sqrtErr
145.215728
```

## A Vanishing Integral
%%%
tag := "quadrature-adaptive-zero"
%%%

A purely relative test never passes on an integral that is zero: the tolerance shrinks with the
value, and rounding noise stays. `∫₀^{2π} cos x = 0` runs to the subinterval limit:

```lean (name := cosDefault)
#eval Quad.integrate ROps.cos 0 (2 * piF)
```
```leanOutput cosDefault
{ value := -0.000000,
  errorEstimate := 0.000000,
  status := SciLean.Quad.Status.maxSubintervals,
  subintervals := 200,
  evals := 5985 }
```

An absolute tolerance fixes it:

```lean (name := cosAtol)
#eval Quad.integrate ROps.cos 0 (2 * piF) { atol := 1e-10 }
```
```leanOutput cosAtol
{ value := -0.000000,
  errorEstimate := 0.000000,
  status := SciLean.Quad.Status.converged,
  subintervals := 2,
  evals := 45 }
```

## Vector-Valued Integrands
%%%
tag := "quadrature-adaptive-vector"
%%%

The integrand may return a tensor, a product or a complex tensor. The size is the Euclidean norm.
The first two moments of `[0, 1]` in one call:

```lean
def moments : Quad.Result Float64 (Float64^[2]) :=
  Quad.integrate (fun x => ⊞[x, x * x]) 0 1
```

A result with a tensor value has no `Repr`, so `#eval moments` fails. Print the fields:

```lean (name := momentsEval)
#eval (moments.value, moments.converged, moments.evals)
```
```leanOutput momentsEval
([0.500000,0.333333], (true, 15))
```

A tuple with a tensor component prints nested.

## Features Between the Nodes
%%%
tag := "quadrature-adaptive-features"
%%%

The error estimate sees the integrand only at the nodes. A peak of width `0.1` in the middle of
`[0, 10⁶]` falls between the nodes of the first two subintervals. All rules return `0`, so the
estimate is `0` and the status is `converged`:

```lean
def peak (x : Float64) : Float64 :=
  ROps.exp (-(x - 5e5) ^ 2 / 0.01)
```
```lean (name := peakMissed)
#eval Quad.integrate peak 0 1e6
```
```leanOutput peakMissed
{ value := 0.000000,
  errorEstimate := 0.000000,
  status := SciLean.Quad.Status.converged,
  subintervals := 2,
  evals := 45 }
```

No tolerance repairs this. Split the interval around the features you know of. The exact value is
`√(0.01 π) = 0.177245`:

```lean (name := peakSplit)
#eval
  let cuts : List (Float64 × Float64) :=
    [(0, 5e5 - 1), (5e5 - 1, 5e5 + 1), (5e5 + 1, 1e6)]
  let pieces := cuts.map fun (a, b) =>
    Quad.integrate peak a b
  ((pieces.map (·.value)).sum, pieces.all (·.converged))
```
```leanOutput peakSplit
(0.177245, true)
```

## What Is Proved
%%%
tag := "quadrature-adaptive-spec"
%%%

`converged` is a statement about the estimate, not about the error. At ℝ:

```lean (name := integrateConverged)
#check Quad.integrate_converged
```
```leanOutput integrateConverged
SciLean.Quad.integrate_converged {Y : Type} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]
  (hneg : ∀ (v : Y), RNorm.rnorm (-v) = RNorm.rnorm v) (f : ℝ → Y) (a b : ℝ) (cfg : Quad.Config ℝ)
  (h : (Quad.integrate f a b cfg).status = Quad.Status.converged) :
  (Quad.integrate f a b cfg).errorEstimate ≤ cfg.atol + cfg.rtol * RNorm.rnorm (Quad.integrate f a b cfg).value
```

{name}`Quad.integrate_value_eq` says what the value is: for `a ≤ b` there is a strictly increasing
partition of `[a, b]` into `subintervals` pieces, `value` is the sum of the Kronrod rule over them,
and `errorEstimate` the sum of the sizes of the Kronrod–Gauss differences. With the rule errors of
{ref "quadrature-rules-spec"}[Rules on the Reference Interval] this bounds the true error for a
smooth integrand. No theorem connects `converged` to the true error: the peak above is a converged
result with error `0.18`.

# Infinite Intervals
%%%
tag := "quadrature-infinite"
%%%

{name}`Quad.integrateOn` takes a {name}`Quad.Interval`: `.Icc a b`, the half-lines `.Ici a` and
`.Iic b`, or `.univ`. It substitutes `x = a + t/(1 - t)` on a half-line and `x = t/(1 - t²)` on
the line, and calls `integrate` on the bounded `t` interval. With `∫ℝ e^{-x²} = √π`,
`∫₀^∞ e^{-x} = 1` and `∫₀^∞ 1/(1 + x²) = π/2`:

```lean
def gauss (x : Float64) : Float64 := ROps.exp (-x * x)
```
```lean (name := infinite)
#eval [Quad.integrateOn gauss .univ,
  Quad.integrateOn (fun x => ROps.exp (-x)) (.Ici 0),
  Quad.integrateOn (fun x => 1 / (1 + x * x)) (.Ici 0)].map
    fun r => (r.value, r.converged, r.evals)
```
```leanOutput infinite
[(1.772454, true, 225), (1.000000, true, 135), (1.570796, true, 45)]
```

The Gaussian integral is correct to `2 · 10⁻¹⁵` (scaled by `10¹²`):

```lean (name := gaussErr)
#eval ((Quad.integrateOn gauss .univ).value
  - ROps.sqrt piF) * 1e12
```
```leanOutput gaussErr
-0.001998
```

An odd integrand on `.univ` has integral zero and needs `atol`, as in
{ref "quadrature-adaptive-zero"}[A Vanishing Integral]:

```lean (name := oddLine)
#eval [Quad.integrateOn (fun x => x * gauss x) .univ,
  Quad.integrateOn (fun x => x * gauss x) .univ
    { atol := 1e-12 }].map
  fun r => (r.converged, r.evals)
```
```leanOutput oddLine
[(false, 5985), (true, 15)]
```

A divergent integral is not detected. After many bisections a node rounds to `t = 1`, the image of
`∞`, where the transformed integrand is infinite or NaN. The constant `1` on `[0, ∞)` reports an
infinite value as converged, because `∞ ≤ rtol · ∞`. `1/(1 + x)` and the conditionally convergent
`sin x / x` end in NaN:

```lean (name := divergent)
#eval [Quad.integrateOn (fun _ => (1 : Float64)) (.Ici 0),
  Quad.integrateOn (fun x => 1 / (1 + x)) (.Ici 0),
  Quad.integrateOn (fun x => ROps.sin x / x) (.Ici 0)].map
    fun r => (r.value, r.converged)
```
```leanOutput divergent
[(inf, true), (NaN, false), (NaN, false)]
```

Check that the value is finite before using it. SciPy's `quad` has a `weight='sin'` mode for
oscillatory tails. SciLean has no oscillatory weights.

## What Is Proved
%%%
tag := "quadrature-infinite-spec"
%%%

On the whole line, `integrateOn` is `integrate` of the transformed integrand on `(-1, 1)`:

```lean (name := univEq)
#check Quad.integrateOn_univ
```
```leanOutput univEq
SciLean.Quad.integrateOn_univ {Y : Type} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ] (f : ℝ → Y) (cfg : Quad.Config ℝ) :
  Quad.integrateOn f Quad.Interval.univ cfg =
    Quad.integrate (fun t => ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))) (-1) 1 cfg
```

and the substitution preserves the integral of every integrable `f`:

```lean (name := univTransformed)
#check Quad.integral_univ_eq_transformed
```
```leanOutput univTransformed
SciLean.Quad.integral_univ_eq_transformed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (f : ℝ → Y) (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
  ∫ (x : ℝ), f x = ∫ (t : ℝ) in -1..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2))
```

The half-lines have no such theorem.

# Two Dimensions
%%%
tag := "quadrature-2d"
%%%

SciLean has no `dblquad`. A tensor-product rule is a few lines: map the nodes and weights onto
`[0, 1]` and sum `wᵢ wⱼ f(xᵢ, xⱼ)` over a multi-index tensor. With
`∫₀¹∫₀¹ e^{x+y} = (e - 1)² = 2.952492`:

```lean
def gl8 : Quad.Rule Float64 8 :=
  (Quad.Rule.gaussLegendre 8 1e-12).rule

def integrateSquare (f : Float64 → Float64 → Float64) :
    Float64 :=
  let x : Float64^[8] := ⊞ i => (1 + gl8.nodes[i]) / 2
  let w : Float64^[8] := ⊞ i => gl8.weights[i] / 2
  let F : Float64^[8, 8] := ⊞ i j =>
    w[i] * w[j] * f x[i] x[j]
  F.sum
```
```lean (name := square)
#eval integrateSquare fun x y => ROps.exp (x + y)
```
```leanOutput square
2.952492
```

# What Does Not Carry Over to Float
%%%
tag := "quadrature-float"
%%%

Every theorem above is stated at `R := ℝ`. At a float type three things change.

The Gauss–Legendre check is itself rounded. `.success` at `Float64` is strong evidence that the
nodes are within `δ` of the roots, not a proof.

`converged` compares two rounded sums. When the requested tolerance is below the precision of the
scalar, both rules can round to the same number, the estimate is `0`, and the test passes. At
`Float32`, `rtol = 1e-12` reports `converged` with an error of `3.7 · 10⁻⁸`, a relative error
`2 · 10⁻⁸` (the error scaled by `10⁷`):

```lean (name := float32Tol)
#eval
  let r := Quad.integrate (fun x : Float32 => ROps.exp x)
    0 1 { rtol := 1e-12 }
  (r.converged, r.errorEstimate == 0,
    (r.value.toFloat - eMinus1) * 1e7)
```
```leanOutput float32Tol
(true, true, 0.366609)
```

Choose `rtol` above a few times {name}`ROps.machinePrec` of the scalar.

The rule theorems compare the rule at ℝ with the integral, not the floating-point program. For the
composite rules the library also states the rounding error, in the standard model of
{ref "finite-precision"}[Finite Precision]. {name}`Quad.Rule.composite_rounding_le` bounds the
computed composite rule against the same rule at ℝ. {name}`Quad.Rule.composite_rounding_integral_le`
bounds it against the exact integral, as the sum of three terms: the discretization error, the
error of the rule data, and the rounding error. The rule data are exact for the trapezoid and
Simpson rules. For a computed Gauss–Legendre rule the distance `δ` to the exact rule enters, and at
`Float64` you must supply it. The hypotheses are the finiteness of the grid points and of the
result, a bound `εf` on the error of `f`, and a Lipschitz constant of the exact integrand. The
constants are crude: the rounding term grows like `m u`. The adaptive integrators have no rounding
theorem.

```lean -show
end QuadratureChapter
```
