import VersoManual
import SciLean.RootFinding
import SciLean.FiniteDifferences
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Root Finding" =>
%%%
tag := "root-finding"
%%%

The problem is that of SciPy's `root_scalar` and `root`: given $`f : ℝ → ℝ`, or
$`F : ℝ^n → ℝ^n`, find $`x` with

$$`f(x) = 0 \qquad\text{or}\qquad F(x) = 0.`

SciLean's root finders are in `SciLean.RootFinding`, namespace `SciLean.Roots`:

:::table +header
*
  * You have
  * Function
  * Point type
*
  * a sign change on an interval
  * {name}`Roots.findZero` (Brent), {name}`Roots.bisection`
  * `R`
*
  * the value only, no sign change
  * {name}`Roots.secant`
  * `R`
*
  * the value and the derivative
  * {name}`Roots.newton`
  * `R`
*
  * a square system and its Jacobian
  * {name}`Roots.newtonSystem`
  * `R^[I]`
:::

All are generic in the scalar, with `[RealModelOps R Rs]` ({ref "generic-code"}[Generic code]).
All take a {name}`Roots.Config`, return a {name}`Roots.Result` with a {name}`Roots.Status`, and
never panic ({ref "conventions-results"}[Options and outcomes]). Oracles are plain closures
({ref "conventions-oracles"}[Oracles are closures]). The derivative Newton needs comes from
NumLeanAD ({ref "computing-derivatives"}[Computing derivatives]) or from finite differences.

```lean -show
namespace RootFindingChapter
```

# Bracketing Methods
%%%
tag := "root-finding-bracketing"
%%%

SciPy's first example is $`\cos x = x` on $`[0, 1]`, where $`f(x) = \cos x - x` changes sign.
{name}`Roots.findZero` is Brent's method and the default choice:

```lean
def cosFix : Roots.Result Float64 :=
  Roots.findZero (fun x => ROps.cos x - x) 0 1
```
```lean (name := cosFixEval)
#eval (cosFix.x, cosFix.fx, cosFix.status,
  cosFix.iterations, cosFix.evals)
```
```leanOutput cosFixEval
(0.739085, 0.000000, SciLean.Roots.Status.converged, 7, 9)
```

The fields are the point, the residual `f x`, the status, the number of steps and the number of
calls of `f`. Check `status` before using `x`.

{name}`Roots.bisection` halves the bracket. It needs more steps, but its error after any number of
steps is known:

```lean (name := cosBisect)
#eval
  let r := Roots.bisection
    (fun x : Float64 => ROps.cos x - x) 0 1
  (r.x, r.status, r.iterations, r.evals)
```
```leanOutput cosBisect
(0.739085, SciLean.Roots.Status.converged, 41, 44)
```

Ends with the same strict sign give `.noBracket`, and the point is the first end:

```lean (name := noBracket)
#eval
  let r := Roots.findZero
    (fun x : Float64 => x * x + 1) (-1) 2
  (r.x, r.status, r.iterations, r.evals)
```
```leanOutput noBracket
(-1.000000, SciLean.Roots.Status.noBracket, 0, 2)
```

## Tolerances
%%%
tag := "root-finding-tolerances"
%%%

A bracketing run stops when the bracket is no wider than `xtol + rtol * |x|`. The defaults are
`xtol = 0` and `rtol = 1e-12`, a purely relative test, which cannot pass at a root at `0`. The run
ends with `.maxIter` after 100 steps, with an accurate point:

```lean (name := rootAtZero)
#eval
  let r := Roots.findZero
    (fun x : Float64 => x * x * x) (-1) 2
  (r.x, r.status, r.iterations)
```
```leanOutput rootAtZero
(-0.000000, SciLean.Roots.Status.maxIter, 100)
```

An absolute tolerance fixes it. The configuration is a structure literal with the fields to change:

```lean (name := rootAtZeroTol)
#eval
  let r := Roots.findZero
    (fun x : Float64 => x * x * x) (-1) 2
    { xtol := 1e-10 }
  (r.x, r.status, r.iterations)
```
```leanOutput rootAtZeroTol
(0.000000, SciLean.Roots.Status.converged, 74)
```

The triple root is flat, so Brent's interpolation gains little: 74 steps, where bisection needs 35
halvings for the same width.

## Brent's Last Steps
%%%
tag := "root-finding-brent-last-steps"
%%%

The run on $`\cos x = x` stopped after 7 steps because it landed on an exact zero. On $`x^2 - 2`
over $`[1, 2]` no float is an exact zero, and the run takes 24 steps, against 40 halvings of
bisection:

```lean
def sqrt2 (cfg : Roots.Config Float64 := {}) :
    Roots.Result Float64 :=
  Roots.findZero (fun x => x * x - 2) 1 2 cfg
```
```lean (name := sqrt2Default)
#eval ((sqrt2).x, (sqrt2).status, (sqrt2).iterations)
```
```leanOutput sqrt2Default
(1.414214, SciLean.Roots.Status.converged, 24)
```

The point is found much earlier. After 6 steps it is already the float nearest to $`\sqrt 2`, and
the run is stopped there by the iteration limit:

```lean (name := sqrt2Six)
#eval
  let r := sqrt2 { maxIter := 6 }
  (r.x == ROps.sqrt 2, r.status)
```
```leanOutput sqrt2Six
(true, SciLean.Roots.Status.maxIter)
```

The other 18 steps are halvings. Interpolation approaches the root from one side, so the other end
of the bracket stays about `2e-7` away, and the stopping test measures the bracket. SciLean's Brent
has no minimum step: the original Brent–Dekker method, and SciPy's `brentq`, step at least the
tolerance past the point, which closes the bracket in one or two steps. Here the safeguard falls
back to bisection, which halves `2e-7` down to the tolerance `1.4e-12`. A looser tolerance ends
before the halvings start:

```lean (name := sqrt2Loose)
#eval
  let r := sqrt2 { rtol := 1e-6 }
  (r.x, r.status, r.iterations)
```
```leanOutput sqrt2Loose
(1.414214, SciLean.Roots.Status.converged, 5)
```

## What Is Proved
%%%
tag := "root-finding-bracketing-spec"
%%%

The guarantees are in `SciLean/RootFinding/Spec.lean`, stated at `R := ℝ`
({ref "conventions-specs"}[Reading the specs]). With a continuous
function and a sign change, the bisection point is within $`(b - a) / 2^{k+1}` of a root after
$`k` halvings, whatever the status:

```lean (name := bisectSpec)
#check Roots.bisection_error_le
```
```leanOutput bisectSpec
SciLean.Roots.bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Roots.Config ℝ) (hab : a ≤ b) (hs : f a * f b ≤ 0)
  (hc : ContinuousOn f (Set.Icc a b)) :
  ∃ x ∈ Set.Icc a b,
    f x = 0 ∧ |(Roots.bisection f a b cfg).x - x| ≤ (b - a) / 2 ^ ((Roots.bisection f a b cfg).iterations + 1)
```

A `.converged` result of Brent's method is within the tolerance of a root in the bracket:

```lean (name := brentSpec)
#check Roots.brent_converged
```
```leanOutput brentSpec
SciLean.Roots.brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Roots.Config ℝ) (hab : a ≤ b) (hs : f a * f b ≤ 0)
  (hc : ContinuousOn f (Set.Icc a b)) (h : (Roots.brent f a b cfg).status = Roots.Status.converged) :
  ∃ x ∈ Set.Icc a b, f x = 0 ∧ |(Roots.brent f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(Roots.brent f a b cfg).x|
```

After `.maxIter`, Brent's point has no error bound. `.noBracket` is reported exactly when the ends
have the same strict sign:

```lean (name := brentNoBracket)
#check Roots.brent_noBracket_iff
```
```leanOutput brentNoBracket
SciLean.Roots.brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Roots.Config ℝ) :
  (Roots.brent f a b cfg).status = Roots.Status.noBracket ↔ 0 < f a * f b
```

The theorems take $`a ≤ b`, although the functions accept the ends in either order.

# The Secant Method
%%%
tag := "root-finding-secant"
%%%

Kepler's equation gives the eccentric anomaly $`E` of an orbit with eccentricity $`e` at the mean
anomaly $`M`:

$$`E - e \sin E = M.`

The secant method needs two starting points and no derivative; it is SciPy's `newton` without
`fprime`. At $`e = 0.5` and $`M = 1`:

```lean
def kepler (e M E : Float64) : Float64 :=
  E - e * ROps.sin E - M
```
```lean (name := keplerSecant)
#eval
  let r := Roots.secant (kepler 0.5 1) 1 2
  (r.x, r.fx, r.status, r.iterations, r.evals)
```
```leanOutput keplerSecant
(1.498701, 0.000000, SciLean.Roots.Status.converged, 6, 8)
```

Nothing is proved about the secant method. The starting points need not bracket a root, and the
iteration may diverge. `.converged` means that a step or the residual became small. With the
default `ftol = 0` the residual test passes only on an exact zero, so read `fx` when the residual
matters.

# Newton's Method
%%%
tag := "root-finding-newton"
%%%

{name}`Roots.newton` takes one function that returns the value and the derivative together,
`fdf x = (f x, f' x)`. This is what `∂>!` computes in the direction `1`. The program is generic in
`R`:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def keplerFdf (e M E : R) : R × R :=
  ∂>! (E' := E; 1), (E' - e * ROps.sin E' - M)

end Generic
```
```lean (name := printKeplerFdf)
#print keplerFdf
```
```leanOutput printKeplerFdf
def RootFindingChapter.keplerFdf : {R Rs : Type} → [RealModelOps R Rs] → R → R → R → R × R :=
fun {R Rs} [RealModelOps R Rs] e M E =>
  have y₁ := ROps.sin E;
  have y₂ := ROps.cos E;
  have y₁ := e * y₁;
  have y₂ := e * y₂;
  have y₁ := E - y₁;
  have y₂ := 1 - y₂;
  have y₁ := y₁ - M;
  (y₁, y₂)
```

The second component is the derivative $`1 - e \cos E`. Newton from $`E_0 = 1`:

```lean (name := keplerNewton)
#eval
  let r := Roots.newton (keplerFdf 0.5 1) (1 : Float64)
  (r.x, r.fx, r.status, r.iterations, r.evals)
```
```leanOutput keplerNewton
(1.498701, 0.000000, SciLean.Roots.Status.converged, 5, 6)
```

The same program runs at `Float32`:

```lean (name := keplerNewton32)
#eval
  let r := Roots.newton (keplerFdf 0.5 1) (1 : Float32)
  (r.x, r.status, r.iterations)
```
```leanOutput keplerNewton32
(1.498701, SciLean.Roots.Status.converged, 5)
```

## Finite Differences Instead
%%%
tag := "root-finding-newton-fd"
%%%

Without NumLeanAD, the derivative comes from {name}`FinDiff.Derivatives.derivative`, Richardson
extrapolation of central differences. It returns a result with its own status, and `value` is the
derivative:

```lean
def keplerFdfFD (e M E : Float64) : Float64 × Float64 :=
  (kepler e M E,
   (FinDiff.Derivatives.derivative (kepler e M) E).value)
```
```lean (name := keplerFD)
#eval
  let r := Roots.newton (keplerFdfFD 0.5 1) 1
  (r.x, r.status, r.iterations, r.evals)
```
```leanOutput keplerFD
(1.498701, SciLean.Roots.Status.converged, 5, 6)
```

`evals` counts calls of `keplerFdfFD`. Each derivative calls `kepler` several more times:

```lean (name := fdCost)
#eval
  let d := FinDiff.Derivatives.derivative (kepler 0.5 1) 1
  (d.value, d.status, d.evals,
   (keplerFdf 0.5 1 (1 : Float64)).2)
```
```leanOutput fdCost
(0.729849, SciLean.FinDiff.Derivatives.Status.converged, 4, 0.729849)
```

The difference quotient agrees with the AD derivative to the printed digits, at four calls of
`kepler`. The AD program evaluates `sin` and `cos` once each and has no step to choose.

## Divergence
%%%
tag := "root-finding-newton-divergence"
%%%

Newton converges fast near a simple root and may diverge elsewhere. On $`\arctan x` from
$`x_0 = 2` the steps overshoot and grow until the derivative is too small to divide by:

```lean (name := atanDiverge)
#eval
  let r := Roots.newton
    (fun x : Float64 => (ROps.atan x, 1 / (1 + x * x))) 2
  (r.x, r.fx, r.status, r.iterations)
```
```leanOutput atanDiverge
(859076667195035353088.000000, 1.570796, SciLean.Roots.Status.singular, 6)
```

The status is `.singular`, and `x` is the last point. With the bracket $`[-1, 2]`,
{name}`Roots.findZero` cannot leave it.

## What Is Proved
%%%
tag := "root-finding-newton-spec"
%%%

The reported residual is the function at the returned point:

```lean (name := newtonFx)
#check Roots.newton_fx
```
```leanOutput newtonFx
SciLean.Roots.newton_fx (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Roots.Config ℝ) :
  (Roots.newton fdf x0 cfg).fx = (fdf (Roots.newton fdf x0 cfg).x).1
```

With the exact derivative and the tolerances off, the result is the textbook recurrence
$`x ↦ x - f(x)/f'(x)` iterated `maxIter` times. {name}`Roots.newtonStep` is that step at ℝ:

```lean (name := newtonIterate)
#check Roots.newton_eq_iterate
```
```leanOutput newtonIterate
SciLean.Roots.newton_eq_iterate (f : ℝ → ℝ) (x0 : ℝ) (cfg : Roots.Config ℝ) (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
  (hf : cfg.ftol = 0) (h : (Roots.newton (fun x => (f x, deriv f x)) x0 cfg).status = Roots.Status.maxIter) :
  (Roots.newton (fun x => (f x, deriv f x)) x0 cfg).x = (Roots.newtonStep f)^[cfg.maxIter] x0
```

A `.converged` result has a small residual only when the step test is off:

```lean (name := newtonConverged)
#check Roots.newton_converged
```
```leanOutput newtonConverged
SciLean.Roots.newton_converged (fdf : ℝ → ℝ × ℝ) (x0 : ℝ) (cfg : Roots.Config ℝ) (hx : cfg.xtol = 0) (hr : cfg.rtol = 0)
  (h : (Roots.newton fdf x0 cfg).status = Roots.Status.converged) : |(fdf (Roots.newton fdf x0 cfg).x).1| ≤ cfg.ftol
```

Near a simple root the step squares the error, up to a constant:

```lean (name := newtonQuadratic)
#check Roots.newtonStep_quadratic
```
```leanOutput newtonQuadratic
SciLean.Roots.newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0) (h1 : deriv f z ≠ 0) :
  ∃ δ > 0, ∃ C, ∀ (x : ℝ), |x - z| < δ → |Roots.newtonStep f x - z| ≤ C * |x - z| ^ 2
```

The theorem is about one exact step. How close the start must be is not stated, and nothing says
that a run from a given start converges.

At ℝ, the AD program is the pair `(f E, deriv f E)` that `newton_eq_iterate` asks for:

```lean
theorem keplerFdf_eq (e M E : ℝ) :
    keplerFdf e M E =
      (E - e * Real.sin E - M,
       deriv (fun E' => E' - e * Real.sin E' - M) E) := by
  unfold keplerFdf
  ext
  · rfl
  · simp [Real.deriv_sin]
    left
    rfl
```

# Systems
%%%
tag := "root-finding-systems"
%%%

The intersection of the unit circle with the line $`x_0 = x_1` solves

$$`F(x) = \begin{pmatrix} \|x\|^2 - 1 \\ x_0 - x_1 \end{pmatrix} = 0.`

{name}`Roots.newtonSystem` is damped Newton. Its oracle returns the residual and the dense Jacobian
together, `fjac x = (F x, J x)`, where row `i` of `J x` is the gradient of the component `F_i`.
SciPy's `root` with `jac=True` takes the same pair.

## The Jacobian from NumLeanAD
%%%
tag := "root-finding-systems-ad"
%%%

NumLeanAD has no Jacobian form. The rows are gradients, so `∇!` gives them one component at a time:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def circleFJ (x : R^[2]) : R^[2] × R^[2, 2] :=
  let g₀ := ∇! (x' := x), (x'.dot x' - 1)
  let g₁ := ∇! (x' := x), (x'[0] - x'[1])
  (⊞[x.dot x - 1, x[0] - x[1]],
   ⊞[[g₀[0], g₀[1]], [g₁[0], g₁[1]]])

end Generic
```
```lean (name := circleAD)
#eval
  let r := Roots.newtonSystem circleFJ
    (⊞[1.0, 0.0] : Float64^[2])
  (r.x, r.fx, r.converged, r.iterations, r.evals)
```
```leanOutput circleAD
([0.707107,0.707107], ([0.000000,0.000000], (true, (7, 19))))
```

The solution is $`(1/\sqrt 2, 1/\sqrt 2)`, after 7 accepted steps. The 19 calls include the
rejected trials of the damping. Tensors have no `Repr`, so a tuple with a tensor cannot print the
status; {name}`Roots.Result.converged` is the Boolean `status = .converged`.

The residual cannot be differentiated as a whole when it is written as a literal, because `⊞[…]`
has no derivative rule:

```lean +error (name := literalNoRule)
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def circlePullback (x : R^[2]) : R^[2] × (R^[2] → R^[2]) :=
  <∂! (x' := x), ⊞[x'.dot x' - 1, x'[0] - x'[1]]

end Generic
```
```leanOutput literalNoRule
failed to transform
  revFDeriv R fun x' => ⊞[x'.dot x' - 1, x'[⟨0, ⋯⟩] - x'[⟨1, ⋯⟩]]
data_synth: no rule for @Tensor.ofVector among the rules of NumLeanAD.HasRevFDerivUpdate, in
  Tensor.ofVector (Vector.mk { toList := [x'.dot x' - 1, x'[⟨0, ⋯⟩] - x'[⟨1, ⋯⟩]] } ⋯)
```

The block also reports the `assuming` error that follows every stopped derivative
({ref "computing-derivatives-assuming"}[What assuming lawful does]).

## The Jacobian by Finite Differences
%%%
tag := "root-finding-systems-fd"
%%%

{name}`FinDiff.Derivatives.jacobian` computes the Jacobian by central differences, `2 n` calls of
`F`. It needs no derivative rules, so the literal is fine:

```lean
def circleF (x : Float64^[2]) : Float64^[2] :=
  ⊞[x.dot x - 1, x[0] - x[1]]
```
```lean (name := circleFD)
#eval
  let r := Roots.newtonSystem
    (fun x =>
      (circleF x, FinDiff.Derivatives.jacobian circleF x))
    ⊞[1.0, 0.0]
  (r.x, r.fx, r.converged, r.iterations, r.evals)
```
```leanOutput circleFD
([0.707107,0.707107], ([0.000000,0.000000], (true, (7, 19))))
```

The steps match those with the AD Jacobian. Each call of the oracle now costs five calls of `F`.

## What Is Missing
%%%
tag := "root-finding-systems-missing"
%%%

{name}`Roots.newtonSystem` is the only method for systems. There is no Broyden or other
quasi-Newton method, no trust-region method (SciPy's default `hybr`), and no Newton–Krylov method
for large sparse systems: every step forms and factors a dense Jacobian, at $`O(n^3)`. Without a
Jacobian, the finite-difference Jacobian above is the workaround. The point type is `R^[I]`, so a
product or complex state has to be packed into one tensor.

## What Is Proved
%%%
tag := "root-finding-systems-spec"
%%%

With an invertible Jacobian everywhere and no damping (`maxDamping = 0`), every step solves the
Newton equation $`J(x_k)(x_{k+1} - x_k) = -F(x_k)`:

```lean (name := systemStep)
#check Roots.newtonSystem_step
```
```leanOutput systemStep
SciLean.Roots.newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI] [Fintype I] [DecidableEq I]
  (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Roots.Config ℝ)
  (hinv : ∀ (x : ℝ^[I]), IsUnit (Tensor.matrixEquiv (fjac x).2)) :
  ∃ xs,
    xs 0 = x0 ∧
      (∀ k < (Roots.newtonSystem fjac x0 cfg 0).iterations, (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
        (Roots.newtonSystem fjac x0 cfg 0).x = xs (Roots.newtonSystem fjac x0 cfg 0).iterations
```

Nothing is proved about the damped steps of the default `maxDamping = 10`, or about convergence.

# What Does Not Carry Over to Float
%%%
tag := "root-finding-float"
%%%

Every theorem above is at `R := ℝ`. The `Float64` run is not covered: not its rounding and not its
`NaN`s. The status reports what the run saw.

A sign change is not a root. At the pole of $`1/(x - 1)` Brent reports `.converged`, and only the
residual shows it:

```lean (name := pole)
#eval
  let r := Roots.findZero
    (fun x : Float64 => 1 / (x - 1)) 0 3
  (r.x, r.fx, r.status, r.iterations)
```
```leanOutput pole
(1.000000, -1099511627776.000000, SciLean.Roots.Status.converged, 42)
```

`brent_converged` excludes this case by its continuity hypothesis. A `Float64` function carries no
such hypothesis, so check `fx`.

A `NaN` at a point the run evaluates gives `.nonFinite`. `ROps.sqrt` is `NaN` at the end `-1`:

```lean (name := nanEnd)
#eval
  let r := Roots.findZero
    (fun x : Float64 => ROps.sqrt x - 1) (-1) 4
  (r.x, r.fx, r.status, r.iterations)
```
```leanOutput nanEnd
(-1.000000, NaN, SciLean.Roots.Status.nonFinite, 0)
```

The run sees only the points it evaluates. A function that is `NaN` on a part of the bracket the
run never visits can still return `.converged`.

A zero derivative stops Newton at once. $`x^2 - 2` from `0`:

```lean (name := zeroDeriv)
#eval
  let r := Roots.newton
    (fun x : Float64 => (x * x - 2, 2 * x)) 0
  (r.x, r.fx, r.status, r.iterations)
```
```leanOutput zeroDeriv
(0.000000, -2.000000, SciLean.Roots.Status.singular, 0)
```

At ℝ the recurrence would divide by zero there. `newton_eq_iterate` assumes `.maxIter`, which
excludes this run.

```lean -show
end RootFindingChapter
```
