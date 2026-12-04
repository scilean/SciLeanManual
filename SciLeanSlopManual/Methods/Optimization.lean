import VersoManual
import SciLean.Optimization
import SciLean.FiniteDifferences
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Optimization" =>
%%%
tag := "optimization"
%%%

The problem is that of SciPy's `minimize` and `minimize_scalar`: given $`f : ℝ^n → ℝ`, find a
local minimizer

$$`x^* = \operatorname{arg\,min}_x f(x),`

without constraints, or a minimizer of $`f : ℝ → ℝ` on an interval $`[a, b]`.

SciLean's minimizers are in `SciLean.Optimization`, namespace `SciLean.Optim`:

:::table +header
*
  * You have
  * Function
  * Point type
*
  * the value and the gradient
  * {name}`Optim.minimize` (L-BFGS or gradient descent)
  * any state `X`
*
  * the value and the gradient, a small problem
  * {name}`Optim.minimizeBFGS`
  * `R^[I]`
*
  * the value, the gradient and the Hessian
  * {name}`Optim.minimizeNewton`
  * `R^[I]`
*
  * the value only
  * {name}`Optim.nelderMead`
  * `R^[I]`
*
  * one variable on an interval
  * {name}`Optim.minimize1D` (Brent), {name}`Optim.goldenSection`
  * `R`
:::

All are generic in the scalar ({ref "generic-code"}[Generic code]), return an
{name}`Optim.Result` with an {name}`Optim.Status`, and never panic
({ref "conventions-results"}[Options and outcomes]). The oracle `fg` returns the value and the
gradient together ({ref "conventions-oracles"}[Oracles are closures]), and the state needs the
operations of {ref "conventions-states"}[States]. The gradient comes from NumLeanAD's `∇!`
({ref "computing-derivatives"}[Computing derivatives]) or from finite differences.

```lean -show
namespace OptimizationChapter
```

# Rosenbrock with an AD Gradient
%%%
tag := "optimization-rosenbrock"
%%%

SciPy's tutorial minimizes the Rosenbrock function in five variables,

$$`f(x) = \sum_{i=0}^{n-2} 100\,(x_{i+1} - x_i^2)^2 + (1 - x_i)^2,`

from $`x_0 = (1.3, 0.7, 0.8, 1.9, 1.2)`, with `method='BFGS'` and the gradient `jac=rosen_der`.
The minimizer is $`(1, …, 1)`, where $`f = 0`.

The objective is generic in `R` and in the size. NumLeanAD has no rule for `sum` or `mapSum`, so
the two sums are written as `dot` products of `⊞` tensors
({ref "ad-tensors-loops-missing"}[Operations without rules]). The attribute `@[autodiff x]`
generates the derivative rules of `rosen` ({ref "own-functions"}[Your own functions]):

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[autodiff x]
def rosen {n : Nat} (x : R^[n + 1]) : R :=
  let b := ⊞ (i : Fin n) =>
    x[i.succ] - x[i.castSucc] * x[i.castSucc]
  let a := ⊞ (i : Fin n) => 1 - x[i.castSucc]
  100 * b.dot b + a.dot a
```

The oracle pairs the value with the gradient from `∇!`:

```lean
def rosenFg {n : Nat} (x : R^[n + 1]) : R × R^[n + 1] :=
  (rosen x, ∇! (x' := x), rosen x')

end Generic
```
```lean (name := printRosenFg)
#print rosenFg
```
```leanOutput printRosenFg
def OptimizationChapter.rosenFg : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n + 1] → R × R^[n + 1] :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  (rosen x,
    have x := rosen.revDerivUpdate x;
    have dF := x.2;
    have dx := dF 1 0;
    dx)
```

The gradient calls the program `rosen.revDerivUpdate` that the attribute generated: one forward
pass and one reverse pass. At the starting point it agrees with central differences
({name}`FinDiff.Derivatives.gradient`):

```lean
def x₀ : Float64^[5] := ⊞[1.3, 0.7, 0.8, 1.9, 1.2]
def ones : Float64^[5] := ⊞[1.0, 1, 1, 1, 1]
```
```lean (name := gradAtStart)
#eval ((rosenFg x₀).2,
  FinDiff.Derivatives.gradient rosen x₀)
```
```leanOutput gradAtStart
([515.400000,-285.400000,-341.600000,2085.400000,-482.000000], [515.400000,-285.400000,-341.600000,2085.400000,-482.000000])
```

The call is {name}`Optim.minimize` with the defaults: L-BFGS with a strong Wolfe line search,
`gtol = 1e-8`:

```lean
def rosenMin : Optim.Result Float64 (Float64^[5]) :=
  Optim.minimize rosenFg x₀
```
```lean (name := rosenMinEval)
#eval (rosenMin.status, rosenMin.iterations, rosenMin.evals)
```
```leanOutput rosenMinEval
(SciLean.Optim.Status.converged, 39, 52)
```
```lean (name := rosenMinX)
#eval rosenMin.x
```
```leanOutput rosenMinX
[1.000000,1.000000,1.000000,1.000000,1.000000]
```

`iterations` counts accepted steps, `evals` the calls of `rosenFg`, including rejected trials of
the line search. A tensor has no `Repr`, so `x` is printed on its own
({ref "conventions-states"}[States]). Six digits hide the error. Scaled by `10¹⁰`, the distance
from the minimizer is `1.6 · 10⁻¹⁰`:

```lean (name := rosenMinErr)
#eval (RNorm.rnorm (rosenMin.x - ones) : Float64) * 1e10
```
```leanOutput rosenMinErr
1.609321
```

The same program runs at `Float32`:

```lean (name := rosenMin32)
#eval
  let r := Optim.minimize rosenFg
    (⊞[1.3, 0.7, 0.8, 1.9, 1.2] : Float32^[5])
  (r.status, r.iterations, r.evals)
```
```leanOutput rosenMin32
(SciLean.Optim.Status.converged, 38, 51)
```

## What Is Proved
%%%
tag := "optimization-rosenbrock-spec"
%%%

The theorems are in `SciLean/Optimization/Spec.lean`, at `R := ℝ` and on any state with the laws
of a module ({ref "conventions-specs"}[Reading the specs]). A `.converged` result with the `ftol`
and `xtol` tests off has a small gradient, measured in `norm₂`:

```lean (name := minimizeConverged)
#check Optim.minimize_converged
```
```leanOutput minimizeConverged
SciLean.Optim.minimize_converged {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
  [RNorm X ℝ] [LawfulRNormInner ℝ X] (fg : X → ℝ × X) (x0 : X) (method : Optim.Method ℝ) (cfg : Optim.Config ℝ)
  (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) (h : (Optim.minimize fg x0 method cfg).status = Optim.Status.converged) :
  NumLean.norm₂ ℝ (fg (Optim.minimize fg x0 method cfg).x).2 ≤ cfg.gtol
```

The bound is on `(fg x).2`, the gradient the oracle returns, not on the true gradient. With the
AD oracle at ℝ the two are equal. The theorem says nothing about the distance to a minimizer: a
small gradient also holds at a saddle point ({ref "optimization-float"}[below]).

With either line search that tests the Armijo condition, the values never increase along the
iterates:

```lean (name := minimizeAntitone)
#check Optim.minimize_antitone
```
```leanOutput minimizeAntitone
SciLean.Optim.minimize_antitone {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
  [RNorm X ℝ] (fg : X → ℝ × X) (x0 : X) (method : Optim.Method ℝ) (cfg : Optim.Config ℝ)
  (hls : method.lineSearch.Armijo) :
  ∃ xs,
    xs 0 = x0 ∧
      (∀ k < (Optim.minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
        (Optim.minimize fg x0 method cfg).x = xs (Optim.minimize fg x0 method cfg).iterations
```

`minimize_f` says that the reported `f` is `(fg x).1` at the returned point. `minimizeBFGS_f`,
`minimizeBFGS_antitone` and `minimizeBFGS_converged` are the same statements for
{name}`Optim.minimizeBFGS`, at `ℝ^[I]`, the last one with `gradient f` in place of the oracle.

# A Finite-Difference Oracle
%%%
tag := "optimization-fd"
%%%

Without NumLeanAD, the gradient comes from central differences. Each call of the oracle then
costs `1 + 2 n` calls of `rosen`:

```lean
def rosenFgFD (x : Float64^[5]) : Float64 × Float64^[5] :=
  (rosen x, FinDiff.Derivatives.gradient rosen x)

def rosenMinFD : Optim.Result Float64 (Float64^[5]) :=
  Optim.minimize rosenFgFD x₀
```
```lean (name := fdEval)
#eval (rosenMinFD.status, rosenMinFD.iterations,
  rosenMinFD.evals)
```
```leanOutput fdEval
(SciLean.Optim.Status.converged, 39, 52)
```

The run takes the same number of steps, and its 52 calls of the oracle are `52 · 11 = 572` calls
of `rosen`. The final point is less accurate. The errors of the AD run and of the
finite-difference run, scaled by `10¹⁰`:

```lean (name := fdErr)
#eval
  ((RNorm.rnorm (rosenMin.x - ones) : Float64) * 1e10,
   (RNorm.rnorm (rosenMinFD.x - ones) : Float64) * 1e10)
```
```leanOutput fdErr
(1.609321, 237.145723)
```

:::table +header
*
  * Oracle
  * Iterations
  * Calls of the oracle
  * Calls of `rosen`
  * Error
*
  * `∇!`
  * 39
  * 52
  * 52, plus 52 reverse passes
  * `1.6 · 10⁻¹⁰`
*
  * central differences
  * 39
  * 52
  * 572
  * `2.4 · 10⁻⁸`
:::

The difference gradient has an error of about `3 · 10⁻⁸` near the minimum, above the default
`gtol = 1e-8`. At `(1, …, 1)`, where the true gradient is zero, its norm is (scaled by `10¹⁰`):

```lean (name := fdNoise)
#eval (RNorm.rnorm (rosenFgFD ones).2 : Float64) * 1e10
```
```leanOutput fdNoise
293.346956
```

The run still reported `.converged`, because the stopping test reads the oracle's gradient, and
the noise happened to fall below `gtol` at the last point. The true gradient there is `3 · 10⁻⁸`,
three times `gtol`. The oracle's gradient and the AD gradient at the final point:

```lean (name := fdTrueGrad)
#eval
  let x := rosenMinFD.x
  ((RNorm.rnorm (rosenFgFD x).2 : Float64) * 1e10,
   (RNorm.rnorm (rosenFg x).2 : Float64) * 1e10)
```
```leanOutput fdTrueGrad
(59.911812, 299.984671)
```

This is the case of `minimize_converged`: it bounds `(fg x).2`, whatever `fg` computes. With a
difference oracle, set `gtol` well above the noise, as `1e-5`:

```lean (name := fdLoose)
#eval
  let r := Optim.minimize rosenFgFD x₀ .lbfgs
    { gtol := 1e-5 }
  (r.status, r.iterations, r.evals,
   (RNorm.rnorm (r.x - ones) : Float64) * 1e10)
```
```leanOutput fdLoose
(SciLean.Optim.Status.converged, 37, 50, 950.061382)
```

Below the noise, the line search runs out of descent and the run ends with `.lineSearchFailed`,
at the same point as before:

```lean (name := fdTight)
#eval
  let r := Optim.minimize rosenFgFD x₀ .lbfgs
    { gtol := 1e-12 }
  (r.status, r.iterations, r.evals,
   (RNorm.rnorm (r.x - ones) : Float64) * 1e10)
```
```leanOutput fdTight
(SciLean.Optim.Status.lineSearchFailed, 39, 83, 237.145723)
```

The AD oracle has no such floor. With `gtol = 1e-20` it reaches the minimizer exactly, where the
gradient is exactly zero:

```lean (name := adTight)
#eval
  let r := Optim.minimize rosenFg x₀ .lbfgs
    { gtol := 1e-20 }
  let err : Float64 := RNorm.rnorm (r.x - ones)
  (r.status, r.iterations, r.evals, err == 0)
```
```leanOutput adTight
(SciLean.Optim.Status.converged, 45, 59, true)
```

# Methods and Line Searches
%%%
tag := "optimization-methods"
%%%

{name}`Optim.minimize` takes an {name}`Optim.Method`, and each method an
{name}`Optim.LineSearch`:

:::table +header
*
  * Value
  * Meaning
*
  * `.lbfgs (memory := 10) (ls := .strongWolfe)`
  * limited-memory BFGS, the default; SciPy's `L-BFGS-B` without bounds
*
  * `.gradientDescent (ls := .backtracking)`
  * steepest descent
*
  * `.strongWolfe (c₁ := 1e-4) (c₂ := 0.9)`
  * the strong Wolfe conditions, at most 60 trials
*
  * `.backtracking (c₁ := 1e-4) (ρ := 0.5)`
  * the Armijo condition, trying the steps `1, ρ, ρ², …`
*
  * `.fixed α`
  * the step `α`, untested
:::

The memory of L-BFGS and the line search change the run:

```lean (name := lbfgsVariants)
#eval
  let r₃ := Optim.minimize rosenFg x₀ (.lbfgs 3)
  let rb := Optim.minimize rosenFg x₀
    (.lbfgs (ls := .backtracking))
  ((r₃.status, r₃.iterations, r₃.evals),
   (rb.status, rb.iterations, rb.evals))
```
```leanOutput lbfgsVariants
((SciLean.Optim.Status.converged, 58, 75), SciLean.Optim.Status.converged, 37, 48)
```

Gradient descent is slow in the Rosenbrock valley. After the default 1000 steps it is far from
the minimum, with `f ≈ 3.95`. With memory `0`, L-BFGS is steepest descent too:

```lean (name := gdSlow)
#eval
  let gd := Optim.minimize rosenFg x₀ .gradientDescent
  let l₀ := Optim.minimize rosenFg x₀ (.lbfgs 0)
  ((gd.status, gd.iterations, gd.evals, gd.f),
   (l₀.status, l₀.iterations, l₀.evals, l₀.f))
```
```leanOutput gdSlow
((SciLean.Optim.Status.maxIter, 1000, 9763, 3.949938), SciLean.Optim.Status.maxIter, 1000, 8360, 3.956307)
```

{name}`Optim.minimizeBFGS` keeps the dense inverse Hessian, `O(n²)` memory, and needs a point of
type `R^[I]`. It is SciPy's `method='BFGS'`:

```lean (name := bfgsEval)
#eval
  let r := Optim.minimizeBFGS rosenFg x₀
  (r.status, r.iterations, r.evals)
```
```leanOutput bfgsEval
(SciLean.Optim.Status.converged, 42, 53)
```

## A Fixed Step
%%%
tag := "optimization-methods-fixed"
%%%

`.gradientDescent (.fixed α)` is the textbook recurrence $`x_{k+1} = x_k - α ∇f(x_k)`, with no
test. With `α = 10⁻³` it makes progress, one call of the oracle per step:

```lean (name := fixedSmall)
#eval
  let r := Optim.minimize rosenFg x₀
    (.gradientDescent (.fixed 1e-3))
  (r.status, r.iterations, r.evals, r.f)
```
```leanOutput fixedSmall
(SciLean.Optim.Status.maxIter, 1000, 1001, 0.084933)
```

With all tolerances off, the result is that recurrence iterated `maxIter` times:

```lean (name := gdFixedEq)
#check Optim.minimize_gradientDescent_fixed_eq
```
```leanOutput gdFixedEq
SciLean.Optim.minimize_gradientDescent_fixed_eq {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [Inner ℝ X] [RNorm X ℝ] (fg : X → ℝ × X) (x0 : X) (α : ℝ) (cfg : Optim.Config ℝ) (hg : cfg.gtol = 0)
  (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
  (Optim.minimize fg x0 (Optim.Method.gradientDescent (Optim.LineSearch.fixed α)) cfg).x =
    (fun x => x - α • (fg x).2)^[cfg.maxIter] x0
```

On a convex function with an `L`-Lipschitz gradient and `α ≤ 1/L`, the recurrence converges at the
rate `O(1/k)` in the value. The theorem is about the recurrence, so together with the one above it
covers the fixed-step run:

```lean (name := gdRate)
#check Optim.gdStep_rate
```
```leanOutput gdRate
SciLean.Optim.gdStep_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [NumLean.AdjointSpace ℝ X]
  (f : X → ℝ) (g : X → X) (hg : ∀ (x v : X), HasDerivAt (fun t => f (x + t • v)) (inner ℝ (g x) v) 0)
  (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
  (hL : ∀ (x y : X), NumLean.norm₂ ℝ (g x - g y) ≤ ↑L * NumLean.norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / ↑L)
  (z : X) (hz : ∀ (x : X), f z ≤ f x) (x0 : X) (k : ℕ) (hk : 0 < k) :
  f ((fun x => x - α • g x)^[k] x0) - f z ≤ NumLean.norm₂ ℝ (x0 - z) ^ 2 / (2 * α * ↑k)
```

The Rosenbrock function is not convex, and no rate is proved for L-BFGS or for the line searches.

# Newton's Method
%%%
tag := "optimization-newton"
%%%

{name}`Optim.minimizeNewton` takes the Hessian as well, `fgh x = (f x, ∇f x, ∇²f x)`, and solves
$`∇^2 f(x)\, d = -∇f(x)` by LU at every step. It plays the part of SciPy's `Newton-CG` with
`hess`, with a dense direct solve in place of conjugate gradients.

NumLeanAD has no second derivatives. The Hessian is the derivative of the gradient program, and
differentiating that program fails, because the generated `rosen.revDerivUpdate` has no rule of
its own. Forward over reverse, for the Hessian-vector product:

```lean +error (name := noHessian)
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def rosenHv {n : Nat} (x v : R^[n + 1]) : R^[n + 1] :=
  (∂>! (x' := x; v), (∇! (y := x'), rosen y)).2

end Generic
```
```leanOutput noHessian
failed to transform
  fwdFDeriv R fun x' =>
    have x := rosen.revDerivUpdate x';
    have dF := x.2;
    have dx := dF 1 0;
    dx
data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  (rosen.revDerivUpdate x').2 1 0
  Prod.snd.arg_self.HasFwdFDeriv_proj_rule: premise hg on rosen.revDerivUpdate x': no rule for @rosen.revDerivUpdate
```

The block also reports the `assuming` error that follows every stopped derivative
({ref "computing-derivatives-assuming"}[What assuming lawful does]). The workaround is the
Jacobian of the AD gradient by central differences,
{name}`FinDiff.Derivatives.jacobian`, at `2 n` gradient calls per Hessian:

```lean
def rosenFgh (x : Float64^[5]) :
    Float64 × Float64^[5] × Float64^[5, 5] :=
  let (v, g) := rosenFg x
  (v, g,
   FinDiff.Derivatives.jacobian (fun y => (rosenFg y).2) x)

def rosenNewton : Optim.Result Float64 (Float64^[5]) :=
  Optim.minimizeNewton rosenFgh x₀
```
```lean (name := newtonEval)
#eval
  let err : Float64 := RNorm.rnorm (rosenNewton.x - ones)
  (rosenNewton.status, rosenNewton.iterations,
   rosenNewton.evals, err == 0)
```
```leanOutput newtonEval
(SciLean.Optim.Status.converged, 22, 28, true)
```

Newton reaches the minimizer exactly, in 22 steps and 28 calls of `rosenFgh`. Each call costs
eleven gradients, so the run is not cheaper than L-BFGS. The
default line search is `.backtracking`, and a direction that does not descend is replaced by the
negative gradient.

With `.fixed 1` and an invertible Hessian everywhere, every step solves the Newton system:

```lean (name := newtonStep)
#check Optim.minimizeNewton_step
```
```leanOutput newtonStep
SciLean.Optim.minimizeNewton_step {I : Type} {nI : ℕ} [IndexType I nI] [Fintype I] [DecidableEq I]
  (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Optim.Config ℝ)
  (hinv : ∀ (x : ℝ^[I]), IsUnit (Tensor.matrixEquiv (fgh x).2.2)) :
  ∃ xs αs,
    xs 0 = x0 ∧
      (∀ k < (Optim.minimizeNewton fgh x0 (Optim.LineSearch.fixed 1) cfg).iterations,
          (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
        (Optim.minimizeNewton fgh x0 (Optim.LineSearch.fixed 1) cfg).x =
          xs (Optim.minimizeNewton fgh x0 (Optim.LineSearch.fixed 1) cfg).iterations
```

Nothing is proved about the damped steps of the default line search, or about convergence.

# Nelder–Mead
%%%
tag := "optimization-nelder-mead"
%%%

{name}`Optim.nelderMead` needs only the value. Its stopping test differs from that of the
gradient methods: the simplex must be no wider than `xtol` (max norm), and its values no further
apart than `ftol`, both absolute. The defaults are `xtol = ftol = 1e-4`:

```lean (name := nmDefault)
#eval
  let r := Optim.nelderMead rosen x₀
  (r.status, r.iterations, r.evals,
   (RNorm.rnorm (r.x - ones) : Float64))
```
```leanOutput nmDefault
(SciLean.Optim.Status.converged, 296, 478, 0.000076)
```

The point is within `8 · 10⁻⁵` of the minimizer. SciPy's tutorial asks for `xatol=1e-8`. The
tolerances are fields of the `cfg` argument:

```lean (name := nmTight)
#eval
  let r := Optim.nelderMead rosen x₀
    (cfg := { xtol := 1e-8, ftol := 1e-8 })
  (r.status, r.iterations, r.evals,
   (RNorm.rnorm (r.x - ones) : Float64) * 1e10)
```
```leanOutput nmTight
(SciLean.Optim.Status.converged, 402, 667, 63.097256)
```

The error is `6.3 · 10⁻⁹`, after 667 calls of `rosen`, against 52 calls of the AD oracle for
`1.6 · 10⁻¹⁰` with L-BFGS.

The defaults `1e-4` belong to the default value of `cfg`, not to the fields of
{name}`Optim.Config`, whose own defaults are `xtol = ftol = 0`. A `cfg` that sets only `maxIter`
turns both tests off, and the run never converges:

```lean (name := nmNoTol)
#eval
  let r := Optim.nelderMead rosen x₀
    (cfg := { maxIter := 1000 })
  (r.status, r.iterations, r.evals)
```
```leanOutput nmNoTol
(SciLean.Optim.Status.maxIter, 1000, 4040)
```

Set `xtol`, `ftol` and `maxIter` together. Nothing is proved about Nelder–Mead.

# One Variable
%%%
tag := "optimization-1d"
%%%

SciPy's `minimize_scalar` example is $`f(x) = (x - 2)\, x\, (x + 2)^2`, with a local minimum at
$`z = (1 + \sqrt{17})/4 ≈ 1.2808`. {name}`Optim.minimize1D` is Brent's method on an interval, as
`minimize_scalar(method='bounded')`:

```lean
def quartic (x : Float64) : Float64 :=
  (x - 2) * x * ((x + 2) * (x + 2))

def zQuartic : Float64 := (1 + ROps.sqrt 17) / 4
```
```lean (name := min1D)
#eval
  let r := Optim.minimize1D quartic 0 3
  (r.status, r.x, r.iterations, r.evals,
   (r.x - zQuartic) * 1e10)
```
```leanOutput min1D
(SciLean.Optim.Status.converged, 1.280776, 12, 13, 0.432321)
```

The error is `4.3 · 10⁻¹¹`, after 13 calls of `f`.

The tolerances are arguments, not a `Config`: `xtol` and `rtol` (both `1e-8`) and `maxIter`. The
point is a scalar, so `minimize1D` is also the workaround for the missing `Inner` at a bare
scalar ({ref "conventions-states"}[States]).

{name}`Optim.goldenSection` shrinks the bracket by `1/φ` per step, whatever `f` does:

```lean (name := golden)
#eval
  let r := Optim.goldenSection quartic 0 3
  (r.status, r.x, r.iterations, r.evals)
```
```leanOutput golden
(SciLean.Optim.Status.converged, 1.280776, 39, 41)
```

On an interval with two local minima either may come out. `f` also has the local minimum `0`
at `-2`, and both `[-3, 3]` and `[-5, 3]` contain both minima:

```lean (name := twoMinima)
#eval
  ((Optim.minimize1D quartic (-3) 3).x,
   (Optim.minimize1D quartic (-5) 3).x,
   (Optim.goldenSection quartic (-5) 3).x)
```
```leanOutput twoMinima
(1.280776, -2.000000, -2.000000)
```

On `[-5, 3]` both methods return `-2`, where `f = 0`, and miss the lower minimum `f ≈ -9.91`.

## What Is Proved
%%%
tag := "optimization-1d-spec"
%%%

Both theorems assume that `f` is strictly unimodal on the interval: strictly decreasing up to `z`
and strictly increasing after it.

```lean (name := unimodal)
#print Optim.StrictUnimodalOn
```
```leanOutput unimodal
def SciLean.Optim.StrictUnimodalOn : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop :=
fun f a b z => z ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a z) ∧ StrictMonoOn f (Set.Icc z b)
```

A `.converged` result of {name}`Optim.minimize1D` is within its tolerance of `z`:

```lean (name := min1DSpec)
#check Optim.minimize1D_converged
```
```leanOutput min1DSpec
SciLean.Optim.minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b) (hu : Optim.StrictUnimodalOn f a b z)
  (xtol rtol : ℝ) (maxIter : ℕ) (h : (Optim.minimize1D f a b xtol rtol maxIter).status = Optim.Status.converged) :
  |(Optim.minimize1D f a b xtol rtol maxIter).x - z| ≤ xtol + rtol * |(Optim.minimize1D f a b xtol rtol maxIter).x|
```

The golden-section point is within `(b - a) / φ^k` of `z` after `k` steps, whatever the status:

```lean (name := goldenSpec)
#check Optim.goldenSection_error_le
```
```leanOutput goldenSpec
SciLean.Optim.goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b) (hu : Optim.StrictUnimodalOn f a b z)
  (xtol rtol : ℝ) (maxIter : ℕ) :
  |(Optim.goldenSection f a b xtol rtol maxIter).x - z| ≤
    (b - a) / ((1 + √5) / 2) ^ (Optim.goldenSection f a b xtol rtol maxIter).iterations
```

On `[-3, 3]` the quartic is not unimodal, and neither theorem applies.

# What Is Missing
%%%
tag := "optimization-missing"
%%%

There are no constraints or bounds (SciPy's `L-BFGS-B` bounds, `SLSQP`, `trust-constr`), no
least-squares solver (`least_squares`, Levenberg–Marquardt), no trust-region method, no
Newton–CG with Hessian-vector products, and no global or stochastic method. A nonlinear
least-squares problem is minimized as $`\tfrac12 \|r(x)\|^2` with {name}`Optim.minimize`.
{name}`Optim.minimizeNewton` forms and factors a dense Hessian at every step, at $`O(n^3)`.

# What Does Not Carry Over to Float
%%%
tag := "optimization-float"
%%%

The theorems are at `R := ℝ`. At `Float64` the status reports what the run saw.

`.converged` is a gradient test, and a saddle point passes it. $`x_0^2 - x_1^2` from `(1, 0)`
reaches the saddle `(0, 0)` in one step:

```lean
def saddle : Optim.Result Float64 (Float64^[2]) :=
  Optim.minimize
    (fun x => (x[0] * x[0] - x[1] * x[1],
               ⊞[2 * x[0], -2 * x[1]]))
    ⊞[1.0, 0.0]
```
```lean (name := saddleEval)
#eval (saddle.status, saddle.iterations, saddle.f)
```
```leanOutput saddleEval
(SciLean.Optim.Status.converged, 1, 0.000000)
```

This holds at ℝ too: `minimize_converged` bounds the gradient only.

A wrong gradient gives `.lineSearchFailed`. With the sign flipped, no step along the direction
decreases `f`, and the run stops at the start:

```lean (name := wrongGrad)
#eval
  let r := Optim.minimize
    (fun x => let (v, g) := rosenFg x; (v, -g)) x₀
  (r.status, r.iterations, r.evals)
```
```leanOutput wrongGrad
(SciLean.Optim.Status.lineSearchFailed, 0, 32)
```

{name}`Optim.Status` has no `nonFinite`. A fixed step that is too long diverges to `NaN`, and the
run reports `.maxIter` after all its steps:

```lean (name := fixedNaN)
#eval
  let r := Optim.minimize rosenFg x₀
    (.gradientDescent (.fixed 1e-2)) { maxIter := 20 }
  (r.status, r.iterations, r.f)
```
```leanOutput fixedNaN
(SciLean.Optim.Status.maxIter, 20, NaN)
```

Check `r.f` as well as the status when the step is fixed. `minimize_gradientDescent_fixed_eq`
describes the same run at ℝ, where every iterate is a real number, however large.

With a line search, rounding near the minimum can end a run with `.lineSearchFailed` at a good
point, as the difference oracle did above with `gtol = 1e-12`. A `gtol` below the accuracy of the
gradient asks for this.

```lean -show
end OptimizationChapter
```
