import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Conventions" =>
%%%
tag := "conventions"
%%%

SciLean is a library of numerical methods: root finding, quadrature, interpolation, optimization,
linear algebra, ODEs and finite differences. Every function is generic in the scalar `R`, through
the binder of {ref "generic-code"}[Generic code]. It runs at `Float64`. Its theorems are stated
about the same function at `R := ℝ`.

The areas share four conventions, which this chapter sets out once: how options and outcomes are
passed, how the problem is passed, which operations a state needs, and how the theorems read. The
source is the module docstring of `SciLean.Basic`. The later chapters of this part use the
conventions without repeating them.

Each area has the same layout. `Types` holds the options and results, `Basic` or a topic file the
functions, and `Spec` or `…Spec` the theorems. Everything under `Internal/` is implementation.

```lean -show
namespace ConventionsChapter
```

# Options and Outcomes
%%%
tag := "conventions-results"
%%%

Each area that iterates has three types of its own: `Config` for the options, `Result` for what a
call returns, and `Status` for why it stopped. There is no common solver abstraction. Each
`Status` lists only the outcomes its area can produce.

## Config

A `Config` is a structure whose fields all have defaults. The root finders read four:

```lean (name := rootsConfig)
#print Roots.Config
```
```leanOutput rootsConfig
structure SciLean.Roots.Config (R : Type) {Rs : Type} [RealModelOps R Rs] : Type
number of parameters: 3
fields:
  SciLean.Roots.Config.xtol : R :=
    0
  SciLean.Roots.Config.rtol : R :=
    1e-12
  SciLean.Roots.Config.ftol : R :=
    0
  SciLean.Roots.Config.maxIter : ℕ :=
    100
constructor:
  SciLean.Roots.Config.mk {R Rs : Type} [RealModelOps R Rs] (xtol rtol ftol : R) (maxIter : ℕ) : Roots.Config R
```

A solver takes the config as an optional argument after the problem. Without it the defaults
apply. A call that passes one names only the fields it changes, as in `{ ftol := 1e-14 }`
({ref "conventions-oracles"}[below]):

```lean
def sqrt2 : Roots.Result Float64 :=
  Roots.findZero (fun x => x * x - 2) 1 2
```

The defaults are written as scientific literals at the generic `R`, so `1e-12` is a default of
every scalar.

## Result and Status

A `Result` carries the point, the outcome and the counts. For root finding these are the point
`x`, the residual `fx`, the `status`, the number of `iterations` and the number of `evals` of the
function:

```lean (name := sqrt2Eval)
#eval (sqrt2.status, sqrt2.x, sqrt2.iterations, sqrt2.evals)
```
```leanOutput sqrt2Eval
(SciLean.Roots.Status.converged, 1.414214, 24, 26)
```

:::table +header
*
  * Area
  * `Status`
  * Success
*
  * Root finding
  * `converged`, `maxIter`, `noBracket`, `nonFinite`, `singular`
  * `converged`
*
  * Quadrature
  * `converged`, `maxSubintervals`
  * `converged`
*
  * Optimization
  * `converged`, `maxIter`, `lineSearchFailed`, `singular`
  * `converged`
*
  * Linear algebra (iterative)
  * `converged`, `maxIter`, `breakdown`
  * `converged`
*
  * ODE
  * `success`, `event`, `maxSteps`, `stepTooSmall`, `nonFinite`
  * `success`
*
  * Finite differences
  * `converged`, `maxLevels`, `stepTooSmall`
  * `converged`
:::

Each `Result` has a `Bool` accessor for the success outcome: `converged`, or `succeeded` for ODEs
and numerical derivatives. Interpolation has no `Status`, since it cannot fail this way. The
direct solvers of linear algebra (LU, Cholesky, the tridiagonal solve) return an `Option`.

## Check the Status First

A solver reports failure in `status`, never by a panic. The other fields are filled in either way,
with the last point the method reached. A program that reads `x` without the status reads that
point.

`x² + 1` has no root in `[0, 1]`. {name}`Roots.findZero` finds no sign change, reports
`noBracket`, and returns the first end of the interval:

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

`noRoot.x` is `0`, a finite number of the right type with nothing wrong about it except that it is
not a root.

An ODE solver that runs out of steps returns the state at the time it reached, not at `t1`. The
Lotka–Volterra system on `[0, 15]` with a limit of 50 steps:

```lean
def lotkaVolterra : ODE.Result Float64 (Float64^[2]) :=
  ODE.solve
    (fun _ u =>
      ⊞[1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]])
    0 15 ⊞[10.0, 5.0] .dopri5
    { rtol := 1e-8, atol := 1e-8, maxSteps := 50 }
```
```lean (name := lvEval)
#eval (lotkaVolterra.succeeded, lotkaVolterra.t,
  lotkaVolterra.steps)
```
```leanOutput lvEval
(false, 1.370292, 49)
```

`lotkaVolterra.x` is the state at `t ≈ 1.37`. A caller that took it for the state at `15` would
get no warning.

The pattern is a `match` on the status, with the failure carried on:

```lean
def rootOf (r : Roots.Result Float64) :
    Except String Float64 :=
  match r.status with
  | .converged => .ok r.x
  | s => .error s!"no root: {repr s} at x = {r.x}"
```
```lean (name := rootOfEval)
#eval (rootOf sqrt2, rootOf noRoot)
```
```leanOutput rootOfEval
(Except.ok 1.414214, Except.error "no root: SciLean.Roots.Status.noBracket at x = 0.000000")
```

`converged` is a statement about the stopping test, not about the answer. The docstring of each
`Status` constructor says what it does and does not imply; a `converged` Newton run, for example,
can have passed the step test with a large residual. The theorems of
{ref "conventions-specs"}[Reading the specs] say exactly what a status implies at ℝ.

# Oracles Are Closures
%%%
tag := "conventions-oracles"
%%%

The problem is passed as a plain Lean function, an *oracle*. There is no problem object and no
registration. A method that needs a derivative takes the value and the derivative from one
function, so the two can share work:

:::table +header
*
  * Name
  * Type
  * Used by
*
  * `f`
  * `R → R`
  * bracketing root finders, quadrature, `minimize1D`
*
  * `fdf`
  * `R → R × R`, the value and the derivative
  * `Roots.newton`
*
  * `fjac`
  * `R^[I] → R^[I] × R^[I, I]`, the residual and the Jacobian
  * `Roots.newtonSystem`
*
  * `fg`
  * `X → R × X`, the value and the gradient
  * `Optim.minimize`, `Optim.minimizeBFGS`
*
  * `fgh`
  * `R^[I] → R × R^[I] × R^[I, I]`, value, gradient, Hessian
  * `Optim.minimizeNewton`
*
  * `f`
  * `R → X → X`, the right-hand side `f t x`
  * `ODE.solve` and the other ODE solvers
*
  * `A`
  * `X → X`, the operator
  * `LinearAlgebra.cg`, `LinearAlgebra.gmres`
:::

The signatures show them as ordinary arguments:

```lean (name := newtonSig)
#check @Roots.newton
```
```leanOutput newtonSig
@Roots.newton : {R Rs : Type} →
  [inst : RealModelOps R Rs] → (R → R × R) → R → optParam (Roots.Config R) { } → Roots.Result R
```

```lean (name := newtonSystemSig)
#check @Roots.newtonSystem
```
```leanOutput newtonSystemSig
@Roots.newtonSystem : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {I : Type} →
      {nI : ℕ} →
        [inst_1 : IndexType I nI] →
          (R^[I] → R^[I] × R^[I, I]) → R^[I] → optParam (Roots.Config R) { } → optParam ℕ 10 → Roots.Result (R^[I])
```

`log 2` by Newton on `eˣ - 2`. The value and the derivative share one `exp`:

```lean
def logTwo : Roots.Result Float64 :=
  Roots.newton (fun x => let e := Float.exp x; (e - 2, e)) 0
    { ftol := 1e-14 }
```
```lean (name := logTwoEval)
#eval (logTwo.status, logTwo.x, logTwo.iterations,
  logTwo.evals)
```
```leanOutput logTwoEval
(SciLean.Roots.Status.converged, 0.693147, 6, 7)
```

`evals` counts calls of the oracle. A call that returns the value and the derivative together
counts once.

Data enters an oracle by closure. The cube root of `c` closes over `c`:

```lean
def cbrt (c : Float64) : Roots.Result Float64 :=
  Roots.newton (fun x => (x * x * x - c, 3 * x * x)) 1
    { ftol := 1e-12 }
```
```lean (name := cbrtEval)
#eval ((cbrt 2).x, (cbrt 27).x, (cbrt 27).status)
```
```leanOutput cbrtEval
(1.259921, 3.000000, SciLean.Roots.Status.converged)
```

SciLean computes no derivatives. The derivative in an oracle is written by hand, generated by
NumLeanAD ({ref "computing-derivatives"}[Computing derivatives]), or approximated by
`FinDiff.Derivatives` ({ref "finite-differences"}[Finite differences]). The method does not know
which. {ref "root-finding"}[Root finding] and {ref "optimization"}[Optimization] show all three.

# States
%%%
tag := "conventions-states"
%%%

The points of a minimizer, the states of an ODE solver and the iterates of a Krylov method have a
general type `X`. A signature lists the operation classes it uses, and nothing else. These are the
classes of {ref "generic-code-states"}[Operation classes on states]: `AddGroupOps`, `SMul`,
`Axpy`, `Inner`, `RNorm`, and `CopyInto` for the in-place forms. {name}`Optim.minimize` needs an
inner product for the gradient and a norm for the stopping test:

```lean (name := minimizeSig)
#check @Optim.minimize
```
```leanOutput minimizeSig
@Optim.minimize : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {X : Type} →
      [AddGroupOps X] →
        [SMul R X] →
          [Axpy R X] →
            [Inner R X] →
              [RNorm X R] →
                (X → R × X) →
                  X → optParam (Optim.Method R) Optim.Method.lbfgs → optParam (Optim.Config R) { } → Optim.Result R X
```

The classes hold at `R^[I]`, nested tensors, products and `Complex64^[I]` over `Float64`. A
minimizer over a pair runs unchanged. `(1, 2)` and `3` minimize the sum of squared distances:

```lean
def pairMin :
    Optim.Result Float64 (Float64^[2] × Float64^[1]) :=
  Optim.minimize
    (fun x =>
      let d := x.1 - ⊞[1.0, 2.0]
      let e := x.2 - ⊞[3.0]
      (inner Float64 d d + inner Float64 e e,
       (2.0 • d, 2.0 • e)))
    (0, 0)
```
```lean (name := pairMinEval)
#eval pairMin.status
```
```leanOutput pairMinEval
SciLean.Optim.Status.converged
```
```lean (name := pairMinX)
#eval pairMin.x
```
```leanOutput pairMinX
([1.000000,2.000000], [3.000000])
```

The one gap is `Inner` at a bare scalar. A scalar cannot be the point of {name}`Optim.minimize`:

```lean +error (name := scalarMin)
#check Optim.minimize
  (fun x : Float64 => ((x - 3) * (x - 3), 2 * (x - 3))) 0
```
```leanOutput scalarMin
failed to synthesize instance of type class
  Inner Float64 Float64

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The workaround is a vector of one entry, or {name}`Optim.minimize1D` on an interval:

```lean
def oneVar : Optim.Result Float64 (Float64^[1]) :=
  Optim.minimize
    (fun x => let d := x[0] - 3; (d * d, ⊞[2 * d])) 0
```
```lean (name := oneVarEval)
#eval oneVar.converged
```
```leanOutput oneVarEval
true
```
```lean (name := oneVarX)
#eval oneVar.x
```
```leanOutput oneVarX
[3.000000]
```

## `‖·‖₂`, Not `‖·‖`
%%%
tag := "conventions-rnorm"
%%%

Every norm a SciLean algorithm computes is `‖x‖₂` (`RNorm.rnorm`), the Euclidean norm of the
state, and every squared norm is `‖x‖₂²` (`RNorm.rnormSq`). Every norm statement on a general `X`
is in `‖x‖₂`, with `LawfulRNorm` or `LawfulRNormInner` linking it to the laws. Mathlib's `‖·‖` is
not used for states, because on a product it is the maximum norm
({ref "generic-code-products"}[Product states]). The pair `(3, 4)` has `‖·‖₂` 5:

```lean
def pair : Float64^[1] × Float64^[1] := (⊞[3.0], ⊞[4.0])
```
```lean (name := rnormPair)
#eval (‖pair‖₂ : Float64)
```
```leanOutput rnormPair
5.000000
```

Mathlib's norm of the same pair at ℝ is 4:

```lean
example : ‖((3 : ℝ), (4 : ℝ))‖ = 4 := by
  simp [Prod.norm_def]; norm_num
```

A stopping test `‖g‖₂ ≤ gtol` and a theorem in `‖g‖` would bound different numbers. For the
same reason `X` is never an `InnerProductSpace` in SciLean's statements. A `Normed…` argument
supplies only the topology, for continuity, derivatives and integrals. Statements at a fixed type
(`ℝ`, `ℝ^[I]`, `ℝ^[I, J]`) use `‖·‖`, which is the Euclidean norm there.

# Reading the Specs
%%%
tag := "conventions-specs"
%%%

The theorems of an area are in its `Spec` file: `SciLean/RootFinding/Spec.lean`,
`SciLean/ODE/Spec.lean`, and so on. With few exceptions ({ref "conventions-specs-float"}[below])
they are stated at `R := ℝ`. They cover the algorithm, not rounding or the `NaN` behaviour of
floats. A general state `X` appears at one of three levels of assumptions, and the sections of the
spec files are named after them:

:::table +header
*
  * Level
  * Assumes
  * Used for
*
  * `NumLeanOps`
  * the operation classes only
  * sizes, end points, agreement of the final-state and in-place forms
*
  * `Lawful`
  * `[AddCommGroup X] [Module ℝ X] [LawfulAxpy ℝ X]`, and `[LawfulRNorm X]` for error bounds
  * the formulas of an algorithm, error bounds in `‖·‖₂`
*
  * `Krylov`
  * a normed space with `[Inner ℝ X] [AdjointSpace ℝ X]`, and `[RNorm X ℝ] [LawfulRNormInner ℝ X]`
  * Krylov methods and optimization rates, in `‖·‖₂`
:::

`ℝ^[I]` satisfies every level. The `Lawful…` classes are separate from the operations because
rounded float norms break the laws ({ref "generic-code-states"}[Operation classes on states]).

The theorems are of three kinds.

## Status-Conditional Theorems
%%%
tag := "conventions-specs-status"
%%%

A status-conditional theorem says what a reported status implies. Brent's method that reports
`converged` on a continuous function with a sign change is within its tolerance of a root:

```lean (name := brentConverged)
#check @Roots.brent_converged
```
```leanOutput brentConverged
Roots.brent_converged : ∀ (f : ℝ → ℝ) (a b : ℝ) (cfg : Roots.Config ℝ),
  a ≤ b →
    f a * f b ≤ 0 →
      ContinuousOn f (Set.Icc a b) →
        (Roots.brent f a b cfg).status = Roots.Status.converged →
          ∃ x ∈ Set.Icc a b,
            f x = 0 ∧ |(Roots.brent f a b cfg).x - x| ≤ cfg.xtol + cfg.rtol * |(Roots.brent f a b cfg).x|
```

The hypothesis `(Roots.brent f a b cfg).status = .converged` is the status check of
{ref "conventions-results"}[Options and outcomes], as a premise. Without it the theorem says
nothing: after `maxIter` Brent's point is not covered. {name}`Optim.minimize` has the same form,
with the gradient bounded in `‖·‖₂`:

```lean (name := minimizeConverged)
#check @Optim.minimize_converged
```
```leanOutput minimizeConverged
@Optim.minimize_converged : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Module ℝ X] [inst_2 : Axpy ℝ X]
  [LawfulAxpy ℝ X] [inst_4 : Inner ℝ X] [inst_5 : RNorm X ℝ] [LawfulRNormInner ℝ X] (fg : X → ℝ × X) (x0 : X)
  (method : Optim.Method ℝ) (cfg : Optim.Config ℝ),
  cfg.ftol = 0 →
    cfg.xtol = 0 →
      (Optim.minimize fg x0 method cfg).status = Optim.Status.converged →
        ‖(fg (Optim.minimize fg x0 method cfg).x).2‖₂ ≤ cfg.gtol
```

## Textbook-Equality Theorems
%%%
tag := "conventions-specs-equality"
%%%

A textbook-equality theorem says that a function computes the formula of the textbook, on any
state with the laws of a module. The explicit midpoint step:

```lean (name := stepMidpoint)
#check @ODE.step_midpoint
```
```leanOutput stepMidpoint
@ODE.step_midpoint : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Module ℝ X] [inst_2 : Axpy ℝ X] [LawfulAxpy ℝ X]
  (f : ℝ → X → X) (t h : ℝ) (x : X), ODE.step ODE.Method.midpoint f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x)
```

The right-hand side is the formula `x + h f(t + h/2, x + (h/2) f(t, x))` as printed in a book.
The left-hand side is the program that runs at `Float64`.

## Error-Bound Theorems
%%%
tag := "conventions-specs-error"
%%%

An error-bound theorem bounds the distance of the result from the exact answer of the
mathematical problem. Bisection on a continuous function with a sign change is within
`(b - a) / 2^(k+1)` of a root after `k` halvings, whatever the status:

```lean (name := bisectionError)
#check @Roots.bisection_error_le
```
```leanOutput bisectionError
Roots.bisection_error_le : ∀ (f : ℝ → ℝ) (a b : ℝ) (cfg : Roots.Config ℝ),
  a ≤ b →
    f a * f b ≤ 0 →
      ContinuousOn f (Set.Icc a b) →
        ∃ x ∈ Set.Icc a b,
          f x = 0 ∧ |(Roots.bisection f a b cfg).x - x| ≤ (b - a) / 2 ^ ((Roots.bisection f a b cfg).iterations + 1)
```

Error bounds on a general state are in `‖·‖₂`, as in `ODE.solveFixed_error_le`, the `O(hᵖ)`
global error of a fixed-step Runge–Kutta method. Their hypotheses state the regularity of the
problem (a solution, a Lipschitz constant, a bound on the local error), and the theorem makes no
claim when they fail.

## What Does Not Carry Over to Float
%%%
tag := "conventions-specs-float"
%%%

The theorems are about the function at ℝ, where arithmetic is exact. At `Float64` the same
function rounds, a status test can pass or fail differently, and a `NaN` can appear. What does
carry over is the program: the function the theorem is about is the function that runs, not a
separate model of it.

Rounding bounds are the exception, not the rule. The one area with them is quadrature:
{name}`Quad.Rule.composite_rounding_integral_le` bounds the computed value of a composite rule at
any scalar with the standard model of arithmetic, in the constants of
{ref "finite-precision"}[Finite precision]. {ref "quadrature"}[Quadrature] shows it. The solvers
have no such bound.

```lean -show
end ConventionsChapter
```
