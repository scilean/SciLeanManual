import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Ordinary Differential Equations" =>
%%%
tag := "ode"
%%%

The problem is that of SciPy's `solve_ivp`: given $`f : ℝ × X → X` and $`x_0 ∈ X`, find
$`x : [t_0, t_1] → X` with

$$`x'(t) = f(t, x(t)), \qquad x(t_0) = x_0.`

SciLean's solvers are in `SciLean.ODE`, namespace `SciLean.ODE`. All are explicit Runge–Kutta
methods:

:::table +header
*
  * You need
  * Function
*
  * error-controlled steps, every accepted point (start here)
  * {name}`ODE.solve`
*
  * equal steps, no error control
  * {name}`ODE.solveFixed`
*
  * to stop where a function of the state changes sign
  * {name}`ODE.solveUntil`
*
  * the solution between the accepted points
  * {name}`ODE.Result.eval`
*
  * only the final state
  * {name}`ODE.solveFinal`, {name}`ODE.solveFixedFinal`, {name}`ODE.solveUntilFinal`
*
  * the same, without allocating per step
  * {name}`ODE.solveFinalInPlace`, {name}`ODE.solveFixedFinalInPlace`, {name}`ODE.solveUntilFinalInPlace`
*
  * one step, its error estimate, the acceptance test
  * {name}`ODE.step`, {name}`ODE.stepError`, {name}`ODE.errorNorm`
:::

The right-hand side is a closure `f t x` ({ref "conventions-oracles"}[Oracles are closures]). A
solver returns an {name}`ODE.Result` with an {name}`ODE.Status`, and never panics
({ref "conventions-results"}[Options and outcomes]). The state `X` is any type with
`[AddGroupOps X] [SMul R X] [Axpy R X]` ({ref "conventions-states"}[States]).

There are no implicit methods. SciPy's `Radau`, `BDF` and `LSODA` have no counterpart, so a stiff
problem runs only with very small steps ({ref "ode-float"}[below]), and differential-algebraic
equations are not covered.

```lean -show
namespace ODEChapter

/-- A number in scientific notation with two significant digits. -/
def sci (x : Float64) : String :=
  if x == 0 then "0" else
  let sign := if x < 0 then "-" else ""
  let a := Float.abs x
  let k := Float.floor (Float.log10 a)
  let d := (Float.round (a / Float.pow 10 k * 10)).toUInt64.toNat
  let (d, k) := if d ≥ 100 then (d / 10, k + 1) else (d, k)
  s!"{sign}{d / 10}.{d % 10}e{k.toInt64}"
```

Small errors print as `0.000000` at six decimals. This chapter prints them with a hidden helper
`sci`, in scientific notation with two significant digits.

# Adaptive Steps
%%%
tag := "ode-solve"
%%%

The harmonic oscillator $`x_0' = x_1`, $`x_1' = -x_0` from $`x(0) = (1, 0)` has the solution
$`x(t) = (\cos t, -\sin t)`:

```lean
def osc (_ : Float64) (x : Float64^[2]) : Float64^[2] :=
  ⊞[x[1], -x[0]]

/-- The distance of `x` from the exact state at `t`. -/
def oscErr (t : Float64) (x : Float64^[2]) : Float64 :=
  RNorm.rnorm (x - ⊞[ROps.cos t, -ROps.sin t])
```

{name}`ODE.solve` with the defaults, from `0` to `10`:

```lean
def oscDefault : ODE.Result Float64 (Float64^[2]) :=
  ODE.solve osc 0 10 ⊞[1.0, 0.0]
```
```lean (name := oscDefaultEval)
#eval (oscDefault.status, oscDefault.t, oscDefault.steps,
  oscDefault.evals)
```
```leanOutput oscDefaultEval
(SciLean.ODE.Status.success, 10.000000, 14, 86)
```

The method is Dormand–Prince 5(4), SciPy's `RK45`. `steps` counts the accepted steps, `evals`
the calls of `osc`, rejected steps included. The arrays `ts` and `xs` hold every accepted point,
`steps + 1` of them:

```lean (name := oscTs)
#eval oscDefault.ts
```
```leanOutput oscTs
#[0.000000, 0.000999, 0.010989, 0.110889, 0.760151, 1.693466, 2.681892, 3.662499, 4.577872, 5.577102, 6.535624,
  7.507322, 8.496476, 9.429490, 10.000000]
```

The first step is chosen from the scale of `x0` and `f t0 x0`, and the controller then grows it
tenfold per step until the error test bites.

## The Default Tolerances
%%%
tag := "ode-solve-defaults"
%%%

The defaults of {name}`ODE.Config` are those of `solve_ivp`, `rtol = 1e-3` and `atol = 1e-6`:

```lean (name := odeConfig)
#print ODE.Config
```
```leanOutput odeConfig
structure SciLean.ODE.Config (R : Type) {Rs : Type} [RealModelOps R Rs] : Type
number of parameters: 3
fields:
  SciLean.ODE.Config.rtol : R :=
    1e-3
  SciLean.ODE.Config.atol : R :=
    1e-6
  SciLean.ODE.Config.maxSteps : ℕ :=
    100000
  SciLean.ODE.Config.initStep : R :=
    0
  SciLean.ODE.Config.minStep : R :=
    0
  SciLean.ODE.Config.maxStep : R :=
    0
constructor:
  SciLean.ODE.Config.mk {R Rs : Type} [RealModelOps R Rs] (rtol atol : R) (maxSteps : ℕ)
    (initStep minStep maxStep : R) : ODE.Config R
```

They bound the error of each step, not the error at `t1`. On the oscillator the error at the end
grows with the length of the interval:

```lean (name := defaultError)
#eval [3.141592653589793, 10, 100].map fun (t1 : Float64) =>
  let r := ODE.solve osc 0 t1 ⊞[1.0, 0.0]
  (t1, r.steps, sci (oscErr t1 r.x))
```
```leanOutput defaultError
[(3.141593, 7, "5.9e-4"), (10.000000, 14, "2.6e-3"), (100.000000, 107, "3.0e-2")]
```

With the defaults the error is `6e-4` after half a period, and it grows about linearly with time,
to `3e-2` after sixteen periods. The defaults give two or three correct digits. For more, tighten
both tolerances:

```lean (name := tolSweep)
#eval [1e-3, 1e-6, 1e-9, 1e-12].map fun (rtol : Float64) =>
  let r := ODE.solve osc 0 10 ⊞[1.0, 0.0] .dopri5
    { rtol := rtol, atol := rtol * 1e-3 }
  (sci rtol, r.steps, r.evals, sci (oscErr 10 r.x))
```
```leanOutput tolSweep
[("1.0e-3", 14, 86, "2.6e-3"), ("1.0e-6", 52, 368, "1.3e-6"), ("1.0e-9", 204, 1280, "1.2e-9"),
  ("1.0e-12", 816, 4946, "1.1e-12")]
```

The error at `t = 10` is close to `rtol`. A factor of `1000` in the tolerances costs about four
times the steps, `1000^{1/5}` for a method of order 5.

`atol` is the error allowed in a component near zero. With the default error norm
({ref "ode-states-norm"}[below]) a component whose allowed error `atol + rtol · |xᵢ|` is `0` fails
every step, so keep `atol` positive when a component can vanish.

## What Is Proved
%%%
tag := "ode-solve-spec"
%%%

The guarantees are in `SciLean/ODE/Spec.lean`, at `R := ℝ`
({ref "conventions-specs"}[Reading the specs]). Every accepted step is a step of the method and
passed the error test, whatever the status:

```lean (name := solveAccepted)
#check ODE.solve_accepted
```
```leanOutput solveAccepted
SciLean.ODE.solve_accepted {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]
  (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : ODE.Method ℝ) (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X) :
  have r := ODE.solve f t0 t1 x0 method cfg errNorm;
  r.ts[0]! = t0 ∧
    r.xs[0]! = x0 ∧
      ∀ (i : ℕ),
        i + 1 < r.ts.size →
          r.xs[i + 1]! = ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
            ODE.errorNorm cfg r.xs[i]! r.xs[i + 1]! (ODE.stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!)
                errNorm ≤
              1
```

A run that ends in `.success` ends at `t1`:

```lean (name := solveSuccessEnd)
#check ODE.solve_success_end
```
```leanOutput solveSuccessEnd
SciLean.ODE.solve_success_end {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ)
  (x0 : X) (method : ODE.Method ℝ) (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X) (r : ODE.Result ℝ X)
  (hr : r = ODE.solve f t0 t1 x0 method cfg errNorm) (hsucc : r.status = ODE.Status.success) :
  r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back!
```

The global error is at most the true local errors of the accepted steps, each amplified by
$`e^{Λ (t_1 - t_{i+1})}`:

```lean (name := solveErrorLe)
#check ODE.solve_error_le
```
```leanOutput solveErrorLe
SciLean.ODE.solve_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]
  [LawfulRNorm X] (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
  (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t) (method : ODE.Method ℝ)
  (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X) (r : ODE.Result ℝ X)
  (hr : r = ODE.solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = ODE.Status.success) (L : NNReal)
  (hL : ∀ (t : ℝ) (u v : X), RNorm.rnorm (f t u - f t v) ≤ ↑L * RNorm.rnorm (u - v))
  (hh : ∀ i < r.steps, (r.ts[i + 1]! - r.ts[i]!) * ↑L ≤ 1) :
  RNorm.rnorm (r.x - y t1) ≤
    ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz ↑L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!))
```

The bound holds for any error norm, so it does not connect the local errors to `rtol` and `atol`.
No theorem says that a smaller tolerance gives a smaller error, or that the error goes to zero
with the tolerance; the sweep above is measured, not proved.

# Methods and Fixed Steps
%%%
tag := "ode-methods"
%%%

{name}`ODE.Method` has eight explicit methods and a custom tableau:

:::table +header
*
  * Method
  * Order
  * Stages
  * Embedded estimate
*
  * `euler`
  * 1
  * 1
  * no
*
  * `midpoint`
  * 2
  * 2
  * no
*
  * `heun`
  * 2
  * 2
  * no
*
  * `ralston`
  * 2
  * 2
  * no
*
  * `heunEuler`
  * 2
  * 2
  * Euler, order 1
*
  * `rk4`
  * 4
  * 4
  * no
*
  * `dopri5`
  * 5
  * 7
  * order 4; the default of `solve`
*
  * `tsit5`
  * 5
  * 7
  * order 4
*
  * `custom tableau order`
  * yours
  * yours
  * if `bHat` is given
:::

{name}`ODE.solve` takes any of them. A method without an embedded solution estimates its error by
step doubling, at about three times the calls. `dopri5` and `tsit5` reuse their last stage, so a
step costs six calls. On the oscillator with the default tolerances:

```lean (name := methodsAdaptive)
#eval
  let ms : List (String × ODE.Method Float64) :=
    [("euler", .euler), ("midpoint", .midpoint),
     ("heun", .heun), ("heunEuler", .heunEuler),
     ("rk4", .rk4),
     ("dopri5", .dopri5), ("tsit5", .tsit5)]
  ms.map fun (name, m) =>
    let r := ODE.solve osc 0 10 ⊞[1.0, 0.0] m
    (name, r.steps, r.evals, sci (oscErr 10 r.x))
```
```leanOutput methodsAdaptive
[("euler", 245, 491, "2.3e-1"), ("midpoint", 86, 523, "2.9e-2"), ("heun", 86, 523, "2.9e-2"),
  ("heunEuler", 245, 491, "2.8e-3"), ("rk4", 22, 293, "6.8e-3"), ("dopri5", 14, 86, "2.6e-3"),
  ("tsit5", 13, 80, "3.4e-3")]
```

On a linear problem every two-stage method of order 2 takes the same step, so `midpoint` and
`heun` agree. `heunEuler` controls the error of its embedded Euler solution, so it takes as many
steps as `euler` and keeps the more accurate Heun result. The tolerance does not give the same error
across methods: the low orders end far from `rtol`.

## Fixed Steps
%%%
tag := "ode-methods-fixed"
%%%

{name}`ODE.solveFixed` takes `steps` equal steps without error control. Its default method is
`rk4`. Doubling the steps divides the error by about `2⁴`:

```lean (name := rk4Order)
#eval [10, 20, 40, 80].map fun n =>
  let r := ODE.solveFixed osc 0 10 ⊞[1.0, 0.0] n
  (n, r.evals, sci (oscErr 10 r.x))
```
```leanOutput rk4Order
[(10, 40, "8.0e-2"), (20, 80, "5.2e-3"), (40, 160, "3.3e-4"), (80, 320, "2.0e-5")]
```

`.success` from {name}`ODE.solveFixed` means that the run reached `t1` with a state that is not
`NaN`. Nothing checks the accuracy: 10 steps report `.success` with the error `8e-2`.

## The Butcher Tableaus
%%%
tag := "ode-methods-tableaus"
%%%

{name}`ODE.Method.tableau` returns the coefficients of a method as an {name}`ODE.Tableau`: the
matrix `a`, the weights `b`, the nodes `c` and the optional embedded weights `bHat`. Those of
`rk4`:

```lean (name := rk4Tableau)
#eval
  let tab := (ODE.Method.rk4 : ODE.Method Float64).tableau
  (tab.c, tab.b)
```
```leanOutput rk4Tableau
([0.000000,0.500000,0.500000,1.000000], [0.166667,0.333333,0.333333,0.166667])
```

A tableau of your own runs with `.custom tableau order`. The Bogacki–Shampine 3(2) pair, SciPy's
`RK23`, has an embedded solution of order 2:

```lean
def bs3 : ODE.Tableau Float64 4 :=
  ⟨⊞[[0.0, 0, 0, 0], [1 / 2, 0, 0, 0],
     [0, 3 / 4, 0, 0], [2 / 9, 1 / 3, 4 / 9, 0]],
   ⊞[2 / 9, 1 / 3, 4 / 9, 0],
   ⊞[0, 1 / 2, 3 / 4, 1],
   some ⊞[7 / 24, 1 / 4, 1 / 3, 1 / 8]⟩
```
```lean (name := bs3Fixed)
#eval [10, 20, 40, 80].map fun n =>
  let r := ODE.solveFixed osc 0 10 ⊞[1.0, 0.0] n
    (.custom bs3 3)
  sci (oscErr 10 r.x)
```
```leanOutput bs3Fixed
["3.6e-1", "5.1e-2", "6.5e-3", "8.1e-4"]
```

Doubling the steps divides the error by about `2³`, as for order 3. The same tableau with error
control:
```lean (name := bs3Adaptive)
#eval
  let r := ODE.solve osc 0 10 ⊞[1.0, 0.0] (.custom bs3 3)
    { rtol := 1e-6, atol := 1e-9 }
  (r.status, r.steps, r.evals, sci (oscErr 10 r.x))
```
```leanOutput bs3Adaptive
(SciLean.ODE.Status.success, 433, 1787, "8.3e-6")
```

The order is the caller's claim. The step controller and step doubling use it, and nothing checks
it against the tableau. The last stage of `bs3` is the first stage of the next step, but a custom
method does not reuse it, so a step costs four calls where SciPy's `RK23` makes three.

## What Is Proved
%%%
tag := "ode-methods-spec"
%%%

{name}`ODE.step` computes the Butcher formula of the method's tableau, for every method,
`custom` included:

```lean (name := stepEq)
#check ODE.step_eq
```
```leanOutput stepEq
SciLean.ODE.step_eq {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] (method : ODE.Method ℝ)
  (f : ℝ → X → X) (t h : ℝ) (x : X) :
  ∃ k,
    (∀ (i : Fin method.stages),
        k i = f (t + method.tableau.c[i] * h) (x + h • ∑ j with j < i, method.tableau.a[(i, j)] • k j)) ∧
      ODE.step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i
```

The named methods of order 1 and 2 have their textbook formula as a theorem: `step_euler`,
`step_midpoint` ({ref "conventions-specs-equality"}[shown in Conventions]), `step_heun`,
`step_ralston`, and `step_heunEuler`, which says that `heunEuler` steps as `heun`:

```lean (name := stepHeun)
#check ODE.step_heun
```
```leanOutput stepHeun
SciLean.ODE.step_heun {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] (f : ℝ → X → X) (t h : ℝ)
  (x : X) : ODE.step ODE.Method.heun f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x))
```

{name}`ODE.solveFixed` iterates the step on the grid $`t_n = t_0 + n h`
({name}`ODE.solveFixed_eq_iterate`), and its global error is $`O(h^p)`:

```lean (name := solveFixedError)
#check ODE.solveFixed_error_le
```
```leanOutput solveFixedError
SciLean.ODE.solveFixed_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNorm X] (method : ODE.Method ℝ) (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
  (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t) (L : NNReal)
  (hL : ∀ (t : ℝ) (u v : X), RNorm.rnorm (f t u - f t v) ≤ ↑L * RNorm.rnorm (u - v))
  (hΛ : 0 < method.incrementLipschitz ↑L) (C : ℝ)
  (hloc :
    ∀ (t h : ℝ),
      t0 ≤ t → 0 ≤ h → t + h ≤ t1 → RNorm.rnorm (y (t + h) - ODE.step method f t h (y t)) ≤ C * h ^ (method.order + 1))
  (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / ↑steps * ↑L ≤ 1) :
  RNorm.rnorm ((ODE.solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
    C * (Real.exp (method.incrementLipschitz ↑L * (t1 - t0)) - 1) / method.incrementLipschitz ↑L *
      ((t1 - t0) / ↑steps) ^ method.order
```

The hypothesis `hloc`, a local error of at most $`C h^{p+1}` along the solution, is assumed, not
derived from the order conditions. The theorem turns a local error bound into a global one; it does
not prove that `rk4` has order 4. What is proved about the order is the quadrature part:
{name}`ODE.Method.quadrature_conditions` states $`∑_i b_i c_i^{k-1} = 1/k` for $`k ≤ p` and every
named method except `tsit5`, whose decimal coefficients satisfy it only approximately.

# Dense Output
%%%
tag := "ode-dense"
%%%

{name}`ODE.Result.eval` evaluates the solution between the accepted points, by cubic Hermite
interpolation of the stored states and derivatives. It adds no calls of `f`. SciPy's equivalent is
`dense_output=True`:

```lean (name := denseEval)
#eval
  let r := oscDefault
  (r.eval 5, sci (oscErr 5 (r.eval 5)),
   sci (oscErr r.ts[7]! r.xs[7]!),
   sci (oscErr r.ts[8]! r.xs[8]!))
```
```leanOutput denseEval
([0.283987,0.956182], (2.8e-3, (9.0e-4, 1.1e-3)))
```

`t = 5` lies between the stored points `t₇ ≈ 4.58` and `t₈ ≈ 5.58`. The interpolated value is less
accurate than either of them, because the default steps are long for a cubic. With tight tolerances
the steps are short and both errors small:

```lean
def oscTight : ODE.Result Float64 (Float64^[2]) :=
  ODE.solve osc 0 10 ⊞[1.0, 0.0] .dopri5
    { rtol := 1e-10, atol := 1e-13 }
```
```lean (name := denseTight)
#eval
  ([0.5, 2.5, 5, 7.5].map fun (t : Float64) =>
     sci (oscErr t (oscTight.eval t)),
   sci (oscErr 10 oscTight.x))
```
```leanOutput denseTight
(["3.5e-9", "4.6e-9", "2.3e-9", "1.1e-9"], "1.2e-10")
```

Between the points the error is `1e-9` to `5e-9`, ten to forty times that of the final state. The
interpolant is cubic, not the fourth-order continuous extension of `RK45`. Beyond `t1` it
extrapolates the last cubic, without warning.

The stored points are reproduced exactly, and between them the error is bounded by the errors at
the two ends plus $`h^4 M_4 / 384`:

```lean (name := evalNode)
#check ODE.solve_eval_node
```
```leanOutput evalNode
SciLean.ODE.solve_eval_node {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]
  (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : ODE.Method ℝ) (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X)
  (i : ℕ) (hi : i < (ODE.solve f t0 t1 x0 method cfg errNorm).ts.size) :
  (ODE.solve f t0 t1 x0 method cfg errNorm).eval (ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]! =
    (ODE.solve f t0 t1 x0 method cfg errNorm).xs[i]!
```

```lean (name := evalError)
#check ODE.solve_eval_error_le
```
```leanOutput evalError
SciLean.ODE.solve_eval_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNorm X] [Inhabited X] (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
  (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t) (method : ODE.Method ℝ)
  (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X) (x0 : X) (r : ODE.Result ℝ X)
  (hr : r = ODE.solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
  (hL : ∀ (t : ℝ) (u v : X), RNorm.rnorm (f t u - f t v) ≤ ↑L * RNorm.rnorm (u - v)) (i : ℕ) (hi : i + 1 < r.ts.size)
  (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!)) (M4 : ℝ)
  (hM :
    ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!, RNorm.rnorm (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
  (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
  RNorm.rnorm (r.eval t - y t) ≤
    max (RNorm.rnorm (r.xs[i]! - y r.ts[i]!)) (RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
        (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * ↑L *
          (RNorm.rnorm (r.xs[i]! - y r.ts[i]!) + RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4
```

# Events
%%%
tag := "ode-events"
%%%

{name}`ODE.solveUntil` stops where an event function `g t x` changes sign, as `solve_ivp` with a
terminal event. The oscillator's first component first vanishes at $`t = π/2`:

```lean (name := eventDefault)
#eval
  let r := ODE.solveUntil osc 0 10 ⊞[1.0, 0.0]
    (fun _ x => x[0])
  (r.status, r.t, sci (r.t - 3.141592653589793 / 2))
```
```leanOutput eventDefault
(SciLean.ODE.Status.event, 1.570445, "-3.5e-4")
```

The status is `.event`, not `.success`, and {name}`ODE.Result.succeeded` is `false` at an event;
match on `status`. The event time is located by Brent's method on the interpolant of the step, so
its accuracy is that of the run: `3.5e-4` with the default tolerances. Tight tolerances locate it to
the precision of the floats:

```lean (name := eventTight)
#eval
  let r := ODE.solveUntil osc 0 10 ⊞[1.0, 0.0]
    (fun _ x => x[0]) .dopri5
    { rtol := 1e-10, atol := 1e-13 }
  (r.status, sci (r.t - 3.141592653589793 / 2))
```
```leanOutput eventTight
(SciLean.ODE.Status.event, "-1.5e-12")
```

`g` is evaluated only at the ends of the accepted steps. Two sign changes within one step, or a
zero that touches without crossing, are missed; limit the step with `maxStep` when crossings can be
close together. There is no direction argument and no non-terminal event: the run stops at the
first crossing, and SciPy's `direction` and `t_events` have no counterpart. The next event needs a
new run, started a little past the located time, since `g` is only close to zero there.

Nothing about events is proved. `Spec.lean` states only that {name}`ODE.solveUntilFinal` agrees
with {name}`ODE.solveUntil`. No theorem says that `g` changes sign near the returned time.

# Final State and In Place
%%%
tag := "ode-in-place"
%%%

{name}`ODE.solveFinal` takes the steps of {name}`ODE.solve` and keeps only the last state, in an
{name}`ODE.FinalResult`, so memory does not grow with the number of steps:

```lean (name := solveFinalEval)
#eval
  let r := ODE.solveFinal osc 0 10 ⊞[1.0, 0.0]
  (r.status, r.steps, r.evals, sci (oscErr 10 r.x))
```
```leanOutput solveFinalEval
(SciLean.ODE.Status.success, 14, 86, "2.6e-3")
```

The steps, counts and error are those of `oscDefault`. The theorem says so at ℝ:

```lean (name := solveFinalEq)
#check ODE.solveFinal_eq
```
```leanOutput solveFinalEq
SciLean.ODE.solveFinal_eq {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [CopyInto X] (f : ℝ → X → X) (t0 t1 : ℝ)
  (x0 : X) (method : ODE.Method ℝ) (cfg : ODE.Config ℝ) (errNorm : ODE.ErrorNorm ℝ X) :
  ODE.solveFinal f t0 t1 x0 method cfg errNorm = (ODE.solve f t0 t1 x0 method cfg errNorm).final
```

The `…InPlace` forms take the right-hand side in destination-passing style, `f t x dx`: the
derivative at `(t, x)`, written into the buffer `dx` that the solver owns. The rules for such a
function are those of {ref "views-copy-into"}[CopyInto]: never read `dx`, overwrite all of it, and
build the result by updating it. The solver allocates its buffers once and reuses them in every
step.

The oscillator as a pair of position and momentum, `q' = p`, `p' = -q`, writes `p` into the first
buffer and `-q` into the second:

```lean
def oscInto (_ : Float64)
    (s ds : Float64^[2] × Float64^[2]) :
    Float64^[2] × Float64^[2] :=
  (CopyInto.copyInto s.2 ds.1,
   (-1.0 : Float64) • CopyInto.copyInto s.1 ds.2)

def oscInPlace :
    ODE.FinalResult Float64 (Float64^[2] × Float64^[2]) :=
  ODE.solveFinalInPlace oscInto 0 10 (⊞[1.0, 0], ⊞[0.0, 1])
    .dopri5 { rtol := 1e-8, atol := 1e-10 }
```
```lean (name := oscInPlaceEval)
#eval
  (oscInPlace.status, oscInPlace.steps, oscInPlace.evals)
```
```leanOutput oscInPlaceEval
(SciLean.ODE.Status.success, 126, 812)
```
```lean (name := oscInPlaceX)
#eval oscInPlace.x
```
```leanOutput oscInPlaceX
([-0.839072,-0.544021], [0.544021,-0.839072])
```

The exact state at `t = 10` is $`q = (\cos 10, \sin 10)`, $`p = (-\sin 10, \cos 10)`. `x0` is
consumed: its buffer becomes the state. {ref "heat-equation"}[The heat equation] uses an in-place
right-hand side on a large grid.

A right-hand side that ignores its buffer gives the result of {name}`ODE.solveFinal`. This theorem
and its siblings for the fixed-step and event forms are the only ones of the area that hold at every
`R`, `Float64` included:

```lean (name := inPlaceEq)
#check ODE.solveFinalInPlace_eq
```
```leanOutput inPlaceEq
SciLean.ODE.solveFinalInPlace_eq {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
  [CopyInto X] (f : R → X → X → X) (fp : R → X → X) (hf : ∀ (t : R) (x dx : X), f t x dx = fp t x) (t0 t1 : R) (x0 : X)
  (method : ODE.Method R) (cfg : ODE.Config R) (errNorm : ODE.ErrorNorm R X) :
  ODE.solveFinalInPlace f t0 t1 x0 method cfg errNorm = ODE.solveFinal fp t0 t1 x0 method cfg errNorm
```

It says nothing about a right-hand side that uses its buffer. That `oscInto` computes `(p, -q)`
follows from the law {name}`CopyInto.copyInto_eq` at ℝ, by hand.

# States Beyond `R^[n]`
%%%
tag := "ode-states"
%%%

The solvers take any state with `[AddGroupOps X] [SMul R X] [Axpy R X]`. The final-state and
in-place forms also need `[CopyInto X]`, and the fixed-step forms `[RNorm X R]` for their `NaN`
test. A pair of tensors of different shapes is a state: {ref "generic-code-products"}[Product
states] runs the oscillator on `Float64^[2] × Float64^[2]`, and `oscInPlace` above is the same
state in place. A structure with hand-written instances is a state too
({ref "ad-structures-state"}[A structure as a state]).

## The Error Norm
%%%
tag := "ode-states-norm"
%%%

The adaptive solvers accept a step when a scaled norm of its error estimate is at most `1`. The
norm is the trailing argument `errNorm`, an {name}`ODE.ErrorNorm`. The default is found by
instance search and exists for states with flat real storage: `R^[I]`, `R^[I, J]` and products of
them. It is {name}`ODE.ErrorNorm.wrms`, the weighted root mean square of `solve_ivp`,

$$`\sqrt{\frac1n \sum_i \left(\frac{e_i}{\mathit{atol} + \mathit{rtol} \cdot \max(|x_i|, |x'_i|)}\right)^2}`

over the `n` flat components, so step counts compare with SciPy's. The other norm is
{name}`ODE.ErrorNorm.normwise`, `rnorm e / (atol + rtol · max (rnorm x) (rnorm x'))`, which holds
the whole state to one scale.

## Complex States
%%%
tag := "ode-states-complex"
%%%

`Complex64^[n]` is a real vector space over `Float64`
({ref "generic-code-complex"}[Complex states as vectors]), so the time and the tolerances are real
and the state complex. The Schrödinger equation $`ψ' = -i H ψ` with a diagonal $`H`:

```lean
def energies : Float64^[2] := ⊞[1.0, 2.0]

def schrodinger (_ : Float64) (ψ : Complex64^[2]) :
    Complex64^[2] :=
  ⊞ j => (⟨0, -energies[j]⟩ : Complex64) * ψ[j]
```

A complex tensor has no flat real storage, so it has no default error norm, and the call without
one does not compile:

```lean +error (name := noErrNorm)
#check ODE.solve schrodinger 0 1 ⊞[⟨1.0, 0⟩, ⟨0.0, 1⟩]
```
```leanOutput noErrNorm
failed to synthesize instance of type class
  ODE.ErrorNorm.Default Float64 (Complex64^[2])

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

`ErrorNorm.normwise` is passed after the method and the config:

```lean
def ψ : ODE.Result Float64 (Complex64^[2]) :=
  ODE.solve schrodinger 0 3.141592653589793
    ⊞[⟨1.0, 0⟩, ⟨0.0, 1⟩] .dopri5
    { rtol := 1e-8, atol := 1e-10 } ODE.ErrorNorm.normwise
```
```lean (name := psiEval)
#eval (ψ.status, ψ.steps)
```
```leanOutput psiEval
(SciLean.ODE.Status.success, 64)
```
```lean (name := psiX)
#eval ψ.x
```
```leanOutput psiX
[(-1.000000, 0.000000),(0.000000, 1.000000)]
```

The exact state at $`t = π` is $`(e^{-iπ}, i e^{-2iπ}) = (-1, i)`. SciLean's
`SciLeanExamples/UsageGeneral.lean` runs the same pattern on a lattice of 16 sites.

# What Does Not Carry Over to Float
%%%
tag := "ode-float"
%%%

Every theorem above except `solveFinalInPlace_eq` and its two siblings is at `R := ℝ`. The
`Float64` run is not covered: not its rounding, not its `NaN`s, and not the claim that its error
follows the tolerances, which is not proved at ℝ either.

The tolerances are not checked against the precision of the scalar. On the oscillator
`rtol = 1e-15` still works, at 3259 steps:

```lean (name := tooTight)
#eval
  let r := ODE.solve osc 0 10 ⊞[1.0, 0.0] .dopri5
    { rtol := 1e-15, atol := 1e-18 }
  (r.status, r.steps, sci (oscErr 10 r.x))
```
```leanOutput tooTight
(SciLean.ODE.Status.success, 3259, "3.6e-15")
```

No theorem covers this at `Float64`, and no check warns when `rtol` is near or below
`ROps.machinePrec`.

A stiff problem runs, with as many steps as stability demands. $`x' = -1000 (x - \cos t)` follows
$`\cos t` within `1e-3` after a transient of a few thousandths, yet an explicit method needs steps
of about `3e-3` all the way:

```lean (name := stiff)
#eval
  let r := ODE.solve
    (fun (t : Float64) (x : Float64^[1]) =>
      (-1000.0 : Float64) • (x - ⊞[ROps.cos t]))
    0 10 ⊞[0.0]
  (r.status, r.steps, r.evals)
```
```leanOutput stiff
(SciLean.ODE.Status.success, 3026, 21002)
```

A solution that blows up exhausts `maxSteps`, `100000` attempts by default. $`x' = x^2` from
$`x(0) = 1` has a pole at $`t = 1`:

```lean (name := blowUp)
#eval
  let r := ODE.solve
    (fun (_ : Float64) (x : Float64^[1]) => ⊞[x[0] * x[0]])
    0 2 ⊞[1.0]
  (r.status, r.steps, r.evals, r.t)
```
```leanOutput blowUp
(SciLean.ODE.Status.maxSteps, 57167, 600002, 0.999929)
```

The run creeps towards the pole: 57167 accepted steps and 600002 calls end at `t = 0.999929`. With `minStep` the run stops at the same time after 44 steps:

```lean (name := blowUpMin)
#eval
  let r := ODE.solve
    (fun (_ : Float64) (x : Float64^[1]) => ⊞[x[0] * x[0]])
    0 2 ⊞[1.0]
    .dopri5 { minStep := 1e-10 }
  (r.status, r.steps, r.evals, r.t)
```
```leanOutput blowUpMin
(SciLean.ODE.Status.stepTooSmall, 44, 422, 0.999929)
```

```lean -show
end ODEChapter
```
