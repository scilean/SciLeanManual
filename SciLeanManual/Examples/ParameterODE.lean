import VersoManual
import NumLean
import SciLean
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "A Parameter Through an ODE" =>
%%%
tag := "parameter-ode"
%%%

The stiffness $`k` of the oscillator

$$`q'' = -k\, q, \qquad q(0) = 1, \quad q'(0) = 0`

is to be chosen so that the solution passes through a target value $`q^\star` at the time $`T`:

$$`\varphi(k) = q(T; k) - q^\star = 0.`

Newton's method for $`\varphi` needs $`\varphi'(k) = \partial q(T; k) / \partial k`, the derivative
of the solution of an ODE with respect to a parameter. Differentiating the equation in $`k` gives
the sensitivity $`s = \partial q / \partial k` as the solution of

$$`s'' = -k\, s - q, \qquad s(0) = 0, \quad s'(0) = 0.`

In the linear case both are explicit, $`q(t) = \cos(\sqrt k\, t)` and

$$`s(T) = -\frac{T \sin(\sqrt k\, T)}{2 \sqrt k}, \qquad k^\star = \left(\frac{\arccos q^\star}{T}\right)^2,`

where $`k^\star` is the root on the first branch, $`\sqrt k\, T \in [0, π]`.

SciLean's ODE solvers ({ref "ode"}[Ordinary differential equations]) have no derivative rules. This
chapter writes the time stepper as a `for_all_fast` loop that NumLeanAD differentiates
({ref "ad-tensors-loops-loops"}[Loops]), checks the derivative three ways, solves for $`k` with
{name}`Roots.newton` ({ref "root-finding-newton"}[Newton's method]), and repeats this for the
pendulum with a target period.

```lean -show
namespace ParameterODEChapter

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

Small differences print with a hidden helper `sci`, in scientific notation with two significant
digits, as in {ref "ode"}[Ordinary differential equations].

# The Solver Has No Derivative
%%%
tag := "parameter-ode-solver"
%%%

The oscillator as a first-order system for $`(q, p)`, with $`p = q'`:

```lean
def oscRhs (k : Float64) (_ : Float64) (x : Float64^[2]) :
    Float64^[2] :=
  ⊞[x[1], -k * x[0]]

def x₀ : Float64^[2] := ⊞[1.0, 0.0]
```

The forward derivative of $`q(1)` in `k` through {name}`ODE.solveFixedFinal` stops at the
solver's result:

```lean -show
section Solver
set_default_scalar Float64
```
```lean +error (name := noSolverRule)
def dSolver (k : Float64) : Float64 × Float64 :=
  ∂>! (k' := k; 1),
    (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x[0]
```
```leanOutput noSolverRule
failed to transform
  fwdFDeriv Float64 fun k' => (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x[⟨0, ⋯⟩]
data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x[⟨0, ⋯⟩]
  NumLeanAD.SmallTensor.getElem.arg_xs.HasFwdFDeriv_simple_rule: premise hg on (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x: no rule for @ODE.FinalResult.x
  NumLeanAD.SmallTensor.getElem.arg_xs.HasFwdFDeriv_fin_rule: premise hg on (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x: no rule for @ODE.FinalResult.x
  NumLeanAD.GetElem.getElem.arg_xs.HasFwdFDeriv_simple_rule: premise hg on (ODE.solveFixedFinal (oscRhs k') 0 1 x₀ 100).x: no rule for @ODE.FinalResult.x
```
```lean -show
end Solver
```

No solver of `SciLean.ODE` has a rule, in either mode. Giving one a rule with `@[autodiff]`
({ref "own-functions"}[Your own functions]) is not an option either: the solvers are loops with
status checks and, for the adaptive ones, an accept–reject controller that branches on the computed
error, and the engine has no rule for a branch on a computed value
({ref "ad-limits-branches"}[Branches and match]).

# A Stepper NumLeanAD Can Differentiate
%%%
tag := "parameter-ode-stepper"
%%%

The classical Runge–Kutta method, the `rk4` of {ref "ode-methods"}[Methods and fixed steps],
written out for $`q' = p`, $`p' = -k q` and run for `n` equal steps. The program is generic in the
scalar ({ref "generic-code"}[Generic code]). The state $`(q, p)` is one mutable variable of type
`R × R`; {ref "parameter-ode-two"}[Two mutable variables] below says why:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

/-- `q(T)` for `q'' = -k q`, `q(0) = 1`, `q'(0) = 0`, by `n`
steps of RK4. -/
@[ad_inline]
def oscRK4 (k T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut x : R × R := (1, 0)
  for_all_fast _step in 0...n do
    let q := x.1
    let p := x.2
    let a₁ := -k * q
    let q₂ := q + h / 2 * p
    let p₂ := p + h / 2 * a₁
    let a₂ := -k * q₂
    let q₃ := q + h / 2 * p₂
    let p₃ := p + h / 2 * a₂
    let a₃ := -k * q₃
    let q₄ := q + h * p₃
    let p₄ := p + h * a₃
    let a₄ := -k * q₄
    x := (q + h / 6 * (p + 2 * p₂ + 2 * p₃ + p₄),
          p + h / 6 * (a₁ + 2 * a₂ + 2 * a₃ + a₄))
  return x.1
```

The loop runs over a counter range, as {ref "ad-tensors-loops-loops"}[Loops] requires, and does
not use the counter. `@[ad_inline]` lets the `!` forms unfold the function
({ref "own-functions-ad-inline"}[Unfolding instead]). Forward mode gives the value and
$`\partial q(T)/\partial k` in one pass:

```lean
def oscRK4Fwd (k T : R) (n : Nat) : R × R :=
  ∂>! (k' := k; 1), oscRK4 k' T n
```

Its loop carries the state and its tangent side by side, four scalars, and allocates nothing. At
$`k = 4`, $`T = 1` and 100 steps, against $`\cos 2` and $`-\sin(2)/4`:

```lean (name := fwdEval)
#eval (oscRK4Fwd (4 : Float64) 1 100,
  Float.cos 2, -Float.sin 2 / 4)
```
```leanOutput fwdEval
((-0.416147, -0.227324), -0.416147, -0.227324)
```

Reverse mode works on the same function. With one parameter it is the wrong mode: it runs the loop
forward, builds a closure per step, and calls the closures backwards
({ref "ad-tensors-loops-loops"}[Loops]). It pays off when one target depends on many parameters:

```lean
def oscRK4Grad (k T : R) (n : Nat) : R :=
  ∇! (k' := k), oscRK4 k' T n
```
```lean (name := revEval)
#eval oscRK4Grad (4 : Float64) 1 100
```
```leanOutput revEval
-0.227324
```

## Two Mutable Variables
%%%
tag := "parameter-ode-two"
%%%

{ref "ad-tensors-loops-loops"}[Loops] allows two mutable variables, and a short body with $`q`
and $`p` as two variables is differentiated in reverse mode. The symplectic Euler method:

```lean
@[ad_inline]
def oscEuler (k T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut q : R := 1
  let mut p : R := 0
  for_all_fast _step in 0...n do
    let a := -k * q
    q := q + h * p
    p := p + h * a
  return q

def oscEulerGrad (k T : R) (n : Nat) : R :=
  ∇! (k' := k), oscEuler k' T n
```

The RK4 body of `oscRK4` with the same two variables is not:

```lean
@[ad_inline]
def oscRK4Two (k T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut q : R := 1
  let mut p : R := 0
  for_all_fast _step in 0...n do
    let a₁ := -k * q
    let q₂ := q + h / 2 * p
    let p₂ := p + h / 2 * a₁
    let a₂ := -k * q₂
    let q₃ := q + h / 2 * p₂
    let p₃ := p + h / 2 * a₂
    let a₃ := -k * q₃
    let q₄ := q + h * p₃
    let p₄ := p + h * a₃
    let a₄ := -k * q₄
    q := q + h / 6 * (p + 2 * p₂ + 2 * p₃ + p₄)
    p := p + h / 6 * (a₁ + 2 * a₂ + 2 * a₃ + a₄)
  return q
```
```lean +error (name := twoVars)
def oscRK4TwoGrad (k T : R) (n : Nat) : R :=
  ∇! (k' := k), oscRK4Two k' T n
```

The message runs to several screens: it repeats the loop body once per `let`. Its last line is
`data_synth: failed to synthesize NormedAddCommGroup (…)`, where `…` is a nested product of `R`s,
the values in scope at the last `let`. The two variables are stored as an `MProd R R`, which is
part of that product. With the state as one `R × R`, as in
`oscRK4`, the same body goes through. Forward mode differentiates both forms.

## A Step Function
%%%
tag := "parameter-ode-step"
%%%

The step can be a function of its own, with a rule from `@[autodiff]`
({ref "own-functions"}[Your own functions]), so that the loop body is one call. The step size
`h` is not differentiated, so the natural rule is in `k` and `x` only. With the symplectic Euler
step:

```lean
@[autodiff k x]
def eulerStep (k h : R) (x : R × R) : R × R :=
  (x.1 + h * x.2, x.2 - h * k * x.1)

@[ad_inline]
def oscEulerStep (k T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut x : R × R := (1, 0)
  for_all_fast _step in 0...n do
    x := eulerStep k h x
  return x.1
```

Forward mode goes through. Reverse mode does not:

```lean +error (name := stepRev)
def oscEulerStepGrad (k T : R) (n : Nat) : R :=
  ∇! (k' := k), oscEulerStep k' T n
```
```leanOutput stepRev
failed to transform
  revFDeriv R fun k' =>
    have h := T / ↑n;
    have x := (1, 0);
    have x :=
      forAllInAcc (0...n) x fun acc i h_1 =>
        have x := acc;
        have x := eulerStep k' h x;
        x;
    x.1
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  forAllInAcc (0...n) c.1 fun acc i h =>
    have x := acc;
    have x := eulerStep c.2.2 c.2.1 x;
    x
  NumLeanAD.forAllInAcc.arg_initf.HasRevFDerivUpdate_rule: premise hf (∀ i h, …) on fun acc i h => have x := acc; have x := eulerStep c.2.2 c.2.1 x; x: ParameterODEChapter.eulerStep.arg_kx.HasRevFDerivUpdate_rule: the body does not match
```

Inside the loop body the engine differentiates in the loop state and in every value the body
captures, `h` included, and the rule in `k` and `x` does not match a call whose `h` is one of
them. A rule in all three arguments matches. The RK4 step with it:

```lean
@[autodiff k h x]
def rk4Step (k h : R) (x : R × R) : R × R :=
  let q := x.1
  let p := x.2
  let a₁ := -k * q
  let q₂ := q + h / 2 * p
  let p₂ := p + h / 2 * a₁
  let a₂ := -k * q₂
  let q₃ := q + h / 2 * p₂
  let p₃ := p + h / 2 * a₂
  let a₃ := -k * q₃
  let q₄ := q + h * p₃
  let p₄ := p + h * a₃
  let a₄ := -k * q₄
  (q + h / 6 * (p + 2 * p₂ + 2 * p₃ + p₄),
   p + h / 6 * (a₁ + 2 * a₂ + 2 * a₃ + a₄))

@[ad_inline]
def oscStep (k T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut x : R × R := (1, 0)
  for_all_fast _step in 0...n do
    x := rk4Step k h x
  return x.1

def oscStepGrad (k T : R) (n : Nat) : R :=
  ∇! (k' := k), oscStep k' T n

end Generic
```
```lean (name := stepRevEval)
#eval oscStepGrad (4 : Float64) 1 100
```
```leanOutput stepRevEval
-0.227324
```

The function's own reverse program then also treats `h` as a variable and computes its cotangent,
which the loop discards.

# Checking the Derivative
%%%
tag := "parameter-ode-check"
%%%

The loop's derivative is checked against the formula for $`s(T)`, against the sensitivity
equation solved by SciLean's adaptive solver, and against central differences.

The sensitivity equation joins the oscillator in one first-order system for $`(q, p, s, s')`.
{name}`ODE.solveFinal` solves it with tight tolerances:

```lean
def sensRhs (k : Float64) (_ : Float64) (x : Float64^[4]) :
    Float64^[4] :=
  ⊞[x[1], -k * x[0], x[3], -k * x[2] - x[0]]

def sensitivity (k T : Float64) : Float64 :=
  let r := ODE.solveFinal (sensRhs k) 0 T ⊞[1.0, 0, 0, 0]
    .dopri5 { rtol := 1e-10, atol := 1e-13 }
  r.x[2]

def sExact (k T : Float64) : Float64 :=
  -T * Float.sin (Float.sqrt k * T) / (2 * Float.sqrt k)
```

The augmented system is four times the size of the oscillator in this example; for $`m`
parameters it is $`m + 1` times. At three stiffnesses, the loop's derivative with 100 steps, the
sensitivity equation, the formula, and the errors of the first two:

```lean (name := threeWays)
#eval [1.0, 4, 9].map fun k =>
  let d := (oscRK4Fwd k 1 100).2
  (k, d, sensitivity k 1, sExact k 1,
   sci (d - sExact k 1), sci (sensitivity k 1 - sExact k 1))
```
```leanOutput threeWays
[(1.000000, -0.420735, -0.420735, -0.420735, "2.0e-10", "-4.2e-12"),
 (4.000000, -0.227324, -0.227324, -0.227324, "1.3e-9", "4.4e-12"),
 (9.000000, -0.023520, -0.023520, -0.023520, "-2.4e-9", "5.6e-12")]
```

Central differences of the loop agree with its derivative to about `1e-11` at the best step, with
the usual trade between truncation and rounding:

```lean (name := centralDiff)
#eval [1e-2, 1e-4, 1e-6, 1e-8].map fun (δ : Float64) =>
  let fd :=
    (oscRK4 (4 + δ) 1 100 - oscRK4 (4 - δ) 1 100) / (2 * δ)
  (sci δ, sci (fd - (oscRK4Fwd (4 : Float64) 1 100).2))
```
```leanOutput centralDiff
[("1.0e-2", "-1.0e-7"), ("1.0e-4", "-8.3e-12"), ("1.0e-6", "-2.6e-10"), ("1.0e-8", "1.3e-8")]
```

## Differentiate, Then Discretize
%%%
tag := "parameter-ode-commute"
%%%

The loop's derivative is the exact derivative of the discrete map $`k \mapsto q_n(k)`, not of
$`q(T; k)`. For a Runge–Kutta method the two orders agree: the derivative of an RK step is the
same RK step applied to the sensitivity equation. So `oscRK4Fwd` with `n` steps equals
{name}`ODE.solveFixedFinal` on `sensRhs` with `n` steps of `rk4`, up to rounding:

```lean (name := commute)
#eval [10, 100, 1000].map fun n =>
  let r := ODE.solveFixedFinal (sensRhs 4) 0 1
    ⊞[1.0, 0, 0, 0] n
  let (q, s) := oscRK4Fwd (4 : Float64) 1 n
  (n, sci (q - r.x[0]), sci (s - r.x[2]))
```
```leanOutput commute
[(10, "1.1e-16", "-2.8e-17"), (100, "-1.0e-15", "-1.1e-16"), (1000, "5.6e-16", "1.2e-15")]
```

The derivative therefore converges like the solution, at order 4. Doubling the steps divides both
errors by about `2⁴`:

```lean (name := order4)
#eval [10, 20, 40, 80, 160].map fun n =>
  let (q, s) := oscRK4Fwd (4 : Float64) 1 n
  (n, sci (q - Float.cos 2), sci (s - sExact 4 1))
```
```leanOutput order4
[(10, "2.6e-5", "1.5e-5"), (20, "1.6e-6", "8.4e-7"), (40, "9.6e-8", "5.1e-8"), (80, "6.0e-9", "3.1e-9"),
  (160, "3.7e-10", "1.9e-10")]
```

# Newton's Method for the Stiffness
%%%
tag := "parameter-ode-newton"
%%%

With $`T = 1` and $`q^\star = -1/2`, the root on the first branch is
$`k^\star = (2π/3)^2 \approx 4.386`. {name}`Roots.newton` takes the value and the derivative
together, which is what `oscRK4Fwd` returns, shifted by the target:

```lean
def kStar : Float64 := (2 * 3.141592653589793 / 3) ^ 2

def stiffness (n : Nat) (k₀ : Float64 := 4) :
    Roots.Result Float64 :=
  let fdf (k : Float64) :=
    let (q, s) := oscRK4Fwd k 1 n
    (q + 0.5, s)
  Roots.newton fdf k₀
```
```lean (name := newtonEval)
#eval
  let r := stiffness 100
  (r.x, r.status, r.iterations, sci (r.x - kStar))
```
```leanOutput newtonEval
(4.386491, SciLean.Roots.Status.converged, 5, "1.4e-8")
```

Newton solves the discrete problem $`q_n(k) = q^\star` to the precision of the floats. Its root
differs from $`k^\star` by the discretization error, which falls at order 4 with the steps:

```lean (name := newtonSteps)
#eval [10, 20, 40, 80, 160].map fun n =>
  let r := stiffness n
  (n, r.iterations, sci (r.x - kStar))
```
```leanOutput newtonSteps
[(10, 5, "1.5e-4"), (20, 5, "9.2e-6"), (40, 4, "5.6e-7"), (80, 5, "3.5e-8"), (160, 5, "2.2e-9")]
```

$`\varphi` has a root on every branch, at $`\sqrt k = 2π/3 + 2πj` and $`\sqrt k = 4π/3 + 2πj`.
Which one Newton finds depends on the start. At $`k = π^2 \approx 9.87` the derivative $`s(T)`
vanishes, and starts on its two sides go to different roots: below it back to $`k^\star`, above it
to $`(10π/3)^2 \approx 109.7`, two branches further
({ref "root-finding-newton-divergence"}[Divergence]):

```lean (name := newtonBranch)
#eval [9.0, 9.5, 10.5].map fun k₀ =>
  let r := stiffness 100 k₀
  (k₀, r.x, r.status)
```
```leanOutput newtonBranch
[(9.000000, 4.386491, SciLean.Roots.Status.converged),
 (9.500000, 4.386491, SciLean.Roots.Status.converged),
 (10.500000, 109.662479, SciLean.Roots.Status.converged)]
```

# A Nonlinear Oscillator
%%%
tag := "parameter-ode-pendulum"
%%%

The pendulum $`q'' = -k \sin q`, released at rest from the amplitude $`q_0`, swings back to rest
after half a period. Its period is

$$`P(k) = \frac{4 K(m)}{\sqrt k}, \qquad m = \sin^2(q_0/2),`

with the complete elliptic integral $`K(m) = π / (2\, \mathrm{AGM}(1, \cos(q_0/2)))`. The stiffness
that gives a target period $`P` is the root of $`p(P/2; k) = 0`, the velocity at half the target
period, and the formula gives it as $`k^\star = (4 K(m) / P)^2`.

The stepper is that of the oscillator with $`-k \sin q` as the acceleration, and it returns the
velocity:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

/-- `p(T)` for `q'' = -k sin q`, `q(0) = q₀`, `q'(0) = 0`,
by `n` steps of RK4. -/
@[ad_inline]
def pendulumRK4 (k q₀ T : R) (n : Nat) : R := Id.run do
  let h := T / (n : R)
  let mut x : R × R := (q₀, 0)
  for_all_fast _step in 0...n do
    let q := x.1
    let p := x.2
    let a₁ := -k * ROps.sin q
    let q₂ := q + h / 2 * p
    let p₂ := p + h / 2 * a₁
    let a₂ := -k * ROps.sin q₂
    let q₃ := q + h / 2 * p₂
    let p₃ := p + h / 2 * a₂
    let a₃ := -k * ROps.sin q₃
    let q₄ := q + h * p₃
    let p₄ := p + h * a₃
    let a₄ := -k * ROps.sin q₄
    x := (q + h / 6 * (p + 2 * p₂ + 2 * p₃ + p₄),
          p + h / 6 * (a₁ + 2 * a₂ + 2 * a₃ + a₄))
  return x.2

def pendulumFwd (k q₀ T : R) (n : Nat) : R × R :=
  ∂>! (k' := k; 1), pendulumRK4 k' q₀ T n

end Generic
```

The formula, with the arithmetic–geometric mean as a loop:

```lean
def agm (a b : Float64) : Float64 := Id.run do
  let mut a := a
  let mut b := b
  for _ in [0:20] do
    (a, b) := ((a + b) / 2, Float.sqrt (a * b))
  return a

def kPendulum (q₀ P : Float64) : Float64 :=
  let pi := 3.141592653589793
  let K := pi / (2 * agm 1 (Float.cos (q₀ / 2)))
  (4 * K / P) ^ 2
```

For the amplitude $`q_0 = 2`, about 115°, and the period $`2π`, which the linear oscillator has at
$`k = 1`, Newton starts from the linear guess $`k = 1`. The large swing is slower, so the
pendulum needs a stiffer spring:

```lean (name := pendulumEval)
#eval
  let pi := 3.141592653589793
  let r := Roots.newton (pendulumFwd · 2 pi 200)
    (1 : Float64)
  (r.x, r.status, r.iterations,
   sci (r.x - kPendulum 2 (2 * pi)))
```
```leanOutput pendulumEval
(1.765987, SciLean.Roots.Status.converged, 5, "2.4e-9")
```

`ROps.sin` has a rule without a side condition
({ref "ad-tensors-loops-rules"}[Tensor operations with rules]), so the nonlinear stepper is
differentiated like the linear one. The sensitivity equation is now
$`s'' = -k \cos(q)\, s - \sin q`, coupled to $`q`; the loop's derivative needs no such equation
written by hand.

# What Is Missing
%%%
tag := "parameter-ode-missing"
%%%

- SciLean's ODE solvers have no derivative rules, in either mode. A parameter derivative needs a
  user-written fixed-step loop, or the forward sensitivity equation derived by hand and solved as
  an augmented system. The loop has no error control; the augmented system has, but its steps are
  controlled on the sensitivities as well as on the state, and it grows with the number of
  parameters.
- There is no adjoint method. For many parameters, reverse mode through the loop stores a closure
  per step, and memory grows with `n` ({ref "ad-tensors-loops-loops"}[Loops]); no checkpointing
  bounds it.
- In reverse mode, a loop with two mutable variables fails on the ten `let`s of an RK4 step
  (shorter bodies go through), and a step function's `@[autodiff]` rule must include every argument
  the loop body captures, the step size included
  ({ref "parameter-ode-two"}[Two mutable variables], {ref "parameter-ode-step"}[A step function]).

```lean -show
end ParameterODEChapter
```
