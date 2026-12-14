import VersoManual
import SciLean.FiniteDifferences
import SciLean.ODE
import SciLean.LinearAlgebra

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Heat Equation by the Method of Lines" =>
%%%
tag := "heat-equation"
%%%

This chapter solves the heat equation with three pieces of SciLean: the Laplacian of
{ref "finite-differences-laplacians"}[Finite Differences], the in-place ODE solvers of
{ref "ode-in-place"}[ODEs] and the tridiagonal and CG solvers of
{ref "linear-algebra"}[Linear Algebra]. It follows the heat-equation part of SciLean's
`SciLeanExamples/Usage.lean`, with the Laplacian as a library kernel instead of an element loop.

The explicit solvers work, but their step is limited by stability, not accuracy. SciLean has no
implicit ODE method, so the implicit step is user code of a dozen lines.

```lean -show
namespace HeatEquationChapter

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

Errors are printed with a hidden helper `sci`, in scientific notation with two significant digits,
as in {ref "ode"}[ODEs].

# The Problem
%%%
tag := "heat-equation-problem"
%%%

The problem: given $`\kappa > 0` and $`u_0`, find $`u : [0, T] \times [0, 1] \to ℝ` with

$$`u_t = \kappa\, u_{xx}, \qquad u(t, 0) = u(t, 1) = 0, \qquad u(0, x) = u_0(x).`

A Fourier mode decays without changing shape. For $`u_0(x) = \sin k\pi x` the solution is

$$`u(t, x) = e^{-\kappa k^2 \pi^2 t} \sin k\pi x.`

The high modes decay fastest, at the rate $`\kappa k^2 \pi^2`.

The method of lines keeps $`t` continuous and puts $`x` on the `n` interior nodes
$`x_i = (i + 1) h`, $`h = 1/(n + 1)`, as in {ref "finite-differences-poisson"}[The Poisson
problem]. The second difference turns the PDE into the linear ODE

$$`u'(t) = \kappa L_h\, u(t), \qquad u(t) \in ℝ^n,`

where $`L_h` is {name}`FinDiff.laplacian1D` with zero Dirichlet values. Its eigenvalues are
$`-(4/h^2) \sin^2(k\pi h/2)`, $`k = 1, …, n` ({ref "finite-differences-laplacians-spec"}[What is
proved]). The lowest is close to $`-\pi^2`, the highest close to $`-4/h^2`. Their ratio grows like
$`n^2`: the system is stiff, and the finer the grid, the stiffer.

The grid, the mode $`\sin \pi x` on it, the exact solution of the PDE, and the error in the
discrete $`L^1` norm, all as whole-tensor operations:

```lean
def piF : Float64 := 3.141592653589793

/-- The `n` interior nodes `(i + 1) / (n + 1)`. -/
def nodes (n : Nat) : Float64^[n] :=
  ⊞ i => (i.val + 1).toFloat / (n + 1).toFloat

/-- `sin πx` at the nodes. -/
def mode (n : Nat) : Float64^[n] :=
  (nodes n).map fun x => ROps.sin (piF * x)

/-- The exact solution `e^{-κπ²t} sin πx` at the nodes. -/
def exact (n : Nat) (κ t : Float64) : Float64^[n] :=
  ROps.exp (-κ * piF * piF * t) • mode n

/-- The discrete L¹ norm `(∑ |xᵢ|) / n`. -/
def l1 {n : Nat} (x : Float64^[n]) : Float64 :=
  x.mapSum ROps.abs / n.toFloat
```

The right-hand side is in destination-passing style, as the `…InPlace` solvers take it
({ref "views-copy-into"}[CopyInto]). {name}`FinDiff.laplacian1DInPlace` writes $`L_h u` into the
solver's buffer `du`, and `κ •` scales that buffer in place:

```lean
/-- `κ L_h u`, written into `du`. -/
def heatInto {n : Nat} (κ h : Float64) (_ : Float64)
    (u du : Float64^[n]) : Float64^[n] :=
  κ • FinDiff.laplacian1DInPlace (.dirichlet 0 0) h u du
```

All runs below take $`\kappa = 1` and end at $`T = 0.1`, where the mode has decayed to
$`e^{-\pi^2/10} \approx 0.37`.

# Explicit Steps
%%%
tag := "heat-equation-explicit"
%%%

Forward Euler multiplies the mode $`k` by $`1 - \Delta t\, \kappa \lambda_k` per step, with
$`\lambda_k` the magnitude of its eigenvalue. It is stable when this factor stays in $`[-1, 1]` for
the highest mode, so

$$`\Delta t \le \frac{h^2}{2\kappa}.`

With `n = 49` the limit is $`\Delta t = 1/5000`, so `500` steps to $`T = 0.1`.
{name}`ODE.solveFixedFinalInPlace` with `.euler`, below and above the limit:

```lean
/-- Forward Euler with `steps` equal steps, in place. -/
def euler (n steps : Nat) :
    ODE.FinalResult Float64 (Float64^[n]) :=
  let h := 1 / (n + 1).toFloat
  ODE.solveFixedFinalInPlace (heatInto 1 h) 0 0.1 (mode n)
    steps .euler
```
```lean (name := eulerLimit)
#eval [450, 500, 1000].map fun steps =>
  let r := euler 49 steps
  (steps, r.status, sci (l1 (r.x - exact 49 1 0.1)))
```
```leanOutput eulerLimit
[(450, SciLean.ODE.Status.success, "5.2e19"),
 (500, SciLean.ODE.Status.success, "1.6e-4"),
 (1000, SciLean.ODE.Status.success, "3.9e-5")]
```

Ten percent too few steps, and the result is of size `5e19`. The initial data is the smooth mode
alone. Rounding seeds the highest mode at about $`10^{-16}`, and its factor
$`|1 - 4 \cdot 50^2 \cdot 0.1 / 450| \approx 1.2` per step does the rest. The status is
`.success`: the fixed-step solvers check only for `NaN` ({ref "ode-methods-fixed"}[Fixed steps]).

## Adaptive Steps
%%%
tag := "heat-equation-adaptive"
%%%

{name}`ODE.solveFinalInPlace` chooses the step itself. Its error control keeps the high modes
small, which forces the step under the stability limit of `dopri5`, about
$`3.3 / (4\kappa/h^2)`:

```lean
/-- Dormand–Prince in place, with tolerances below the
space error. -/
def adaptive (n : Nat) :
    ODE.FinalResult Float64 (Float64^[n]) :=
  let h := 1 / (n + 1).toFloat
  ODE.solveFinalInPlace (heatInto 1 h) 0 0.1 (mode n)
    .dopri5 { rtol := 1e-6, atol := 1e-9 }
```
```lean (name := adaptiveSteps)
#eval [24, 49, 99].map fun n =>
  let r := adaptive n
  (n, r.steps, r.evals, sci (l1 (r.x - exact n 1 0.1)))
```
```leanOutput adaptiveSteps
[(24, 66, 422, "3.2e-4"), (49, 272, 1910, "7.9e-5"), (99, 1184, 8282, "1.9e-5")]
```

This is the stiffness made visible. Each doubling of the grid divides the error by 4, the space
error $`O(h^2)`, and multiplies the steps by 4, as $`1/h^2`. The solution is the same smooth mode
on every grid; the steps follow the highest eigenvalue, not the solution. At `n = 999` the run
would need about $`1184 \cdot 10^2 \approx 120\,000` steps, beyond the default `maxSteps` of
`100000`.

## No Copies
%%%
tag := "heat-equation-copies"
%%%

The in-place solvers allocate one buffer per stage and pass it to the right-hand side in every
call ({ref "ode-in-place"}[Final state and in place]). Wrapping `du` in {name}`dbgTraceIfShared`
shows whether a call would copy it ({ref "views-in-place"}[When an update is in place]):

```lean
def heatTraced {n : Nat} (κ h : Float64) (t : Float64)
    (u du : Float64^[n]) : Float64^[n] :=
  heatInto κ h t u (dbgTraceIfShared "du" du)

def adaptiveTraced (n : Nat) :
    ODE.FinalResult Float64 (Float64^[n]) :=
  let h := 1 / (n + 1).toFloat
  ODE.solveFinalInPlace (heatTraced 1 h) 0 0.1 (mode n)
    .dopri5 { rtol := 1e-6, atol := 1e-9 }
```
```lean (name := traced)
#eval
  let r := adaptiveTraced 49
  (r.steps, r.evals)
```
```leanOutput traced
shared RC du
shared RC du
shared RC du
shared RC du
shared RC du
shared RC du
shared RC du
```
```leanOutput traced
(272, 1910)
```

Seven messages for 1910 calls. The solver starts the seven stage buffers of `dopri5` as one shared
zero tensor, so the first write into each copies it: that copy is the buffer's allocation. In every
later call the buffer is unique, and `laplacian1DInPlace` and `κ •` write into it. The initial
state is consumed the same way: `mode n` becomes the solver's state.

The in-place form changes no number. {name}`ODE.solveFinalInPlace_eq` says so at every scalar, and
the pure form, which allocates a new tensor in every call, gives the same run:

```lean (name := pureSame)
#eval
  let h : Float64 := 1 / 50
  let r := ODE.solveFinal
    (fun _ u => FinDiff.laplacian1D (.dirichlet 0 0) h u)
    0 0.1 (mode 49) .dopri5 { rtol := 1e-6, atol := 1e-9 }
  (r.steps, r.evals, l1 (r.x - (adaptive 49).x))
```
```leanOutput pureSame
(272, 1910, 0.000000)
```

# Implicit Steps by Hand
%%%
tag := "heat-equation-implicit"
%%%

The θ-method takes the step $`\tau` by solving

$$`(I - \theta\tau\kappa L_h)\, u^{m+1} = u^m + (1 - \theta)\tau\kappa L_h u^m.`

$`\theta = 1` is backward Euler, first order; $`\theta = 1/2` is Crank–Nicolson, second order.
Both are stable for every $`\tau`. In 1D the matrix is tridiagonal.
{name}`FinDiff.Stencil.tridiagonal` gives the bands of $`L_h`, and the bands of $`I - c L_h`
follow by whole-tensor arithmetic (`1` is the tensor of ones). The matrix is the same in every
step, and each step is one right-hand side and one {name}`LinearAlgebra.solveTridiagonal`:

```lean
/-- The θ-method for `u' = κ L_h u` from `u0` to `T`,
in `steps` equal steps; `none` if a solve fails. -/
def thetaMethod {n : Nat} (θ κ T : Float64) (steps : Nat)
    (u0 : Float64^[n]) : Option (Float64^[n]) := Id.run do
  let h := 1 / (n + 1).toFloat
  let τ := T / steps.toFloat
  let bc : FinDiff.Boundary Float64 := .dirichlet 0 0
  let (lo, di, up) :=
    FinDiff.Stencil.secondCentral2.tridiagonal bc h n
  let c := θ * τ * κ
  let (lo, di, up) := ((-c) • lo, 1 - c • di, (-c) • up)
  let mut u := u0
  for _ in [0:steps] do
    let rhs := Axpy.axpy ((1 - θ) * τ * κ)
      (FinDiff.laplacian1D bc h u) u
    match LinearAlgebra.solveTridiagonal lo di up rhs with
    | some v => u := v
    | none => return none
  return some u

def thetaError (θ : Float64) (n steps : Nat) : String :=
  match thetaMethod θ 1 0.1 steps (mode n) with
  | some u => sci (l1 (u - exact n 1 0.1))
  | none => "failed"
```

The time loop is a recurrence, so it is a loop; the work inside it is whole-tensor operations
({ref "performance-kernels"}[Kernels, not element loops]). On `n = 999` nodes, where explicit
`dopri5` would exceed `maxSteps`, backward Euler and Crank–Nicolson:

```lean (name := thetaConv)
#eval [10, 20, 40, 80].map fun steps =>
  (steps, thetaError 1 999 steps, thetaError 0.5 999 steps)
```
```leanOutput thetaConv
[(10, "1.1e-2", "1.9e-4"), (20, "5.7e-3", "4.7e-5"), (40, "2.9e-3", "1.2e-5"), (80, "1.4e-3", "2.8e-6")]
```

Backward Euler halves its error with each doubling of the steps, Crank–Nicolson divides it by 4.
Ten Crank–Nicolson steps of $`\tau = 0.01`, twenty thousand times the explicit limit $`h^2/2`, give
`2e-4`. The time error dominates here, since the space error at `n = 999` is about `2e-7`. On the
coarser grid `n = 99` the space error, `1.9e-5` above, is reached at 20 steps, and more steps do
not help:

```lean (name := thetaFloor)
#eval [10, 20, 40, 80].map fun steps =>
  thetaError 0.5 99 steps
```
```leanOutput thetaFloor
["1.7e-4", "2.9e-5", "7.5e-6", "1.6e-5"]
```

The dip at 40 steps is a cancellation: the time and space errors have opposite signs.

The matrix $`I - c L_h` is strictly diagonally dominant, with the diagonal $`1 + 2c/h^2` against
the off-diagonals $`c/h^2`. So at ℝ the solve never returns `none`:

```lean (name := dominant)
#check LinearAlgebra.solveTridiagonal_isSome_of_dominant
```
```leanOutput dominant
SciLean.LinearAlgebra.solveTridiagonal_isSome_of_dominant {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Array ℝ)]
  [HasFlatRepr Y (Array ℝ) nY] [AddGroupOps Y] [SMul ℝ Y] {n : ℕ} (lower diag upper : ℝ^[n]) (b : Y^[n])
  (hdom : ∀ (i : Fin n), ((if 0 < ↑i then |lower[i]| else 0) + if ↑i + 1 < n then |upper[i]| else 0) < |diag[i]|) :
  (LinearAlgebra.solveTridiagonal lower diag upper b).isSome = true
```

The `Option` is still matched in the loop: at `Float64` the margin of dominance can drown in
rounding, for example when $`h^2` underflows.

# Two Dimensions
%%%
tag := "heat-equation-2d"
%%%

On the unit square, $`u_t = \kappa \Delta u` with zero boundary values, the mode
$`\sin \pi x \sin \pi y` decays as $`e^{-2\kappa\pi^2 t}`. The grid is `Float64^[n, n]`, indexed
`u[i, j]`, and the mode is the outer product of the 1D mode:

```lean
def mode2 (n : Nat) : Float64^[n, n] :=
  let s := mode n
  ⊞ i j => s[i] * s[j]

def exact2 (n : Nat) (κ t : Float64) : Float64^[n, n] :=
  ROps.exp (-2 * κ * piF * piF * t) • mode2 n

def l1₂ {n : Nat} (x : Float64^[n, n]) : Float64 :=
  x.mapSum ROps.abs / (n * n).toFloat
```

The explicit run is the 1D one with {name}`FinDiff.laplacian2DInPlace`, to $`T = 0.05`. The highest
eigenvalue doubles to about $`8/h^2`, so the Euler limit halves to $`h^2/(4\kappa)`:

```lean
/-- `κ Δ_h u`, written into `du`. -/
def heatInto2 {n : Nat} (κ h : Float64) (_ : Float64)
    (u du : Float64^[n, n]) : Float64^[n, n] :=
  κ • FinDiff.laplacian2DInPlace (.dirichlet 0 0) h h u du

def adaptive2 (n : Nat) :
    ODE.FinalResult Float64 (Float64^[n, n]) :=
  let h := 1 / (n + 1).toFloat
  ODE.solveFinalInPlace (heatInto2 1 h) 0 0.05 (mode2 n)
    .dopri5 { rtol := 1e-6, atol := 1e-9 }
```
```lean (name := adaptive2D)
#eval [15, 31].map fun n =>
  let r := adaptive2 n
  (n, r.steps, sci (l1₂ (r.x - exact2 n 1 0.05)))
```
```leanOutput adaptive2D
[(15, 21, "5.4e-4"), (31, 105, "1.3e-4")]
```

The steps grow from 21 to 105 when `n` doubles, roughly as $`1/h^2`, as in 1D.

The implicit step in 2D has no tridiagonal matrix. $`I - c\Delta_h` is symmetric positive definite,
so {name}`LinearAlgebra.cgInPlace` solves it matrix-free. The operator writes into the solver's
buffer: `laplacian2DInPlace` fills `dst`, `(-c) •` scales it, and {name}`Axpy.axpy` adds `v` into
it. Crank–Nicolson, with CG warm-started from the current state:

```lean
/-- Crank–Nicolson for `u_t = κ Δu` on the unit square,
with CG for each step. Returns the state and the total
number of CG iterations. -/
def crankNicolson2 {n : Nat} (κ T : Float64) (steps : Nat)
    (u0 : Float64^[n, n]) :
    Float64^[n, n] × Nat := Id.run do
  let h := 1 / (n + 1).toFloat
  let c := T / steps.toFloat * κ / 2
  let bc : FinDiff.Boundary Float64 := .dirichlet 0 0
  let cfg : LinearAlgebra.KrylovConfig Float64 :=
    { LinearAlgebra.KrylovConfig.ofDim (n * n) with
        rtol := 1e-10 }
  let mut u := u0
  let mut iterations := 0
  for _ in [0:steps] do
    let rhs := Axpy.axpy c (FinDiff.laplacian2D bc h h u) u
    let r := LinearAlgebra.cgInPlace (K := Float64)
      (fun v dst => Axpy.axpy 1 v
        ((-c) • FinDiff.laplacian2DInPlace bc h h v dst))
      rhs u cfg
    iterations := iterations + r.iterations
    u := r.x
  return (u, iterations)
```
```lean (name := cn2D)
#eval [15, 31, 63].map fun n =>
  let (u, iterations) := crankNicolson2 1 0.05 20 (mode2 n)
  (n, iterations, sci (l1₂ (u - exact2 n 1 0.05)))
```
```leanOutput cn2D
[(15, 26, "5.1e-4"), (31, 49, "9.5e-5"), (63, 98, "3.2e-7")]
```

Twenty steps give errors of the size of the explicit run's on `n = 15` and `n = 31`. At `n = 63`
the time and space errors nearly cancel, as at 40 steps in 1D; the error is not that small in
general. The CG iterations grow like $`n`, the square root of the condition number
$`1 + 8c/h^2`; the explicit steps grow like $`n^2`.

# What Is Missing
%%%
tag := "heat-equation-missing"
%%%

- No implicit ODE method ({ref "ode"}[ODEs]). Backward Euler, Crank–Nicolson, BDF or Radau are
  user code, with the linear solve written out as above. A nonlinear reaction term would also need
  a Newton iteration per step by hand.
- {name}`LinearAlgebra.solveTridiagonal` returns a new tensor, so each implicit 1D step allocates
  its result. There is no form that writes into a destination, as `cgInPlace` does, and no
  factorization of the matrix to reuse across steps.
- The fixed-step solvers report `.success` for a blown-up run; only a `NaN` is caught.
- Nothing is proved about the method of lines as a whole: not the stability limit of the explicit
  steps, not the stability of the θ-method, not the convergence to the PDE. The pieces have their
  theorems: the eigenvalues of $`L_h`, the consistency of the second difference, the in-place
  equalities and the success of the tridiagonal solve.
- No 3D Laplacian, and one boundary for all four sides in 2D
  ({ref "finite-differences-missing"}[What is missing] in Finite Differences).

```lean -show
end HeatEquationChapter
```
