import VersoManual
import SciLean.Optimization
import SciLean.FiniteDifferences
import SciLean.LinearAlgebra
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Fitting a Model" =>
%%%
tag := "fitting"
%%%

A damped oscillation

$$`y(t) = A\, e^{-γ t} \cos(ω t + φ)`

is measured at the times $`t_0, …, t_{m-1}`, with noise. Its parameters $`θ = (A, γ, ω, φ)` are
estimated by nonlinear least squares:

$$`θ^* = \operatorname{arg\,min}_θ \tfrac12 \|r(θ)\|^2, \qquad r_i(θ) = A\, e^{-γ t_i} \cos(ω t_i + φ) - y_i.`

SciLean has no nonlinear least-squares solver
({ref "optimization-missing"}[What is missing]). The chapter minimizes the loss with
{name}`Optim.minimize` and a gradient from NumLeanAD, checks it against finite differences, solves
the part of the model that is linear in the parameters with {name}`LinearAlgebra.lstsq`, and builds
Gauss–Newton as user code.

```lean -show
namespace FittingChapter
```

# Reproducible Data
%%%
tag := "fitting-data"
%%%

NumLean has no random numbers. A hash of the index gives a reproducible sequence. SplitMix64 maps
`k` to 64 bits, and the top 53 bits are a uniform number in `[0, 1)`. Box–Muller turns two of them
into a standard normal number:

```lean
def uniform (k : Nat) : Float64 :=
  let z : UInt64 := (k.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z >>> 11).toFloat / 9007199254740992.0

def gauss (k : Nat) : Float64 :=
  let u₁ := uniform (2 * k)
  let u₂ := uniform (2 * k + 1)
  ROps.sqrt (-2 * ROps.log (1 - u₁)) *
    ROps.cos (6.283185307179586 * u₂)
```

Unlike a generator with a state, a hash needs no loop: the noise is a `⊞` tensor whose entry `i` is
`σ · gauss i`.

The model and the residual are generic in the scalar ({ref "generic-code"}[Generic code]). The
attribute `@[autodiff θ]` generates their derivative rules in `θ`
({ref "own-functions"}[Your own functions]):

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[autodiff θ]
def model {m : Nat} (t : R^[m]) (θ : R^[4]) : R^[m] :=
  ⊞ (i : Fin m) =>
    θ[0] * ROps.exp (-θ[1] * t[i]) *
      ROps.cos (θ[2] * t[i] + θ[3])

@[autodiff θ]
def residual {m : Nat} (t y : R^[m]) (θ : R^[4]) : R^[m] :=
  model t θ - y

end Generic
```

The data are sixty samples on `[0, 12)`, with $`θ = (2, 0.3, 1.5, 0.4)` and $`σ = 0.05`:

```lean
def m : Nat := 60
def ts : Float64^[m] := ⊞ (i : Fin m) => 0.2 * i.val.toFloat
def θTrue : Float64^[4] := ⊞[2.0, 0.3, 1.5, 0.4]
def σ : Float64 := 0.05
def noise : Float64^[m] := ⊞ (i : Fin m) => σ * gauss i.val
def ys : Float64^[m] := model ts θTrue + noise
```

The noise has mean near `0` and norm near $`σ \sqrt m ≈ 0.387`:

```lean (name := noiseStats)
#eval (noise.dot (Tensor.replicate 1) / 60,
  (RNorm.rnorm noise : Float64))
```
```leanOutput noiseStats
(-0.005171, 0.375043)
```

# The Loss and Its Gradient
%%%
tag := "fitting-gradient"
%%%

The loss is $`\tfrac12 \|r\|^2`. NumLeanAD has no rule for `RNorm.rnorm`, so it is written with
`dot` ({ref "ad-tensors-loops-missing"}[Operations without rules]). The oracle pairs it with its
gradient from `∇!`, as in {ref "optimization-rosenbrock"}[Rosenbrock with an AD gradient]:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[autodiff θ]
def loss {m : Nat} (t y : R^[m]) (θ : R^[4]) : R :=
  let r := residual t y θ
  r.dot r / 2

def lossFg {m : Nat} (t y : R^[m]) (θ : R^[4]) :
    R × R^[4] :=
  (loss t y θ, ∇! (θ' := θ), loss t y θ')

end Generic
```

The data `t` and `y` are arguments: the generated rules differentiate in `θ` only, and the same
`lossFg` fits any data set. At the starting guess $`θ_0 = (1, 0.1, 1.4, 0)` the gradient agrees with
central differences ({name}`FinDiff.Derivatives.gradient`):

```lean
def θ₀ : Float64^[4] := ⊞[1.0, 0.1, 1.4, 0.0]
```
```lean (name := gradStart)
#eval ((lossFg ts ys θ₀).2,
  FinDiff.Derivatives.gradient (loss ts ys) θ₀)
```
```leanOutput gradStart
([1.718590,-25.469517,-21.465287,-6.519339], [1.718590,-25.469517,-21.465287,-6.519339])
```

Six digits hide the difference. Scaled by `10¹⁰`, it is `5 · 10⁻⁸` in norm:

```lean (name := gradDiff)
#eval (RNorm.rnorm ((lossFg ts ys θ₀).2 -
  FinDiff.Derivatives.gradient (loss ts ys) θ₀) : Float64)
  * 1e10
```
```leanOutput gradDiff
525.279629
```

# Minimizing the Loss
%%%
tag := "fitting-minimize"
%%%

{name}`Optim.minimize` with its defaults is L-BFGS with a strong Wolfe line search
({ref "optimization-methods"}[Methods and line searches]):

```lean
def fit : Optim.Result Float64 (Float64^[4]) :=
  Optim.minimize (lossFg ts ys) θ₀
```
```lean (name := fitEval)
#eval (fit.status, fit.iterations, fit.evals, fit.f)
```
```leanOutput fitEval
(SciLean.Optim.Status.converged, 19, 29, 0.068881)
```

The recovered parameters and their errors:

```lean (name := fitX)
#eval (fit.x, fit.x - θTrue)
```
```leanOutput fitX
([1.994818,0.293915,1.499664,0.402404], [-0.005182,-0.006085,-0.000336,0.002404])
```

The loss at the fit is below the loss at the true parameters, $`\tfrac12 \|\text{noise}\|^2`. The
fit is the minimizer for these data; the true parameters are not:

```lean (name := lossTrue)
#eval loss ts ys θTrue
```
```leanOutput lossTrue
0.070328
```

The residual norm is $`\sqrt{2 · 0.068881} ≈ 0.371`, close to $`σ \sqrt{m - 4} ≈ 0.374`, the
expected norm with four fitted parameters.

The errors are compared with the standard errors in
{ref "fitting-std-err"}[Standard errors] below, which need the Jacobian.

From a poor guess of the frequency, $`ω = 0.7`, L-BFGS reaches the same loss at other
parameters:

```lean
def θPoor : Float64^[4] := ⊞[1.0, 0.1, 0.7, 0.0]
def fitPoor : Optim.Result Float64 (Float64^[4]) :=
  Optim.minimize (lossFg ts ys) θPoor
```
```lean (name := poorFit)
#eval (fitPoor.status, fitPoor.iterations, fitPoor.f)
```
```leanOutput poorFit
(SciLean.Optim.Status.converged, 42, 0.068881)
```
```lean (name := poorX)
#eval fitPoor.x
```
```leanOutput poorX
[-1.994818,0.293915,1.499664,3.543997]
```

This is the same curve: $`-A \cos(ωt + φ + π) = A \cos(ωt + φ)`, and $`3.543997 - 0.402404 = π`
to six digits. The parameters are determined only up to this symmetry, and up to multiples of
$`2π` in $`φ`. The next section removes it.

# A Finite-Difference Oracle
%%%
tag := "fitting-fd"
%%%

Without NumLeanAD, the gradient comes from central differences, `2 · 4 = 8` calls of `loss` per
gradient:

```lean
def fitFD : Optim.Result Float64 (Float64^[4]) :=
  Optim.minimize (fun θ =>
    (loss ts ys θ,
     FinDiff.Derivatives.gradient (loss ts ys) θ)) θ₀
```
```lean (name := fitFDEval)
#eval (fitFD.status, fitFD.iterations, fitFD.evals,
  (RNorm.rnorm (fitFD.x - fit.x) : Float64) * 1e10)
```
```leanOutput fitFDEval
(SciLean.Optim.Status.converged, 19, 29, 6.745224)
```

The run takes the same steps. Its 29 oracle calls are `29 · 9 = 261` calls of `loss`, against 29
calls and 29 reverse passes with `∇!`. The two fits differ by `7 · 10⁻¹⁰`, far below the
standard errors. Here the loss is not flat near the minimum, as the Rosenbrock valley is
({ref "optimization-fd"}[A finite-difference oracle]), and the difference noise does not matter.

:::table +header
*
  * Oracle
  * Iterations
  * Oracle calls
  * Calls of `loss`
  * Distance to the AD fit
*
  * `∇!`
  * 19
  * 29
  * 29, plus 29 reverse passes
  * `0`
*
  * central differences
  * 19
  * 29
  * 261
  * `7 · 10⁻¹⁰`
:::

# The Linear Part
%%%
tag := "fitting-linear"
%%%

For fixed $`γ` and $`ω` the model is linear in two parameters:

$$`A\, e^{-γ t} \cos(ω t + φ) = a\, e^{-γ t} \cos ω t - b\, e^{-γ t} \sin ω t, \qquad a = A \cos φ,\ b = A \sin φ.`

{name}`LinearAlgebra.lstsq` ({ref "linear-algebra-least-squares"}[QR and least squares]) solves for
$`(a, b)`, and $`A = \sqrt{a^2 + b^2}`, $`φ = \operatorname{atan2}(b, a)`:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def design {m : Nat} (t : R^[m]) (γ ω : R) : R^[m, 2] :=
  ⊞ (i : Fin m) (j : Fin 2) =>
    let e := ROps.exp (-γ * t[i])
    if j = 0 then e * ROps.cos (ω * t[i])
    else -(e * ROps.sin (ω * t[i]))

def amplitudePhase {m : Nat} (t y : R^[m]) (γ ω : R) :
    Option (R × R) :=
  (LinearAlgebra.lstsq (design t γ ω) y).map
    fun (ab : R^[2]) =>
      (ROps.sqrt (ab.dot ab), ROps.atan2 ab[1] ab[0])

end Generic
```

The result has $`A ≥ 0` and $`φ ∈ (-π, π]`. At the fitted $`γ` and $`ω` the linear solve
returns the fitted $`A` and $`φ`, as it must at a minimizer of the whole problem:

```lean (name := linearAtFit)
#eval (amplitudePhase ts ys fit.x[1] fit.x[2],
  (fit.x[0], fit.x[3]))
```
```leanOutput linearAtFit
(some (1.994818, 0.402404), 1.994818, 0.402404)
```

At the $`γ` and $`ω` of the run from the poor start, it gives the same pair. This is the
normal form of a fit:

```lean (name := linearPoor)
#eval amplitudePhase ts ys fitPoor.x[1] fitPoor.x[2]
```
```leanOutput linearPoor
some (1.994818, 0.402404)
```

The tensor in the lambda is named `ab`. A tensor named `c` cannot be read as `c[0]`: Mathlib's
cycle notation `c[…]` for permutations takes the term, and the error is about `Equiv.Perm`:

```lean +error (name := cycleClash)
def sumTwo (c : Float64^[2]) : Float64 := c[0] + c[1]
```
```leanOutput cycleClash
failed to synthesize instance of type class
  HAdd (Equiv.Perm ℕ) (Equiv.Perm ℕ) Float64

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

# Gauss–Newton
%%%
tag := "fitting-gauss-newton"
%%%

Gauss–Newton replaces the residual by its linearization and solves a linear least-squares
problem at every step:

$$`θ_{k+1} = θ_k + d_k, \qquad d_k = \operatorname{arg\,min}_d \|J(θ_k)\, d + r(θ_k)\|.`

NumLeanAD has no Jacobian form. A column of $`J` is a directional derivative, so `∂>!` in the
direction of the unit vector $`e_j` gives column `j`: four forward passes for four parameters.
The columns are kept in a `Vector` and read into the matrix:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def jacobianAD {m : Nat} (t y : R^[m]) (θ : R^[4]) :
    R^[m, 4] :=
  let column (j : Fin 4) : R^[m] :=
    let e : R^[4] := (0 : R^[4]).set j 1
    (∂>! (θ' := θ; e), residual t y θ').2
  let cols := Vector.ofFn column
  let J : R^[m, 4] :=
    ⊞ (i : Fin m) (j : Fin 4) => cols[j][i]
  J
```
```lean (name := printJac)
#print jacobianAD
```
```leanOutput printJac
def FittingChapter.jacobianAD : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {m : ℕ} → R^[m] → R^[m] → R^[4] → R^[m, 4] :=
fun {R Rs} [RealModelOps R Rs] {m} t y θ =>
  have column := fun j =>
    have e := Tensor.set 0 j 1;
    (have y := residual.fwdDeriv t y θ e;
      y).2;
  have cols := Vector.ofFn column;
  have J := ⊞ i j => cols[j][i];
  J
```

Each column calls the program `residual.fwdDeriv` that the attribute generated: one pass for the
value and the tangent together. The columns agree with {name}`FinDiff.Derivatives.jacobian`
(scaled by `10¹⁰`):

```lean (name := jacFD)
#eval
  let Jfd :=
    FinDiff.Derivatives.jacobian (residual ts ys) θ₀
  (RNorm.rnorm (jacobianAD ts ys θ₀ - Jfd) : Float64) * 1e10
```
```leanOutput jacFD
159.887538
```

The difference is `1.6 · 10⁻⁸` in the Frobenius norm. The difference Jacobian costs eight calls of
`residual`, the AD Jacobian four forward passes.

The gradient of the loss is $`J^T r`, the residual times the Jacobian, `r *ᵥ J`:

```lean (name := jtr)
#eval (residual ts ys θ₀ *ᵥ jacobianAD ts ys θ₀,
  (lossFg ts ys θ₀).2)
```
```leanOutput jtr
([1.718590,-25.469517,-21.465287,-6.519339], [1.718590,-25.469517,-21.465287,-6.519339])
```

A step is {name}`LinearAlgebra.lstsq` of $`J` against $`-r`. It returns `none` when the columns
of $`J` are dependent, and the iteration stops there. The loop records the loss after every
step:

```lean
def gaussNewtonStep {m : Nat} (t y : R^[m]) (θ : R^[4]) :
    Option (R^[4]) :=
  let r := residual t y θ
  (LinearAlgebra.lstsq (jacobianAD t y θ) (-r)).map (θ + ·)

def gaussNewton {m : Nat} (t y : R^[m]) (θ₀ : R^[4])
    (steps : Nat) : List R × R^[4] := Id.run do
  let mut θ := θ₀
  let mut losses : List R := [loss t y θ]
  for _ in [0:steps] do
    match gaussNewtonStep t y θ with
    | some θ' => θ := θ'
    | none => break
    losses := losses ++ [loss t y θ]
  return (losses, θ)

end Generic
```

From $`θ_0`:

```lean (name := gnLosses)
#eval (gaussNewton ts ys θ₀ 8).1
```
```leanOutput gnLosses
[4.205649, 1.430735, 0.113302, 0.069265, 0.068882, 0.068881, 0.068881, 0.068881, 0.068881]
```

The loss reaches its minimum to six digits in five steps, against 19 of L-BFGS. Each step costs
four forward passes and a QR factorization of a `60 × 4` matrix. The result agrees with the
L-BFGS fit to `3 · 10⁻⁹`:

```lean (name := gnX)
#eval
  let θ := (gaussNewton ts ys θ₀ 8).2
  (θ, (RNorm.rnorm (θ - fit.x) : Float64) * 1e10)
```
```leanOutput gnX
([1.994818,0.293915,1.499664,0.402404], 32.926311)
```

Without damping, Gauss–Newton diverges from the poor start of
{ref "fitting-minimize"}[Minimizing the loss], where L-BFGS reached the minimum:

```lean (name := gnPoor)
#eval
  let (losses, θ) := gaussNewton ts ys θPoor 20
  (losses.getLast?, θ)
```
```leanOutput gnPoor
((some 1038416657373407488.000000), [-0.000000,-4.542876,13.219607,-4.174237])
```

After twenty steps the loss is `10¹⁸` and the decay rate $`γ` is negative. The full step of
Gauss–Newton trusts the linearization far from the minimum. Levenberg–Marquardt or a line search
on the step would keep it in check; neither is in SciLean.

## Standard Errors
%%%
tag := "fitting-std-err"
%%%

The usual estimate of the standard errors of the parameters is the square root of the diagonal
of $`s^2 (J^T J)^{-1}`, with $`s^2 = \|r\|^2 / (m - 4)`. With `jacobianAD` and a Cholesky
factorization ({ref "linear-algebra-cholesky"}[Cholesky]), column `j` of $`(J^T J)^{-1}` is a
solve against the unit vector $`e_j`:

```lean
def stdErr (θ : Float64^[4]) : Option (Float64^[4]) :=
  let J := jacobianAD ts ys θ
  let s2 := 2 * loss ts ys θ / (m - 4).toFloat
  (LinearAlgebra.Cholesky.factor (J.transpose *ᵥ J)).map
    fun (ch : LinearAlgebra.Cholesky Float64 (Fin 4)) =>
      ⊞ (j : Fin 4) =>
        let e : Float64^[4] := (0 : Float64^[4]).set j 1
        ROps.sqrt (s2 * (ch.solve e)[j])
```
```lean (name := stdErrEval)
#eval stdErr fit.x
```
```leanOutput stdErrEval
(some [0.035965,0.007315,0.007357,0.017089])
```

The errors of {ref "fitting-minimize"}[the fit], `(-0.0052, -0.0061, -0.0003, 0.0024)`, are
each below one standard error.

# What Is Missing
%%%
tag := "fitting-missing"
%%%

There is no nonlinear least-squares solver: no Gauss–Newton or Levenberg–Marquardt
in SciLean, and no covariance of the fitted parameters. The Gauss–Newton loop above has no damping
and no line search, and fails from a poor start. NumLeanAD has no Jacobian form, so the Jacobian
is assembled from `∂>!` columns. NumLean has no random numbers.

```lean -show
end FittingChapter
```
