import VersoManual
import NumLean
import SciLean
import SciLeanExamples.SchrodingerSpec

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean SciLean.Examples.Schrodinger
open Filter Asymptotics

#doc (Manual) "Ground State on a Ring" =>
%%%
tag := "ground-state"
%%%

An electron lives on a ring of length $`L` in a potential $`V`. What is its lowest energy, and how
does that energy change when the potential is perturbed? This chapter answers both questions with
the whole pipeline of the manual: a specification at ℝ in textbook form, a program generic in the
scalar, a run at `Float64` checked against the analytic answer, and the theorems that connect the
program to the specification.

The program and the theorems are SciLean's Schrödinger example, `SciLeanExamples/Schrodinger.lean`
and `SciLeanExamples/SchrodingerSpec.lean`. They are imported with

```
import SciLeanExamples.SchrodingerSpec
```

and live in the namespace `SciLean.Examples.Schrodinger`. The proofs are under `Internal/` and are
not part of the interface. Units are $`\hbar = m = 1`.

```lean -show
namespace GroundStateChapter
```

# The Problem at ℝ
%%%
tag := "ground-state-spec"
%%%

A function on the ring is a function on the real line with period $`L`. A state is a wavefunction
$`ψ : ℝ → ℂ` that is twice continuously differentiable, has period $`L`, and is normalized over one
period:

```lean (name := isState)
#print IsState
```
```leanOutput isState
structure SciLean.Examples.Schrodinger.IsState (L : ℝ) (ψ : ℝ → ℂ) : Prop
number of parameters: 2
fields:
  SciLean.Examples.Schrodinger.IsState.contDiff : ContDiff ℝ 2 ψ
  SciLean.Examples.Schrodinger.IsState.periodic : Function.Periodic ψ L
  SciLean.Examples.Schrodinger.IsState.normalized : ∫ (x : ℝ) in 0..L, ‖ψ x‖ ^ 2 = 1
constructor:
  SciLean.Examples.Schrodinger.IsState.mk {L : ℝ} {ψ : ℝ → ℂ} (contDiff : ContDiff ℝ 2 ψ)
    (periodic : Function.Periodic ψ L) (normalized : ∫ (x : ℝ) in 0..L, ‖ψ x‖ ^ 2 = 1) : IsState L ψ
```

The energy of a state is the kinetic plus the potential energy,

$$`E[ψ] = \int_0^L \tfrac12 |ψ'(x)|^2 + V(x)\, |ψ(x)|^2 \, dx,`

written with Mathlib's interval integral and `deriv`:

```lean (name := energyDef)
#print energy
```
```leanOutput energyDef
def SciLean.Examples.Schrodinger.energy : (ℝ → ℝ) → ℝ → (ℝ → ℂ) → ℝ :=
fun V L ψ => ∫ (x : ℝ) in 0..L, ‖deriv ψ x‖ ^ 2 / 2 + V x * ‖ψ x‖ ^ 2
```

The ground-state energy is the infimum of the energy over all states, and a ground state is a state
that attains it:

```lean (name := groundEnergyDef)
#print groundEnergy
```
```leanOutput groundEnergyDef
def SciLean.Examples.Schrodinger.groundEnergy : (ℝ → ℝ) → ℝ → ℝ :=
fun V L => ⨅ ψ, energy V L ↑ψ
```
```lean (name := isGroundState)
#print IsGroundState
```
```leanOutput isGroundState
structure SciLean.Examples.Schrodinger.IsGroundState (V : ℝ → ℝ) (L : ℝ) (ψ : ℝ → ℂ) : Prop
number of parameters: 3
parents:
  SciLean.Examples.Schrodinger.IsGroundState.toIsState : IsState L ψ
fields:
  SciLean.Examples.Schrodinger.IsState.contDiff : ContDiff ℝ 2 ψ
  SciLean.Examples.Schrodinger.IsState.periodic : Function.Periodic ψ L
  SciLean.Examples.Schrodinger.IsState.normalized : ∫ (x : ℝ) in 0..L, ‖ψ x‖ ^ 2 = 1
  SciLean.Examples.Schrodinger.IsGroundState.energy_eq : energy V L ψ = groundEnergy V L
constructor:
  SciLean.Examples.Schrodinger.IsGroundState.mk {V : ℝ → ℝ} {L : ℝ} {ψ : ℝ → ℂ} (toIsState : IsState L ψ)
    (energy_eq : energy V L ψ = groundEnergy V L) : IsGroundState V L ψ
field notation resolution order:
  SciLean.Examples.Schrodinger.IsGroundState, SciLean.Examples.Schrodinger.IsState
```

This is the problem as a textbook states it, unreduced. The wavefunction is complex, there is no
grid, no matrix and no eigenvalue equation. That the minimizer can be taken real and positive, that
it solves $`-ψ''/2 + V ψ = E_0 ψ`, and that the discrete problem approximates it are lemmas of the
proof, not part of the statement.

The `⨅` is Mathlib's infimum in ℝ, which is `0` for a set that is not bounded below. For a
continuous periodic $`V` the energy is bounded below by $`\min V`, so the infimum is the real one.
Whether it is attained is a separate question; the theorems below take it as a hypothesis.

# The Program
%%%
tag := "ground-state-program"
%%%

The program is generic in the scalar, with the binder of {ref "generic-code"}[Generic code],
including the temporary `[TensorKernelOps Rs R]` that code mapping kernels needs:

```lean (name := groundStateSig)
#check @groundState
```
```leanOutput groundStateSig
@groundState : {R Rs : Type} →
  [inst : RealModelOps R Rs] → [TensorKernelOps Rs R] → (R → R) → R → (n : ℕ) → optParam ℕ 100 → GroundState R n
```

It takes the potential `V : R → R`, the length `L`, the number of nodes `n`, and the number of
iterations, `100` by default. The nodes are $`x_i = i L / n` for $`i = 0, …, n-1`, with spacing
$`h = L / n`. The discrete Hamiltonian is

$$`H = -\tfrac12 Δ_h + \operatorname{diag}(V(x_i)),`

where $`Δ_h` is the periodic second difference of
{ref "finite-differences-laplacians"}[Laplacians and Poisson problems]. The method is inverse
iteration with the fixed shift $`σ = \min_i V(x_i) - 1`, started from the constant vector. Each
step solves the cyclic tridiagonal system $`(H - σ) y = u` with
{name}`LinearAlgebra.solveCyclicTridiagonal` ({ref "linear-algebra-tridiagonal"}[Triangular and
tridiagonal systems]) and normalizes $`y`. A step costs $`O(n)`. There is no convergence test: all
iterations run.

The result has two fields:

```lean (name := groundStateStruct)
#print GroundState
```
```leanOutput groundStateStruct
structure SciLean.Examples.Schrodinger.GroundState (R : Type) {Rs : Type} [RealModelOps R Rs] (n : ℕ) : Type
number of parameters: 4
fields:
  SciLean.Examples.Schrodinger.GroundState.energy : R
  SciLean.Examples.Schrodinger.GroundState.state : R^[n]
constructor:
  SciLean.Examples.Schrodinger.GroundState.mk {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (energy : R) (state : R^[n]) :
    GroundState R n
```

`state` holds $`ψ_i ≈ ψ(x_i)`, real, positive, and normalized to $`h \sum_i ψ_i^2 = 1`. `energy` is
$`h \sum_i ψ_i (Hψ)_i`, computed from the final state. {name}`GroundState.expect` computes
$`h \sum_i f(x_i) ψ_i^2`, the expectation value of a function of the position. It needs the same
`L` as the run; nothing checks it.

## The Potential, Written Once

The potential of this chapter is $`V_λ(x) = λ \cos(2π x)` on a ring of length $`L = 1`, with its
derivative in $`λ`, $`\partial_λ V_λ(x) = \cos(2π x)`. Both are written once, generic in the
scalar, with {name}`ROps.cos` and {name}`ROps.pi`:

```lean
variable {R Rs : Type} [RealModelOps R Rs]

def V (lam x : R) : R :=
  lam * ROps.cos (2 * ROps.pi * x)

def dV (_lam x : R) : R :=
  ROps.cos (2 * ROps.pi * x)
```

At ℝ these are the textbook functions, by definition:

```lean
theorem V_real (lam x : ℝ) :
    V lam x = lam * Real.cos (2 * Real.pi * x) := rfl

theorem dV_real (lam x : ℝ) :
    dV lam x = Real.cos (2 * Real.pi * x) := rfl
```

`simp` does not prove these: there is no `simp` lemma that turns `ROps.cos` at ℝ into
`Real.cos`. `rfl` does, since the `ROps ℝ` instance is built from `Real.cos` and `Real.pi`.

The same `V` runs at `Float64` in the next section and appears at ℝ in the theorems after it.

# A Run at Float64
%%%
tag := "ground-state-run"
%%%

With 64 nodes:

```lean
def run64 : GroundState Float64 64 :=
  groundState (V 1) 1 64
```
```lean (name := run64Energy)
#eval run64.energy
```
```leanOutput run64Energy
-0.025322
```

The state is positive and normalized:

```lean (name := run64State)
#eval (Tensor.minEntry run64.state,
  (1 / 64 : Float64) * run64.state.dot run64.state)
```
```leanOutput run64State
(0.949068, 1.000000)
```

## The Discrete Problem

The computed pair solves the discrete eigenvalue problem $`Hψ = Eψ`. The residual
$`\|Hψ - Eψ\| / \|ψ\|` is assembled from the public operators:

```lean
def residual (lam : Float64) (n : Nat) : Float64 :=
  let h : Float64 := 1 / n.toFloat
  let g := groundState (V lam) 1 n
  let ψ := g.state
  let Vx : Float64^[n] := ⊞ i => V lam (i.val.toFloat * h)
  let Hψ := (-(1 / 2) : Float64) •
      FinDiff.laplacian1D .periodic h ψ
    + Vx.zipWith (· * ·) ψ
  RNorm.rnorm (Hψ - g.energy • ψ) / RNorm.rnorm ψ
```

The norm of $`H` is about $`2 / h^2 = 2 n^2`, so the natural unit of the residual is
$`2 n^2` times the machine precision. In that unit it is below one:

```lean (name := residualEval)
#eval residual 1 64 / (ROps.machinePrec * 2 * 64 ^ 2)
```
```leanOutput residualEval
0.278341
```

The library computes no such estimate for the user; the result has no error field.

It is also the lowest eigenvalue of $`H`. The dense matrix, from the stencil's
{name}`FinDiff.Stencil.toMatrix`, goes to the Schur form of
{ref "linear-algebra-schur"}[Schur form]:

```lean
def hamiltonian (lam : Float64) (n : Nat) :
    Float64^[n, n] :=
  let h : Float64 := 1 / n.toFloat
  let D := FinDiff.Stencil.secondCentral2.toMatrix
    .periodic h n
  ⊞ i j => -(1 / 2) * D[i, j]
    + (if i = j then V lam (i.val.toFloat * h) else 0)
```
```lean (name := schurCheck)
#eval
  let s := LinearAlgebra.schur (hamiltonian 1 64)
  let e0 := Tensor.minEntry s.eigenvalues.1
  (s.status == .converged, e0,
    (run64.energy - e0) / (ROps.machinePrec * 2 * 64 ^ 2))
```
```leanOutput schurCheck
(true, -0.025322, -0.978178)
```

In the same unit the two values agree to one rounding of a dense solve.

## The Analytic Answer

With $`z = π x` the equation $`-ψ''/2 + λ \cos(2π x) ψ = E ψ` becomes Mathieu's equation
$`ψ_{zz} + (a - 2 q \cos 2z) ψ = 0` with $`a = 2E/π^2` and $`q = λ/π^2`. The ground state belongs
to the characteristic value $`a_0(q)`, so $`E_0(λ) = \tfrac{π^2}{2} a_0(λ/π^2)`, with the series

$$`a_0(q) = -\frac{q^2}{2} + \frac{7 q^4}{128} - \frac{29 q^6}{2304} + \frac{68687 q^8}{18874368} - \cdots`

At $`q = 1/π^2 ≈ 0.1` the omitted terms are below $`10^{-12}`. The series and its derivative,
$`dE_0/dλ = \tfrac12 a_0'(λ/π^2)`, at `Float64`:

```lean
def exactE (lam : Float64) : Float64 :=
  let π : Float64 := ROps.pi
  let q := lam / π ^ 2
  π ^ 2 / 2 * (-q ^ 2 / 2 + 7 * q ^ 4 / 128
    - 29 * q ^ 6 / 2304 + 68687 * q ^ 8 / 18874368)

def exactDE (lam : Float64) : Float64 :=
  let π : Float64 := ROps.pi
  let q := lam / π ^ 2
  (-q + 7 * q ^ 3 / 32 - 29 * q ^ 5 / 384
    + 68687 * q ^ 7 / 2359296) / 2
```
```lean (name := exactEval)
#eval (exactE 1, exactDE 1)
```
```leanOutput exactEval
(-0.025302, -0.050547)
```

The run with 64 nodes is off by $`2 \cdot 10^{-5}`. Refining the grid, the error divided by
$`h^2` settles at a constant, so the error is $`O(h^2)`:

```lean (name := h2Table)
#eval [16, 32, 64, 128, 256].map fun n =>
  let e := (groundState (V 1) 1 n).energy
  let h : Float64 := 1 / n.toFloat
  (e, (e - exactE 1) / h ^ 2)
```
```leanOutput h2Table
[(-0.025629, -0.083737), (-0.025383, -0.083254), (-0.025322, -0.083134), (-0.025307, -0.083104), (-0.025303, -0.083096)]
```

## Iterations

The iteration error decays geometrically. Each step multiplies the energy error by
$`ρ^2`, with $`ρ = (E_0 - σ)/(E_1 - σ)`. Here $`σ = -2` and the first excited energy is
$`E_1 ≈ 2π^2`, the kinetic energy of $`e^{2πix}`:

```lean (name := iterRatio)
#eval
  let π : Float64 := ROps.pi
  let ρ := (exactE 1 + 2) / (2 * π ^ 2 + 2)
  let err := fun k =>
    (groundState (V (1 : Float64)) 1 256 k).energy
      - (groundState (V (1 : Float64)) 1 256).energy
  (ρ ^ 2, [0, 1, 2, 3].map fun k => err (k + 1) / err k)
```
```leanOutput iterRatio
(0.008251, [0.008246, 0.008236, 0.008236, 0.008234])
```

After four steps the error is below $`10^{-10}`; the default of 100 steps is far more than this
potential needs. A potential whose two lowest energies are close has $`ρ` near 1 and needs more.

## The Response to the Potential

The derivative of the ground energy in $`λ` is the expectation value of $`\partial_λ V` in the ground
state (Hellmann–Feynman). {name}`GroundState.expect` computes it from one run. A central difference
of two runs gives the same number, and both agree with the series:

```lean (name := hellmannFeynman)
#eval
  let E := fun lam : Float64 =>
    (groundState (V lam) 1 256).energy
  let δ : Float64 := 1e-3
  ((groundState (V (1 : Float64)) 1 256).expect (dV 1) 1,
    (E (1 + δ) - E (1 - δ)) / (2 * δ),
    exactDE 1)
```
```leanOutput hellmannFeynman
(-0.050550, -0.050550, -0.050547)
```

# The Theorems
%%%
tag := "ground-state-theorems"
%%%

The guarantees are in `SciLeanExamples/SchrodingerSpec.lean`. They are about the same
{name}`groundState` at `R := ℝ`, for a potential `V : ℝ → ℝ → ℝ` that depends on a parameter.
They speak of a sequence of runs: run `j` uses `n j` nodes and `k j` iterations.

## The Energy

```lean (name := energyIsBigO)
#check @groundState_energy_isBigO
```
```leanOutput energyIsBigO
groundState_energy_isBigO : ∀ (V : ℝ → ℝ → ℝ) (L lam : ℝ) (n k : ℕ → ℕ),
  ContDiff ℝ 2 ↿V →
    0 < L →
      (∀ (lam : ℝ), Function.Periodic (V lam) L) →
        (∃ ψ, IsGroundState (V lam) L ψ) →
          Tendsto n atTop atTop →
            ∃ q ∈ Set.Ico 0 1,
              (fun j => (groundState (V lam) L (n j) (k j)).energy - groundEnergy (V lam) L) =O[atTop] fun j =>
                (L / ↑(n j)) ^ 2 + q ^ k j
```

In words: for a potential that is $`C^2` jointly in the parameter and the position, periodic with
period $`L > 0`, with a ground state, and grids that are refined without bound, the computed energy
minus the infimum of the specification is

$$`O\!\left(h_j^2 + q^{k_j}\right), \qquad h_j = L / n_j,`

for some $`q < 1` that is the same on every grid. The $`h^2` term is the
{ref "ground-state-run"}[table above]; the $`q^k` term is the geometric decay of the iterations.
The number of iterations `k` is arbitrary: with `k` fixed, the theorem still bounds the error, by a
constant.

The theorem gives no constants. It does not say which `n` and `k` reach a given accuracy, and `q`
is not computed; the run above measured it. The error is signed: the theorem bounds the difference,
not just from above.

## The Derivative

```lean (name := expectTendsto)
#check @groundState_expect_tendsto
```
```leanOutput expectTendsto
groundState_expect_tendsto : ∀ (V dV : ℝ → ℝ → ℝ) (L lam : ℝ) (n k : ℕ → ℕ),
  ContDiff ℝ 2 ↿V →
    0 < L →
      (∀ (lam : ℝ), Function.Periodic (V lam) L) →
        (∀ (lam x : ℝ), HasDerivAt (fun lam => V lam x) (dV lam x) lam) →
          (∃ ψ, IsGroundState (V lam) L ψ) →
            DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam →
              Tendsto n atTop atTop →
                Tendsto k atTop atTop →
                  Tendsto (fun j => (groundState (V lam) L (n j) (k j)).expect (dV lam) L) atTop
                    (nhds (deriv (fun lam => groundEnergy (V lam) L) lam))
```

With `dV` the derivative of `V` in the parameter, the computed expectation value converges to
$`dE_0/dλ`, the derivative of the infimum. This needs both `n` and `k` to grow. There is no rate.
The new hypothesis is `hE`: the ground energy is differentiable in $`λ`. A unique ground state
would imply it; that is not proved.

## The Theorems for This Potential

The hypotheses on `V` are facts about the chapter's potential that can be proved, through the
`rfl` lemmas `V_real` and `dV_real`. Smoothness, by `fun_prop`:

```lean
theorem V_contDiff : ContDiff ℝ 2 ↿(V (R := ℝ)) := by
  have hV : ↿(V (R := ℝ)) = fun p : ℝ × ℝ =>
      p.1 * Real.cos (2 * Real.pi * p.2) :=
    rfl
  rw [hV]
  fun_prop
```

Periodicity, and the derivative in the parameter:

```lean
theorem V_periodic (lam : ℝ) :
    Function.Periodic (V lam) 1 := by
  intro x
  simp only [V_real, mul_add, mul_one, Real.cos_add_two_pi]

theorem V_hasDerivAt (lam x : ℝ) :
    HasDerivAt (fun lam => V lam x) (dV lam x) lam := by
  simp only [V_real, dV_real]
  simpa using (hasDerivAt_id lam).mul_const
    (Real.cos (2 * Real.pi * x))
```

With the sequence of runs $`n_j = k_j = j`, the two theorems become statements about exactly the
program run above, at ℝ. What is left as a hypothesis is what is not proved:

```lean
theorem energy_isBigO (lam : ℝ)
    (hgs : ∃ ψ, IsGroundState (V lam) 1 ψ) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1,
      (fun n : ℕ =>
          (groundState (V lam) 1 n n).energy
            - groundEnergy (V lam) 1)
        =O[atTop] fun n => (1 / n : ℝ) ^ 2 + q ^ n :=
  groundState_energy_isBigO V 1 lam id id V_contDiff
    one_pos V_periodic hgs tendsto_id

theorem expect_tendsto (lam : ℝ)
    (hgs : ∃ ψ, IsGroundState (V lam) 1 ψ)
    (hE : DifferentiableAt ℝ
      (fun lam => groundEnergy (V lam) 1) lam) :
    let E₀ := fun lam => groundEnergy (V lam) 1
    Tendsto
      (fun n : ℕ =>
        (groundState (V lam) 1 n n).expect (dV lam) 1)
      atTop (nhds (deriv E₀ lam)) :=
  groundState_expect_tendsto V dV 1 lam id id V_contDiff
    one_pos V_periodic V_hasDerivAt hgs hE tendsto_id
    tendsto_id
```

# Proved, Assumed and Trusted
%%%
tag := "ground-state-trust"
%%%

The theorems are proved, with Lean's three standard axioms and nothing else:

```lean (name := axiomsCheck)
#print axioms expect_tendsto
```
```leanOutput axiomsCheck
'GroundStateChapter.expect_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
```

That covers the discretization, the inverse iteration, the passage from complex to real positive
states, the Euler–Lagrange equation of the minimizer and the Hellmann–Feynman argument, all at ℝ.

Two facts are hypotheses. The existence of a ground state, `hgs`, is a standard result of the
calculus of variations that Mathlib cannot yet prove with reasonable effort. Differentiability of
the ground energy, `hE`, is needed only for the derivative. A user who applies the theorems takes
both on trust, as the corollaries above make explicit.

Three things are outside the theorems:

* *The floats.* The theorems are about the program at ℝ. The `Float64` run is the same function,
  not a separate model, but no theorem bounds its rounding. The checks of
  {ref "ground-state-run"}[the run] are the evidence for it: the residual below one rounding unit and
  the agreement with the dense eigenvalue solve. {ref "conventions-specs-float"}[What does not
  carry over to Float] states this for all of SciLean.
* *Compiled kernels.* The `Float64` run uses NumLean's compiled kernel maps and reductions. That
  they compute their reference semantics is NumLean's trusted code, listed in its `TRUSTED.md`
  ({ref "reasoning-real-float"}[What the theorem says about Float64]). The theorems at ℝ involve no
  compiled code.
* *The reference value.* The Mathieu series used for the check is taken from the literature, not
  proved in Lean.

```lean -show
end GroundStateChapter
```
