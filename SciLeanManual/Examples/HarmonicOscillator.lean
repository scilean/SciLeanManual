import VersoManual
import NumLean
import NumLeanAD
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Harmonic Oscillator" =>
%%%
tag := "harmonic-oscillator"
%%%

A mechanical system is given by its Hamiltonian $`H(q, p)`. Its motion solves Hamilton's
equations, a system of ODEs whose right-hand side is the gradient of $`H` with the halves swapped.
This chapter takes the gradient from NumLeanAD ({ref "computing-derivatives"}[Computing
derivatives]), proves at ℝ that the program is the textbook right-hand side, and passes it to
SciLean's solvers ({ref "ode"}[ODEs]). The exact flow conserves $`H`. A numerical method does not,
and how it fails differs by method. The chapter measures the energy drift of each method over a
thousand time units, first on the harmonic oscillator, whose exact solution is known, then on a
pendulum.

SciLean has no symplectic method. The chapter writes two as user code and proves at ℝ the
quantity that each of them conserves exactly.

```lean -show
namespace HarmonicOscillatorChapter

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

Small numbers are printed by a hidden helper `sci`, in scientific notation with two significant
digits, as in {ref "ode"}[ODEs].

# Hamilton's Equations from the Gradient
%%%
tag := "harmonic-oscillator-equations"
%%%

A mass $`m` on a spring of stiffness $`k` has the Hamiltonian and Hamilton's equations

$$`H(q, p) = \frac{p^2}{2m} + \frac{k q^2}{2}, \qquad
  q' = \frac{∂H}{∂p} = \frac{p}{m}, \qquad p' = -\frac{∂H}{∂q} = -k q.`

With $`ω = \sqrt{k/m}`, the solution from $`(q_0, p_0)` is
$`q(t) = q_0 \cos ωt + \frac{p_0}{mω} \sin ωt`, $`p(t) = p_0 \cos ωt - m ω q_0 \sin ωt`.

The state is the pair `(q, p)`, of type `R × R`. The Hamiltonian is generic in the scalar and
marked `@[ad_inline]`, so that the engine unfolds it ({ref "own-functions-ad-inline"}[Unfolding
instead]). One `∇!` gives both partial derivatives, as the pair `(∂H/∂q, ∂H/∂p)`:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[ad_inline]
def energy (m k : R) (z : R × R) : R :=
  z.2 * z.2 / (2 * m) + k * z.1 * z.1 / 2

def gradEnergy (m k : R) (z : R × R) : R × R :=
  ∇! (z' := z), energy m k z'
```
```lean (name := printGradEnergy)
#print gradEnergy
```
```leanOutput printGradEnergy
def HarmonicOscillatorChapter.gradEnergy : {R Rs : Type} → [RealModelOps R Rs] → R → R → R × R → R × R :=
fun {R Rs} [RealModelOps R Rs] m k z =>
  have y₁ := z.2;
  have y₁_1 := z.1;
  have y₁_2 := k * y₁_1;
  have dy := 1 / (2 * m);
  have dy₁ := y₁ * dy;
  have dy₂ := y₁ * dy;
  have dx₂ := dy₁ + dy₂;
  have dy := 1 / 2;
  have dy₁ := y₁_2 * dy;
  have dy₂ := y₁_1 * dy;
  have dy₁_1 := k * dy₂;
  have dx₁ := dy₁ + dy₁_1;
  (dx₁, dx₂)
```

The cotangent of `p * p / (2 m)` is `p/(2m) + p/(2m)`, one term per factor, and that of
`k q q / 2` is `k q/2 + k q/2`. The engine does not collect them; at ℝ, `ring` does.

The program is the gradient under the lawful classes
({ref "computing-derivatives-theorem"}[A program and its theorem]):

```lean
theorem gradEnergy_spec [ToReal R] [LawfulRealModelOps R]
    (m k : R) (z : R × R) :
    gradEnergy m k z = ∇ (z' := z), energy m k z' :=
  letI := rclikeOfOps R
  by unfold gradEnergy; conv => rhs; autodiff

end Generic
```

Hamilton's equations turn a gradient `(∂H/∂q, ∂H/∂p)` into the right-hand side
`(∂H/∂p, -∂H/∂q)`. This is generic in the gradient, the time type and the type `X` of `q` and `p`:

```lean
def hamiltonField {R X : Type} [Neg X]
    (grad : X × X → X × X) (_ : R) (z : X × X) : X × X :=
  let g := grad z
  (g.2, -g.1)
```

At ℝ, the field built from the AD program is the textbook right-hand side:

```lean
theorem hamiltonField_energy (m k t q p : ℝ) :
    hamiltonField (gradEnergy m k) t (q, p) =
      (p / m, -(k * q)) := by
  simp [hamiltonField, gradEnergy]
  constructor <;> ring
```

The two theorems are the bridge from the model to the program: `gradEnergy` is `∇ H`, and the
field made from it is Hamilton's equations.

# Solving with SciLean
%%%
tag := "harmonic-oscillator-solve"
%%%

From here on $`m = k = 1`, so $`ω = 1`, and the start is $`(q_0, p_0) = (1, 0)`. The exact state
is $`(\cos t, -\sin t)`, and the energy is $`1/2` at all times:

```lean
def osc : Float64 → Float64 × Float64 → Float64 × Float64 :=
  hamiltonField (gradEnergy 1 1)

def z₀ : Float64 × Float64 := (1, 0)

def oscEnergy (z : Float64 × Float64) : Float64 :=
  energy 1 1 z

/-- The distance of `z` from the exact state at `t`. -/
def oscErr (t : Float64) (z : Float64 × Float64) :
    Float64 :=
  RNorm.rnorm (z - (ROps.cos t, -ROps.sin t))
```

The type of `osc` is spelled out: from `gradEnergy 1 1` alone, Lean picks the scalar `ℤ`. A pair
of scalars is a solver state with the default error norm ({ref "generic-code-products"}[Product
states]). {name}`ODE.solve` with its defaults, to `t = 10`:

```lean (name := solveTen)
#eval
  let r := ODE.solve osc 0 10 z₀
  (r.status, r.steps, r.evals, r.x, sci (oscErr 10 r.x))
```
```leanOutput solveTen
(SciLean.ODE.Status.success, 14, 86, (-0.837545, 0.546146), "2.6e-3")
```

The steps and the error are those of the oscillator on `Float64^[2]` in
{ref "ode-solve"}[Adaptive steps]: the same equations, now derived from $`H`.

# Energy Drift by Method
%%%
tag := "harmonic-oscillator-drift"
%%%

The measure is the largest relative energy error $`|H(z_i) - H(z_0)| / |H(z_0)|` over the stored
states up to a time `T`:

```lean
def drift (H : Float64 × Float64 → Float64)
    (ts : Array Float64) (zs : Array (Float64 × Float64))
    (T : Float64) : Float64 := Id.run do
  let H₀ := H zs[0]!
  let mut d := 0
  for i in [0:zs.size] do
    if ts[i]! ≤ T then
      d := max d (Float.abs (H zs[i]! - H₀) / Float.abs H₀)
  return d
```

The library's methods give four runs to `t = 1000`, about 160 periods: explicit Euler and RK4 with
the step `h = 0.1` ({name}`ODE.solveFixed`), and Dormand–Prince 5(4) with the default tolerances
and with `rtol = 1e-8` ({name}`ODE.solve`). Every {name}`ODE.Result` stores its times and states,
so each run becomes a row of the same shape, a name, the number of calls, the times and the states:

```lean
def libraryRuns
    (f : Float64 → Float64 × Float64 → Float64 × Float64)
    (z : Float64 × Float64) :
    List (String × Nat × Array Float64 ×
      Array (Float64 × Float64)) :=
  let row (name : String)
      (r : ODE.Result Float64 (Float64 × Float64)) :=
    (name, r.evals, r.ts, r.xs)
  [row "euler" (ODE.solveFixed f 0 1000 z 10000 .euler),
   row "rk4" (ODE.solveFixed f 0 1000 z 10000),
   row "dopri5" (ODE.solve f 0 1000 z),
   row "dopri5 1e-8"
     (ODE.solve f 0 1000 z .dopri5
       { rtol := 1e-8, atol := 1e-10 })]
```

## Symplectic Methods as User Code
%%%
tag := "harmonic-oscillator-symplectic"
%%%

{name}`ODE.Method` has only Runge–Kutta methods, each given by a Butcher tableau. Symplectic Euler
and Störmer–Verlet treat `q` and `p` differently: they are partitioned methods, no tableau of
{name}`ODE.Method.custom` expresses them, and {name}`ODE.solveFixed` cannot run them. Written by
hand for a separable $`H(q, p) = T(p) + V(q)`, from the same gradient program:

```lean
section Steps
variable {R Rs X : Type} [RealModelOps R Rs]
  [Add X] [Sub X] [SMul R X]

/-- Symplectic Euler: `p` from the old `q`, then `q`
from the new `p`. -/
def symplecticEuler (grad : X × X → X × X) (h : R)
    (z : X × X) : X × X :=
  let (q, p) := z
  let p' := p - h • (grad (q, p)).1
  let q' := q + h • (grad (q, p')).2
  (q', p')

/-- Störmer–Verlet: a half kick, a drift, a half kick. -/
def verlet (grad : X × X → X × X) (h : R)
    (z : X × X) : X × X :=
  let (q, p) := z
  let pHalf := p - (h / 2) • (grad (q, p)).1
  let q' := q + h • (grad (q, pHalf)).2
  let p' := pHalf - (h / 2) • (grad (q', pHalf)).1
  (q', p')

end Steps
```

Each call of `grad` computes both partial derivatives, and the step uses one of them. So symplectic
Euler costs two gradient calls per step and Verlet three. For a separable `H` the last kick of a
Verlet step and the first kick of the next use the same gradient; a loop that carries it saves one
call.

A loop that keeps every state turns a step into a trajectory, and the two methods into two more
rows:

```lean
def trajectory {X : Type} (step : X → X) (n : Nat)
    (x₀ : X) : Array X := Id.run do
  let mut xs := #[x₀]
  let mut x := x₀
  for _ in [0:n] do
    x := step x
    xs := xs.push x
  return xs

def userRuns
    (grad : Float64 × Float64 → Float64 × Float64)
    (z : Float64 × Float64) :
    List (String × Nat × Array Float64 ×
      Array (Float64 × Float64)) :=
  let h : Float64 := 0.1
  let ts := (Array.range 10001).map fun i => i.toFloat * h
  [("symplecticEuler", 20000, ts,
     trajectory (symplecticEuler grad h) 10000 z),
   ("verlet", 30000, ts,
     trajectory (verlet grad h) 10000 z)]
```

## The Comparison
%%%
tag := "harmonic-oscillator-comparison"
%%%

Each row has the method, the number of gradient calls, the drift up to `t = 10`, `100` and `1000`,
and the distance from the exact state at `t = 1000`:

```lean
def oscRuns :=
  libraryRuns osc z₀ ++ userRuns (gradEnergy 1 1) z₀
```
```lean (name := oscTable)
#eval oscRuns.map fun (name, calls, ts, zs) =>
  (name, calls,
   [10, 100, 1000].map fun T =>
     sci (drift oscEnergy ts zs T),
   sci (oscErr 1000 zs.back!))
```
```leanOutput oscTable
[("euler", 10000, ["1.7e0", "2.1e4", "1.6e43"], "4.0e21"), ("rk4", 40000, ["1.4e-6", "1.4e-5", "1.4e-4"], "8.3e-4"),
  ("dopri5", 6224, ["2.3e-4", "2.1e-3", "2.1e-2"], "3.0e-1"),
  ("dopri5 1e-8", 79832, ["2.4e-8", "2.5e-7", "2.5e-6"], "1.3e-6"),
  ("symplecticEuler", 20000, ["5.3e-2", "5.3e-2", "5.3e-2"], "4.6e-1"),
  ("verlet", 30000, ["2.5e-3", "2.5e-3", "2.5e-3"], "4.1e-1")]
```

The energy at `t = 1000`, relative to the start, shows which methods gain energy and which lose it:

```lean (name := oscSign)
#eval oscRuns.map fun (name, _, _, zs) =>
  (name, sci ((oscEnergy zs.back! - 0.5) / 0.5))
```
```leanOutput oscSign
[("euler", "1.6e43"), ("rk4", "-1.4e-4"), ("dopri5", "-2.1e-2"), ("dopri5 1e-8", "-2.5e-6"),
  ("symplecticEuler", "-1.3e-2"), ("verlet", "-2.4e-3")]
```

Four behaviours show:

- Explicit Euler multiplies the energy by $`1 + h^2` in every step. It grows exponentially, to
  `10^{43}` times its start, and the run still ends with `.success`: the numbers are finite.
- RK4 and Dormand–Prince lose energy at a constant rate, so the drift grows linearly, a factor `10`
  per decade of `T`. RK4 at `h = 0.1` is very accurate here. The adaptive default loses `2%` over
  160 periods; `rtol = 1e-8` brings that to `2.5e-6` at thirteen times the calls.
- The energy error of symplectic Euler and Verlet does not grow. It is reached in the first period
  and stays: `5e-2`, of order `h`, and `2.5e-3`, of order `h²`.
- A bounded energy error is not a small state error. Verlet's state is off by `0.4` at `t = 1000`.
  Its orbit is right and its phase is not: its frequency is $`1 + h^2/24 + O(h^4)`.

## Why the Error Is Bounded
%%%
tag := "harmonic-oscillator-modified-energy"
%%%

On a linear problem each symplectic step conserves exactly a quadratic form close to $`H`. At ℝ,
with the gradient from NumLeanAD and any `m ≠ 0`, `k` and `h`, Verlet conserves

$$`\tilde H(q, p) = \frac{p^2}{2m} + \Bigl(1 - \frac{h^2 k}{4m}\Bigr) \frac{k q^2}{2}:`

```lean
theorem verlet_conserves (m k h : ℝ) (hm : m ≠ 0)
    (z : ℝ × ℝ) :
    let Hmod (z : ℝ × ℝ) : ℝ :=
      z.2 ^ 2 / (2 * m) +
        (1 - h ^ 2 * k / (4 * m)) * k * z.1 ^ 2 / 2
    Hmod (verlet (gradEnergy m k) h z) = Hmod z := by
  simp [verlet, gradEnergy]
  field_simp
  ring
```

Symplectic Euler conserves $`H` minus a cross term of order `h`:

```lean
theorem symplecticEuler_conserves (m k h : ℝ) (hm : m ≠ 0)
    (z : ℝ × ℝ) :
    let Hmod (z : ℝ × ℝ) : ℝ :=
      z.2 ^ 2 / (2 * m) + k * z.1 ^ 2 / 2 -
        h * k * z.1 * z.2 / (2 * m)
    Hmod (symplecticEuler (gradEnergy m k) h z) =
      Hmod z := by
  simp [symplecticEuler, gradEnergy]
  field_simp
  ring
```

For $`m = k = 1` and $`h = 0.1`, $`\tilde H` and $`H` differ by $`h^2 q^2 / 8 ≤ (h^2/4) H` for
Verlet and by $`h |q p| / 2 ≤ (h/2) H` for symplectic Euler: `2.5e-3` and `5e-2` of the energy,
the plateaus of the table. Both theorems are about the steps at ℝ. The `Float64` runs add
rounding, which does not show at these lengths.

# A Pendulum
%%%
tag := "harmonic-oscillator-pendulum"
%%%

The pendulum has a nonlinear Hamiltonian:

$$`H(q, p) = \frac{p^2}{2} + ω^2 (1 - \cos q), \qquad q' = p, \quad p' = -ω^2 \sin q.`

Its solution is not elementary, so the energy is the check. The program and its theorem at ℝ:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[ad_inline]
def pendulumEnergy (ω : R) (z : R × R) : R :=
  z.2 * z.2 / 2 + ω * ω * (1 - ROps.cos z.1)

def gradPendulumEnergy (ω : R) (z : R × R) : R × R :=
  ∇! (z' := z), pendulumEnergy ω z'

end Generic
```
```lean (name := printGradPendulum)
#print gradPendulumEnergy
```
```leanOutput printGradPendulum
def HarmonicOscillatorChapter.gradPendulumEnergy : {R Rs : Type} → [RealModelOps R Rs] → R → R × R → R × R :=
fun {R Rs} [RealModelOps R Rs] ω z =>
  have y₁ := z.2;
  have y₁_1 := ω * ω;
  have y₁_2 := z.1;
  have dy := 1 / 2;
  have dy₁ := y₁ * dy;
  have dy₂ := y₁ * dy;
  have dx₂ := dy₁ + dy₂;
  have dy₁ := y₁_1;
  have dz := -dy₁;
  have dx₁ := dz * -ROps.sin y₁_2;
  (dx₁, dx₂)
```

The derivative of `cos` is `-sin`, and the engine keeps the two signs, `-ω² · -sin q`.
```lean
theorem hamiltonField_pendulum (ω t q p : ℝ) :
    hamiltonField (gradPendulumEnergy ω) t (q, p) =
      (p, -(ω ^ 2 * Real.sin q)) := by
  have hsin : ROps.sin q = Real.sin q := rfl
  simp only [hamiltonField, gradPendulumEnergy, hsin,
    Prod.mk.injEq]
  constructor <;> ring
```

At ℝ, `ROps.sin` is `Real.sin` by definition ({ref "reasoning-real"}[Reasoning at ℝ]). At
$`ω = 1` from $`(q_0, p_0) = (2, 0)`, an amplitude of 115°, the same six runs give the drift up to
`t = 10`, `100` and `1000`, and the signed energy error at `t = 1000`:

```lean
def pendulum :
    Float64 → Float64 × Float64 → Float64 × Float64 :=
  hamiltonField (gradPendulumEnergy 1)

def w₀ : Float64 × Float64 := (2, 0)
```
```lean (name := pendulumTable)
#eval
  let H := pendulumEnergy (1 : Float64)
  (libraryRuns pendulum w₀ ++
      userRuns (gradPendulumEnergy 1) w₀).map
    fun (name, calls, ts, zs) =>
      (name, calls,
       [10, 100, 1000].map fun T => sci (drift H ts zs T),
       sci ((H zs.back! - H w₀) / H w₀))
```
```leanOutput pendulumTable
[("euler", 10000, ["4.2e-1", "3.5e0", "3.4e1"], "3.4e1"), ("rk4", 40000, ["1.1e-6", "7.7e-6", "7.3e-5"], "-7.2e-5"),
  ("dopri5", 8858, ["4.6e-3", "3.7e-2", "5.3e-2"], "-5.1e-2"),
  ("dopri5 1e-8", 67088, ["1.4e-8", "1.5e-7", "1.5e-6"], "-1.5e-6"),
  ("symplecticEuler", 20000, ["4.2e-2", "4.2e-2", "4.2e-2"], "-1.8e-3"),
  ("verlet", 30000, ["1.9e-3", "1.9e-3", "1.9e-3"], "-1.5e-3")]
```

Explicit Euler pumps energy into the pendulum until it swings over the top, once the energy passes
$`2ω^2`, 1.4 times the start. From then on it rotates, and its energy grows about linearly. The
other methods lose energy, as on the oscillator. The drift of the adaptive default no longer grows
linearly. The symplectic methods again keep a
constant error from the first period on. No conserved quadratic form exists here: their bounded
error is a theorem of backward error analysis, which this chapter does not prove.

# What Is Proved
%%%
tag := "harmonic-oscillator-spec"
%%%

`gradEnergy_spec` says that the program is the gradient. `hamiltonField_energy` and
`hamiltonField_pendulum` say that the fields are Hamilton's equations at ℝ. The solver theorems of
{ref "ode-solve-spec"}[ODEs] apply to the runs at ℝ, and `ODE.solveFixed_error_le` bounds the state
error over an interval with a constant that grows exponentially with its length. No theorem of
SciLean is about the energy. The conservation laws of the two symplectic steps are the chapter's
own, at ℝ and for the linear oscillator. None of it covers the `Float64` runs
({ref "ode-float"}[What does not carry over to Float]).

```lean -show
end HarmonicOscillatorChapter
```
