import VersoManual
import NumLean
import NumLeanAD
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD

#doc (Manual) "Structures" =>
%%%
tag := "ad-structures"
%%%

NumLeanAD differentiates functions whose variable is a scalar, a tensor, or a product of those.
A structure of the user is none of these. The command `derive_ad_structure` makes it one: it
gives the structure the arithmetic of a vector space, the analysis instances the derivative is
defined with, and the rules of its projections and its constructor. After it, a structure is a
variable and a value of `∇!`, `∂>!` and `<∂!` like a tensor.

This chapter shows what the command generates and requires, a 3-vector and a particle with a
gradient of an energy checked at `Float64`, and the structure as the state of generic code.

```lean -show
namespace StructuresChapter
```

# Deriving the AD Support
%%%
tag := "ad-structures-derive"
%%%

A 3-vector with one field per coordinate:

```lean
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R
deriving Repr

derive_ad_structure Vec3
```

The scalar of the vector space is the parameter `R`. A structure with one parameter needs no
more. The arithmetic is field by field and runs at `Float64`:

```lean (name := vec3Arith)
#eval (⟨1.0, 2, 3⟩ + 2.0 • ⟨1.0, 0, -1⟩ : Vec3 Float64)
```
```leanOutput vec3Arith
{ x := 3.000000, y := 2.000000, z := 1.000000 }
```

The command generates three groups of declarations, all in the namespace `Vec3`:

:::table +header
*
  * Group
  * Declarations
  * Over
*
  * operations
  * `instAdd`, `instSub`, `instNeg`, `instZero`, `instSMul`, `instInhabited`, `add_def`, `zero_def`, `smul_def`, `x_zero`, …
  * `[Add R]`, `[Mul R]`, …: what `Float64` has
*
  * analysis
  * `prodEquiv`, `instNormedAddCommGroup`, `instNormedSpace`, `instInnerProductSpace`
  * `[RCLike R]`
*
  * rules
  * `x.arg_self.HasRevFDeriv_simple_rule`, … per field and relation; `mk.arg_a0a1a2.HasRevFDeriv_comp_rule`, …
  * `[RCLike R]`
:::

The operations need only the operations of the field types:

```lean (name := vec3Smul)
#check @Vec3.instSMul
```
```leanOutput vec3Smul
@Vec3.instSMul : {R : Type} → [Mul R] → SMul R (Vec3 R)
```

The analysis instances come from the equivalence with the product of the fields,
`Vec3 R ≃ R × R × R`:

```lean (name := vec3Equiv)
#check @Vec3.prodEquiv
```
```leanOutput vec3Equiv
@Vec3.prodEquiv : {R : Type} → [inst : RCLike R] → ProdEquiv R (Vec3 R) (R × R × R)
```

The inner product is the sum of the fields' inner products, and the norm is the Euclidean one,
`‖v‖² = |x|² + |y|² + |z|²`. Mathlib's norm on the product `R × R × R` is the maximum norm;
the structure does not inherit it.

```lean
example {K : Type} [RCLike K] (a b : Vec3 K) :
    inner K a b =
      inner K a.x b.x +
        (inner K a.y b.y + inner K a.z b.z) :=
  rfl
```

The addition of the normed group is the generated `Vec3.instAdd`, not a second one. So a
program the engine produces under the analysis instances keeps only the operations, and
`assuming lawful` ({ref "computing-derivatives-assuming"}[What assuming lawful does]) accepts it:

```lean
example {K : Type} [RCLike K] :
    (inferInstance : NormedAddCommGroup (Vec3 K)).toAdd =
      Vec3.instAdd := by
  with_reducible_and_instances rfl
```

The rules state the derivative of a projection. The pullback of `v ↦ v.x` puts the cotangent
into the field `x`:

```lean (name := vec3Rule)
#check @Vec3.x.arg_self.HasRevFDeriv_simple_rule
```
```leanOutput vec3Rule
@Vec3.x.arg_self.HasRevFDeriv_simple_rule : ∀ {R : Type} [inst : RCLike R],
  HasRevFDeriv R (fun v => v.x) fun v => (v.x, fun dr => { x := dr, y := 0, z := 0 })
```

# A Gradient over a Structure
%%%
tag := "ad-structures-vec3"
%%%

The function and its gradient are

$$`f(v) = x y + \tfrac12 z^2, \qquad \nabla f(v) = (y,\ x,\ z).`

The program is generic in the scalar ({ref "generic-code"}[Generic code]), with the variable a
`Vec3 R`:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def gradF (v : Vec3 R) : Vec3 R :=
  ∇! (v' := v), (v'.x * v'.y + v'.z * v'.z / 2)
```
```lean (name := printGradF)
#print gradF
```
```leanOutput printGradF
def StructuresChapter.gradF : {R Rs : Type} → [RealModelOps R Rs] → Vec3 R → Vec3 R :=
fun {R Rs} [RealModelOps R Rs] v =>
  have y₁ := v.x;
  have y₁_1 := v.y;
  have y₁_2 := v.z;
  have dy₁ := y₁;
  have dy₂ := y₁_1;
  have dy := 1 / 2;
  have dy₁_1 := y₁_2 * dy;
  have dy₂_1 := y₁_2 * dy;
  have dx₃ := dy₁_1 + dy₂_1;
  { x := dy₂, y := dy₁, z := dx₃ }
```

Every field read contributes to one field of the cotangent, and the result is built once, as a
structure literal. No zero structure is allocated and updated.

The program is the gradient, under the lawful classes, as in
{ref "computing-derivatives-theorem"}[A program and its theorem]:

```lean
theorem gradF_spec [ToReal R] [LawfulRealModelOps R]
    (v : Vec3 R) :
    gradF v =
      ∇ (v' := v), (v'.x * v'.y + v'.z * v'.z / 2) :=
  letI := rclikeOfOps R
  by unfold gradF; conv => rhs; autodiff

end Generic
```

At ℝ the program is the textbook formula:

```lean
theorem gradF_eq (v : Vec3 ℝ) :
    gradF v = ⟨v.y, v.x, v.z⟩ := by
  simp [gradF]
  ring
```

Central differences need only `+`, `-` and literals of the structure, so they are written once
for all fields:

```lean
def centralDiffVec3 (f : Vec3 Float64 → Float64)
    (v : Vec3 Float64) (h : Float64) : Vec3 Float64 :=
  let d (e : Vec3 Float64) :=
    (f (v + e) - f (v - e)) / (2 * h)
  ⟨d ⟨h, 0, 0⟩, d ⟨0, h, 0⟩, d ⟨0, 0, h⟩⟩
```

At `v = (0.5, -1, 2)` the program, the formula and the central differences agree:

```lean (name := gradFEval)
#eval
  let v : Vec3 Float64 := ⟨0.5, -1, 2⟩
  (gradF v, (⟨v.y, v.x, v.z⟩ : Vec3 Float64),
   centralDiffVec3
     (fun w => w.x * w.y + w.z * w.z / 2) v 1e-6)
```
```leanOutput gradFEval
({ x := -1.000000, y := 0.500000, z := 2.000000 },
 { x := -1.000000, y := 0.500000, z := 2.000000 },
 { x := -1.000000, y := 0.500000, z := 2.000000 })
```

# A Particle
%%%
tag := "ad-structures-particle"
%%%

A particle has a position and a velocity in a vector space `X`, and a mass in the scalar `R`:

```lean
structure Particle (X R : Type) where
  pos : X
  vel : X
  mass : R

derive_ad_structure Particle (scalar := R)
```

With two parameters, the scalar is named. The other parameter `X` gets the classes of a vector
space over `R`: the operations take `[SMul R X]`, the analysis instances `[NormedAddCommGroup X]
[NormedSpace R X] [AdjointSpace R X]`:

```lean (name := particleSmul)
#check @Particle.instSMul
```
```leanOutput particleSmul
@Particle.instSMul : {X R : Type} → [Mul R] → [SMul R X] → SMul R (Particle X R)
```

The particle used below is `Particle (R^[3]) R`. Under gravity `g` along the third axis, its
energy and the gradient of the energy are

$$`E(p) = \tfrac12 m \|v\|^2 + m g\, q_3, \qquad
  \nabla_q E = m g\, e_3, \quad \nabla_v E = m v, \quad \partial_m E = \tfrac12 \|v\|^2 + g\, q_3,`

with `q` the position, `v` the velocity and `m` the mass. The energy is its own function, marked
`@[ad_inline]` so that the engine unfolds it ({ref "own-functions-ad-inline"}[Unfolding
instead]):

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[ad_inline]
def energy (g : R) (p : Particle (R^[3]) R) : R :=
  p.mass * p.vel.dot p.vel / 2 + p.mass * g * p.pos[2]

def gradEnergy (g : R) (p : Particle (R^[3]) R) :
    Particle (R^[3]) R :=
  ∇! (p' := p), energy g p'
```
```lean (name := printGradEnergy)
#print gradEnergy
```
```leanOutput printGradEnergy
def StructuresChapter.gradEnergy : {R Rs : Type} →
  [inst : RealModelOps R Rs] → R → Particle (R^[3]) R → Particle (R^[3]) R :=
fun {R Rs} [RealModelOps R Rs] g p =>
  have y₁ := p.mass;
  have y₁_1 := p.vel;
  have y₁_2 := y₁_1.dot y₁_1;
  have y₁_3 := y₁ * g;
  have y₁_4 := p.pos;
  have x₁ := y₁_4[⟨2, energy._proof_2⟩];
  have dy := 1 / ↑2;
  have dy₁ := y₁ * dy;
  have dy₂ := y₁_2 * dy;
  have dz := dy₁ • y₁_1;
  have dy := dy₁ • y₁_1;
  have dx₂ := dz + dy;
  have dy₁ := y₁_3;
  have dy₂_1 := x₁;
  have dy := Tensor.set 0 ⟨2, energy._proof_2⟩ dy₁;
  have dy₂_2 := g * dy₂_1;
  have dx₃ := dy₂ + dy₂_2;
  { pos := dy, vel := dx₂, mass := dx₃ }
```

The read `p.pos[2]` pulls back to a tensor with one nonzero entry, `Tensor.set 0 2 (m g)`.
The velocity's cotangent is `m/2 • v + m/2 • v`, one term per operand of the dot product, as in
{ref "computing-derivatives-programs"}[A gradient as a program].

The program is the gradient:

```lean
theorem gradEnergy_spec [ToReal R] [LawfulRealModelOps R]
    (g : R) (p : Particle (R^[3]) R) :
    gradEnergy g p = ∇ (p' := p), energy g p' :=
  letI := rclikeOfOps R
  by unfold gradEnergy; conv => rhs; autodiff

end Generic
```

At ℝ the velocity and mass fields are the textbook formulas:

```lean
theorem gradEnergy_vel (g : ℝ) (p : Particle (ℝ^[3]) ℝ) :
    (gradEnergy g p).vel = p.mass • p.vel := by
  simp only [gradEnergy, ← add_smul]
  ring_nf

theorem gradEnergy_mass (g : ℝ) (p : Particle (ℝ^[3]) ℝ) :
    (gradEnergy g p).mass =
      p.vel.dot p.vel / 2 + g * p.pos[2] := by
  simp only [gradEnergy]
  ring_nf
  rfl
```

`Particle` has no `Repr` when its field is a tensor (a tensor has `ToString` only), so `#eval`
prints the fields. The particle at height `1` with velocity `(1, 2, 0)` and mass `2`, under
`g = 9.81`:

```lean
def p₀ : Particle (Float64^[3]) Float64 :=
  ⟨⊞[0.0, 0, 1], ⊞[1.0, 2, 0], 2⟩
```
```lean (name := gradEnergyEval)
#eval
  let dE := gradEnergy 9.81 p₀
  (dE.pos, dE.vel, dE.mass)
```
```leanOutput gradEnergyEval
([0.000000,0.000000,19.620000], ([2.000000,4.000000,0.000000], 12.310000))
```

These are `m g e₃ = (0, 0, 19.62)`, `m v = (2, 4, 0)` and `½ ‖v‖² + g q₃ = 2.5 + 9.81`. Central
differences along the unit directions of the particle give the same numbers:

```lean
def centralDiffParticle
    (f : Particle (Float64^[3]) Float64 → Float64)
    (p : Particle (Float64^[3]) Float64) (h : Float64) :
    Particle (Float64^[3]) Float64 :=
  let d (e : Particle (Float64^[3]) Float64) :=
    (f (p + e) - f (p - e)) / (2 * h)
  let unit (i : Fin 3) : Float64^[3] :=
    ⊞ (j : Fin 3) => if j = i then h else 0
  ⟨⊞ (i : Fin 3) => d ⟨unit i, 0, 0⟩,
   ⊞ (i : Fin 3) => d ⟨0, unit i, 0⟩,
   d ⟨0, 0, h⟩⟩
```
```lean (name := fdEnergyEval)
#eval
  let dE := centralDiffParticle (energy 9.81) p₀ 1e-6
  (dE.pos, dE.vel, dE.mass)
```
```leanOutput fdEnergyEval
([0.000000,0.000000,19.620000], ([2.000000,4.000000,0.000000], 12.310000))
```

## Structures as Values
%%%
tag := "ad-structures-values"
%%%

A structure is also the value of a function. The constructor has its rule, so a literal in the
body is differentiated. Swapping two coordinates is linear, and its pullback swaps them back:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def swapXY (v : Vec3 R) : Vec3 R × (Vec3 R → Vec3 R) :=
  <∂! (v' := v), (⟨v'.y, v'.x, v'.z⟩ : Vec3 R)

end Generic
```
```lean (name := printSwap)
#print swapXY
```
```leanOutput printSwap
def StructuresChapter.swapXY : {R : Type} → Vec3 R → Vec3 R × (Vec3 R → Vec3 R) :=
fun {R} v =>
  have y₁ := v.y;
  have y₁_1 := v.x;
  have y₁_2 := v.z;
  ({ x := y₁, y := y₁_1, z := y₁_2 }, fun dy =>
    have dr := dy.x;
    have dr_1 := dy.y;
    have dr_2 := dy.z;
    { x := dr_1, y := dr, z := dr_2 })
```

The program uses no arithmetic, so it does not even keep the scalar binder.

# A Structure as a State
%%%
tag := "ad-structures-state"
%%%

Code written against `+`, `-` and `•` takes a derived structure directly. A gradient step
`x - η ∇f(x)`, generic in the state:

```lean
def gradStep {R X : Type} [Sub X] [SMul R X]
    (grad : X → X) (η : R) (x : X) : X :=
  x - η • grad x
```
```lean (name := gradStepEval)
#eval gradStep gradF (0.1 : Float64) ⟨0.5, -1, 2⟩
```
```leanOutput gradStepEval
{ x := 0.600000, y := -1.050000, z := 1.800000 }
```

The state classes of {ref "generic-code-states"}[Operation classes on states] are not
generated: no `AddGroupOps`, `Axpy`, `Inner` or `RNorm`. SciLean's solvers take these, so a
derived structure is not yet a solver state:

```lean +error (name := noAddGroupOps)
#synth AddGroupOps (Particle (Float64^[3]) Float64)
```
```leanOutput noAddGroupOps
failed to synthesize
  AddGroupOps (Particle (Float64^[3]) Float64)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

The workaround is to write the instances by hand, field by field, from the generated operations:

```lean
instance {X R : Type} [AddGroupOps X] [AddGroupOps R] :
    AddGroupOps (Particle X R) where
  add a b := a + b
  zero := 0
  sub a b := a - b
  neg a := -a
  nsmul n p := ⟨n • p.pos, n • p.vel, n • p.mass⟩
  zsmul n p := ⟨n • p.pos, n • p.vel, n • p.mass⟩

instance {R Rs : Type} [RealModelOps R Rs]
    {X : Type} [Axpy R X] : Axpy R (Particle X R) where
  axpy a x y :=
    ⟨Axpy.axpy a x.pos y.pos, Axpy.axpy a x.vel y.vel,
     Axpy.axpy a x.mass y.mass⟩

instance {R Rs : Type} [RealModelOps R Rs]
    {X : Type} [RNorm X R] : RNorm (Particle X R) R where
  rnormSq p := ‖p.pos‖₂² + ‖p.vel‖₂² + p.mass * p.mass
  rnorm p :=
    ROps.sqrt (‖p.pos‖₂² + ‖p.vel‖₂² + p.mass * p.mass)
```

`Axpy` is fused in each field, so a tensor field keeps its fused `Axpy`. The `RNorm` is the
Euclidean combination of the fields, as for a product. Its two fields are the squared norm
`‖p‖₂²` and the norm `‖p‖₂`; the class has no default for either.

The motion of the particle is the Hamiltonian flow of its energy,

$$`q' = v, \qquad v' = -\tfrac1m \nabla_q E, \qquad m' = 0.`

The right-hand side calls `gradEnergy` at `Float64`. The solver's default error norm needs a
state with flat storage, which the structure does not have, so the call passes
{name}`SciLean.ODE.ErrorNorm.normwise`, built on the `RNorm` above:

```lean
def fall :
    SciLean.ODE.Result Float64
      (Particle (Float64^[3]) Float64) :=
  SciLean.ODE.solve
    (fun _ p =>
      ⟨p.vel, -(1 / p.mass) • (gradEnergy 9.81 p).pos, 0⟩)
    0 1 p₀ .dopri5 { rtol := 1e-8, atol := 1e-10 }
    SciLean.ODE.ErrorNorm.normwise
```
```lean (name := fallEval)
#eval (fall.succeeded, fall.x.pos, fall.x.vel)
```
```leanOutput fallEval
(true, ([1.000000,2.000000,-3.905000], [1.000000,2.000000,-9.810000]))
```

At `t = 1` the exact state is `q = (1, 2, 1 - g/2)` and `v = (1, 2, -g)`. The energy is
conserved:

```lean (name := energyConserved)
#eval (energy 9.81 p₀, energy 9.81 fall.x)
```
```leanOutput energyConserved
(24.620000, 24.620000)
```

# Requirements and Limits
%%%
tag := "ad-structures-limits"
%%%

The parameters of the structure are types, and every field has the type of a parameter or a
concrete type that is a vector space over the scalar. No field depends on another. A parameter
that is not the scalar gets the vector-space classes when it is a field type.

The scalar may also be a name that is not a parameter. Every generated declaration then takes
`{R : Type}` itself:

```lean
structure Pair (X : Type) where
  a : X
  b : X

derive_ad_structure Pair (scalar := R)
```
```lean (name := pairSmul)
#check @Pair.instSMul
```
```leanOutput pairSmul
@Pair.instSMul : {X R : Type} → [SMul R X] → SMul R (Pair X)
```

A structure needs at least two fields:

```lean +error (name := oneField)
structure Box (R : Type) where
  x : R

derive_ad_structure Box
```
```leanOutput oneField
derive_ad_structure: StructuresChapter.Box needs at least two fields
```

With several parameters the scalar is named:

```lean +error (name := noScalar)
structure Two (R S : Type) where
  x : R
  y : S

derive_ad_structure Two
```
```leanOutput noScalar
derive_ad_structure: name the scalar, `(scalar := R)`
```

A field that is not a vector space, such as a counter `n : Nat`, is not rejected up front. The
command runs and fails on every generated declaration, first on the negation of the field:

```lean +error (name := natField)
structure Counted (R : Type) where
  n : Nat
  val : R

derive_ad_structure Counted
```
```leanOutput natField
failed to synthesize instance of type class
  Neg ℕ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

Keep such data outside the structure: pass it as a separate argument.

A concrete scalar, `(scalar := Float64)` on a structure with `Float64` fields, is not supported.
The command treats the name as a fresh variable, and the errors mention two different
`Float64`:

```lean +error (name := concreteScalar)
structure Vec2F where
  x : Float64
  y : Float64

derive_ad_structure Vec2F (scalar := Float64)
```
```leanOutput concreteScalar
failed to synthesize instance of type class
  HSMul Float64 NumLean.Float64 ?m.7

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The workaround is the generic structure at `Float64`, `Vec3 Float64` above.

The command `autodiff foo in x` ({ref "own-functions"}[Your own functions]) takes only scalar,
tensor and product arguments. A structure argument is rejected:

```lean +error (name := autodiffStruct)
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def kinetic (p : Particle (R^[3]) R) : R :=
  p.mass * p.vel.dot p.vel / 2

autodiff kinetic in p

end Generic
```
```leanOutput autodiffStruct
autodiff: the named argument `p : Particle (R^[3])
  R` is not a module over the scalar `R` (`R`, a tensor over `R`, or a product of those)
```

`@[ad_inline]`, as on `energy` above, is the workaround: the function is unfolded at every use
instead of becoming a primitive with its own program.

```lean -show
end StructuresChapter
```
