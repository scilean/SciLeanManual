import VersoManual
import NumLean
import SciLean.LinearAlgebra.LeastSquaresSpec

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Reasoning at ℝ" =>
%%%
tag := "reasoning-real"
%%%

A program generic in the scalar `R` runs at `Float64` and means something at `ℝ`. At `ℝ` the
program is a mathematical function, and its theorems are ordinary theorems of real analysis and
linear algebra. This chapter shows how such a theorem is stated and proved: the real value of a
scalar, the classes that make a scalar an exact model of `ℝ`, the maps from tensors to Mathlib's
Euclidean spaces and matrices, and the scoped instances that give a generic `R` Mathlib's algebra.
It ends with a program and its theorem, and with what that theorem says about `Float64`.

The theorems of SciLean's `TopicSpec` files are of this kind. The last section reads two of them.

```lean -show
namespace ReasoningRealChapter
```

# The Real Value of a Scalar
%%%
tag := "reasoning-real-toreal"
%%%

{name}`ToReal` `R` provides the map `toReal : R → ℝ`. It sends a value to the real number it
represents:

```lean (name := toRealCheck)
#check (toReal : Float64 → ℝ)
```
```leanOutput toRealCheck
toReal : Float64 → ℝ
```

At `ℝ` it is the identity:

```lean
example (a : ℝ) : toReal a = a := rfl
```

At `Float64` and `Float32`, `toReal a` is the exact value of the float `a`, a dyadic rational, and
`0` for `NaN` and `±∞`. The map is noncomputable, so it appears only in statements. It is not a
field of {name}`ROps`, and a program never depends on it. The law classes take `[ToReal R]` as a
parameter, so the exact laws below and the rounding laws of {ref "finite-precision"}[Finite
precision] read values through the same map.

# Exact Models
%%%
tag := "reasoning-real-lawful"
%%%

{name}`LawfulROps` `R` says that `toReal` is a bijective field and order homomorphism onto `ℝ`, and
that every function of {name}`ROps` is the real function read through it: `toReal (a * b) =
toReal a * toReal b`, `ROps.exp a = ofReal (Real.exp (toReal a))`, and so on. Every value is
finite. {name}`LawfulRealModelOps` `R` adds {name}`LawfulTensorRingOps`: every tensor operation of
the model computes its specification. Together they say that `R` is `ℝ` under another name.

The only instance is `ℝ`:

```lean (name := lawfulReal)
#synth LawfulRealModelOps ℝ
```
```leanOutput lawfulReal
instLawfulRealModelOpsReal
```

```lean +error (name := lawfulFloat)
#synth LawfulRealModelOps Float64
```
```leanOutput lawfulFloat
failed to synthesize
  LawfulRealModelOps Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

A theorem with these classes in its binder is therefore a theorem about `ℝ`, stated once for every
model. A program and its theorems take the binders

```lean
section
variable {R Rs : Type} [RealModelOps R Rs]
  [TensorKernelOps Rs R]
variable [ToReal R] [LawfulRealModelOps R]
  [LawfulTensorKernelOps Rs R]
end
```

The first `variable` is the program's binder from {ref "generic-code"}[Generic code];
{name}`TensorKernelOps` is needed when the program maps kernels (`map`, `zipWith`, `mapSum`, …).
The second is what a theorem adds. {name}`LawfulTensorKernelOps` fixes the order of the kernel
loops. It has instances at every storage, the float buffers included, because the order of a loop
is not a property of exact arithmetic.

# Tensors as Euclidean Vectors and Matrices
%%%
tag := "reasoning-real-images"
%%%

A tensor over a model is read in Mathlib through three noncomputable maps:
- {name}`Tensor.toRn` `x : EuclideanSpace ℝ (Fin N)`, the flat coordinates of `x` read through
  `toReal`, with `N` the number of scalars in `x`;
- {name}`Tensor.toRealVec` `x : I → ℝ`, the entries of a vector, indexed by its own index type;
- {name}`Tensor.toRealMatrix` `A : Matrix I J ℝ`, the entries of a matrix, on which Mathlib's
  `Matrix.mulVec`, `*` and `Matrix.det` act.

They need only `ToReal`. In the exact model, `toRn` is a linear isometry onto the Euclidean space,
and the lemmas say so one operation at a time:

```lean (name := toRnInner)
#check Tensor.Lemmas.toReal_inner
```
```leanOutput toRnInner
NumLean.Tensor.Lemmas.toReal_inner.{u, v} {X : Type u} {I : Type v} {Ks K : Type} {nX nI : ℕ} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [ROps K] [ToReal K] [LawfulROps K] [HasDefaultFlatRepr K Ks]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] (x y : X^[I]) : toReal (inner K x y) = inner ℝ x.toRn y.toRn
```
```lean (name := toRnNorm)
#check Tensor.Lemmas.norm_toRn
```
```leanOutput toRnNorm
NumLean.Tensor.Lemmas.norm_toRn.{u, v} {X : Type u} {I : Type v} {Ks K : Type} {nX nI : ℕ} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [ROps K] [ToReal K] [LawfulROps K] [HasDefaultFlatRepr K Ks]
  [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] (x : X^[I]) : ‖x.toRn‖ = ‖x‖
```

{name}`Tensor.Lemmas.toRn_add`, {name}`Tensor.Lemmas.toRn_sub` and {name}`Tensor.Lemmas.toRn_smul`
are `simp` lemmas: `(a • x).toRn = toReal a • x.toRn`, and so on. The `‖x‖` in
{name}`Tensor.Lemmas.norm_toRn` is the norm of the tensor itself. Over a lawful scalar the tensors are a Mathlib normed group, with
`‖x‖ = toReal (rnorm x)`; over `Float64` they are not ({ref "arithmetic-norms"}[Norms]).

{name}`Tensor.Lemmas.toRn_injective` says that `toRn` is injective. An equation between two tensors
is therefore proved in `EuclideanSpace`, where Mathlib's inner-product lemmas and the `module`
tactic apply.

`toRealMatrix` and `toRealVec` turn NumLean's matrix–vector product into Mathlib's `Matrix.mulVec`:

```lean
section
variable {R Rs : Type} [RealModelOps R Rs]
  [ToReal R] [LawfulRealModelOps R]
open scoped NumLean.Bridge

theorem toRealVec_matVecMul {n m : Nat}
    (A : R^[n, m]) (x : R^[m]) :
    (A *ᵥ x).toRealVec =
      A.toRealMatrix.mulVec x.toRealVec := by
  funext i
  simp [Tensor.Lemmas.toRealVec_apply,
    Tensor.Lemmas.toRealMatrix_apply, Matrix.mulVec,
    dotProduct]
  rw [← LawfulROps.toRealHom_apply, map_sum]
  simp [LawfulROps.toRealHom_apply, LawfulROps.toReal_mul]
end
```

The proof needs the line `open scoped NumLean.Bridge`, the subject of the next section.

# Mathlib's Algebra on a Generic Scalar
%%%
tag := "reasoning-real-bridge"
%%%

A generic `R` has NumLean's operation classes, not Mathlib's `Field R`. Mathlib's tactics and
lemmas do not see it:

```lean +error (name := ringNoBridge)
example {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] (a b : R) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  ring
```
```leanOutput ringNoBridge
`ring_nf` made no progress on the goal
```

The namespace `NumLean.Bridge` holds scoped instances that build Mathlib's `CommRing`, `Field`,
`NormedField` and `Module` from the operations and their laws. `open scoped NumLean.Bridge` turns
them on for a section or, with `in`, for one declaration:

```lean
open scoped NumLean.Bridge in
example {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] (a b : R) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  ring
```

The bridge instances need the lawful classes, so they never apply to `Float64`:

```lean +error (name := ringFloat)
open scoped NumLean.Bridge in
example (a b : Float64) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  ring
```
```leanOutput ringFloat
`ring_nf` made no progress on the goal
```

They are scoped because, as global instances, they would form cycles with the instances in the
other direction (a Mathlib `Field` gives NumLean's `FieldOps`), and every failing search for a
Mathlib class would then wander through NumLean's hierarchy. Open them in proofs, not in programs.

# A Program and Its Theorem
%%%
tag := "reasoning-real-reflect"
%%%

The reflection of a vector `u` in the hyperplane orthogonal to a unit vector `v` is

$$`H_v u = u - 2 \langle v, u \rangle v.`

It preserves lengths, `‖H_v u‖ = ‖u‖`, and it is an involution, `H_v (H_v u) = u`. The program is
one line, generic in the scalar:

```lean
def reflect {R Rs : Type} [RealModelOps R Rs] {n : Nat}
    (nrm x : R^[n]) : R^[n] :=
  x - (2 * nrm.dot x) • nrm
```

It uses `dot`, `•` and `-`, which belong to the model. It maps no kernel, so it does not need
{name}`TensorKernelOps`. At `Float64`:

```lean
def nrm : Float64^[3] := ⊞[1.0, 2, 2].map (· / 3)
def x : Float64^[3] := ⊞[1.0, 0.1, 0.2]
```
```lean (name := reflectEval)
#eval reflect nrm x
```
```leanOutput reflectEval
[0.644444,-0.611111,-0.511111]
```

The theorems are stated for every exact model. The first is the textbook formula read through
`toRn`, with the two vectors named by `let`:

```lean
section
variable {R Rs : Type} [RealModelOps R Rs]
  [ToReal R] [LawfulRealModelOps R] {n : Nat}
open scoped NumLean.Bridge

theorem toRn_reflect (nrm x : R^[n]) :
    let v := nrm.toRn
    let u := x.toRn
    (reflect nrm x).toRn = u - (2 * inner ℝ v u) • v := by
  intro v u
  have h2 : toReal (2 : R) = 2 :=
    map_ofNat LawfulROps.toRealHom 2
  simp only [reflect, Tensor.Lemmas.toRn_sub,
    Tensor.Lemmas.toRn_smul, LawfulROps.toReal_mul, h2]
  rw [show nrm.dot x = inner R nrm x from rfl,
    Tensor.Lemmas.toReal_inner]
```

The other two follow in `EuclideanSpace`. The hypothesis on the normal is `‖nrm‖ = 1`, the norm of
the tensor, not a sum over its entries:

```lean
theorem norm_reflect (nrm x : R^[n]) (h : ‖nrm‖ = 1) :
    ‖reflect nrm x‖ = ‖x‖ := by
  have hv : ‖nrm.toRn‖ = 1 := by
    rw [Tensor.Lemmas.norm_toRn, h]
  rw [← Tensor.Lemmas.norm_toRn, ← Tensor.Lemmas.norm_toRn,
    toRn_reflect,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_smul, inner_smul_right, hv,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
  ring

theorem reflect_reflect (nrm x : R^[n]) (h : ‖nrm‖ = 1) :
    reflect nrm (reflect nrm x) = x := by
  apply Tensor.Lemmas.toRn_injective
  have hv : ‖nrm.toRn‖ = 1 := by
    rw [Tensor.Lemmas.norm_toRn, h]
  have hvv : inner ℝ nrm.toRn nrm.toRn = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  rw [toRn_reflect, toRn_reflect]
  simp only [inner_sub_right, inner_smul_right, hvv]
  module

end
```

At `ℝ` the theorems apply as they are:

```lean
example {n : Nat} (nrm x : ℝ^[n]) (h : ‖nrm‖ = 1) :
    reflect nrm (reflect nrm x) = x :=
  reflect_reflect nrm x h
```

# What the Theorem Says About Float64
%%%
tag := "reasoning-real-float"
%%%

Nothing directly. `Float64` has no {name}`LawfulRealModelOps` instance, so `reflect_reflect` cannot
be applied there:

```lean +error (name := reflectFloat)
example {n : Nat} (nrm x : Float64^[n]) :=
  reflect_reflect nrm x
```
```leanOutput reflectFloat
failed to synthesize instance of type class
  LawfulRealModelOps Float64

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

And the float program does not have the property. The computed norm of `nrm` is exactly `1`, yet
reflecting twice does not return `x`. The differences, in units of `ROps.machinePrec` (`2⁻⁵²` at
`Float64`), are:

```lean (name := twiceNorm)
#eval (RNorm.rnorm nrm : Float64) == 1
```
```leanOutput twiceNorm
true
```
```lean (name := twiceDiff)
#eval (reflect nrm (reflect nrm x) - x).map
  (· / ROps.machinePrec)
```
```leanOutput twiceDiff
[0.000000,-0.625000,-0.750000]
```

A fact about the float program is a different theorem, stated under the rounding laws
{name}`LawfulRoundingROps`, which `ℝ` satisfies too, with unit roundoff `0`. It has finiteness
hypotheses, written `ROps.IsFinite a` rather than `ROps.isFinite a = true`, and it compares the
computed value, read through `toReal`, with the exact one. NumLean's bound on the computed norm
shows the form: its constants are named by `let`, and the exact norm is `‖toRn x‖`:

```lean (name := rnormBound)
#check Tensor.Lemmas.rnorm_error_le
```
```leanOutput rnormBound
NumLean.Tensor.Lemmas.rnorm_error_le.{u, v} {X : Type u} {I : Type v} {Ks R : Type} {nX nI : ℕ}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [HasFlatRepr X Ks nX] [IndexType I nI] [ROps R]
  [ToReal R] [TensorRingOps Ks R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Ks R] (x : X^[I])
  (hfin : ROps.IsFinite (RNorm.rnorm x)) (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
  have N := nI * nX;
  have u := unitRoundoff R;
  have η := underflowBound R;
  have γ := Rounding.gamma u N;
  have D := 2 * Rounding.loopUnderflow u η N;
  |toReal (RNorm.rnorm x) - ‖x.toRn‖| ≤ ((1 + u) * (1 + 2 * γ) - 1) * ‖x.toRn‖ + (1 + u) * √D + η
```

Such bounds are the subject of {ref "finite-precision"}[Finite precision]. A float fact may say only
what holds for every IEEE evaluation order, with or without `fma`. Some operations are exact on
floats, and then the exact statement survives under a finiteness hypothesis. The absolute value is
one; here it is mapped over a tensor, so the program takes {name}`TensorKernelOps` and the theorem
{name}`LawfulTensorKernelOps`:

```lean
def absEntries {R Rs : Type} [RealModelOps R Rs]
    [TensorKernelOps Rs R] {n : Nat} (x : R^[n]) : R^[n] :=
  x.map ROps.abs

theorem toRealVec_absEntries {R Rs : Type}
    [RealModelOps R Rs] [TensorKernelOps Rs R]
    [LawfulTensorKernelOps Rs R]
    [ToReal R] [LawfulRoundingROps R] {n : Nat} (x : R^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) :
    (absEntries x).toRealVec = |x.toRealVec| := by
  funext i
  simp [absEntries, Tensor.Lemmas.toRealVec_apply,
    LawfulRoundingROps.toReal_abs (hx i)]
```

Its binder has no {name}`LawfulRealModelOps`, and it applies at `Float64`:

```lean
example {n : Nat} (x : Float64^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) :
    (absEntries x).toRealVec = |x.toRealVec| :=
  toRealVec_absEntries x hx
```

A theorem at `ℝ` involves no compiled code, since `ℝ` runs none. A float fact about a compiled
kernel also rests on NumLean's trusted code, chiefly the statement `Host.Compiled.trustedCall` that
a compiled kernel computes its reference semantics. NumLean's `TRUSTED.md` lists what is trusted.

# Reading SciLean's Spec Theorems
%%%
tag := "reasoning-real-scilean"
%%%

SciLean's guarantees are in the `TopicSpec` files: `SciLean/LinearAlgebra/LeastSquaresSpec.lean`,
`SciLean/RootFinding/Spec.lean`, and so on. Their exact statements are written at `R := ℝ`
directly. As `ℝ` is the only exact model, this says the same as a statement under
{name}`LawfulRealModelOps`. The
Householder reflections of the QR factorization preserve the norm, the property `norm_reflect`
proved above:

```lean (name := sciQR)
#check SciLean.LinearAlgebra.QR.applyQT_norm
```
```leanOutput sciQR
SciLean.LinearAlgebra.QR.applyQT_norm {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]
  (A : ℝ^[I, J]) (b : ℝ^[I]) : ‖(SciLean.LinearAlgebra.QR.factor A).applyQT b‖ = ‖b‖
```

A least-squares solution minimizes the norm of the residual. The statement uses `‖·‖` and `*ᵥ` on
tensors, not sums over entries:

```lean (name := sciLstsq)
#check SciLean.LinearAlgebra.lstsq_isMin
```
```leanOutput sciLstsq
SciLean.LinearAlgebra.lstsq_isMin {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]
  (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : SciLean.LinearAlgebra.lstsq A b = some x) (y : ℝ^[J]) :
  ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖
```

Matrices appear as `Tensor.matrixEquiv (K := ℝ) A`, at `ℝ` the same Mathlib matrix as
`A.toRealMatrix`. As with `reflect`, a theorem at `ℝ` is not a theorem about the `Float64` run;
the headers of the linear-algebra and root-finding `Spec` files say so explicitly. Part III reads
these theorems method by method, starting with {ref "conventions"}[Conventions].

```lean -show
end ReasoningRealChapter
```
