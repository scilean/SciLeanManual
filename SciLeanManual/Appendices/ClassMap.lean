import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Class Map" =>
%%%
tag := "class-map"
%%%

This appendix lists the type classes that a user of NumLean, NumLeanAD and SciLean writes in
binders or meets in error messages. For each class it gives what the class provides, its main
instances, what it extends, and the chapter that explains it. The parent lists below are printed by
Lean from NumLean's declarations.

The classes come in three families. `…Ops` classes carry the operations a program calls and no
arithmetic laws, so the floats have instances. {name}`ToReal` is the map to `ℝ` that statements
read values through. `Lawful…` classes are propositions: the exact laws hold at `ℝ` and `ℂ`, the
`LawfulRounding…` laws at the floats and at `ℝ`.

```lean -show
namespace ClassMapChapter

open Lean in
/-- The direct parents of a structure or class. -/
def parentsOf (n : Name) : MetaM (List Name) := do
  return (getStructureParentInfo (← getEnv) n).toList.map (·.structName)
```

# Which Binders to Write
%%%
tag := "class-map-binders"
%%%

:::table +header
*
  * Situation
  * Binders
  * Explained in
*
  * generic numeric code
  * `{R Rs : Type} [RealModelOps R Rs]`
  * {ref "generic-code-binder"}[The scalar binder]
*
  * generic code that maps kernels
  * nothing in addition: the model contains the backend, `KernelOps R`
  * {ref "generic-code-kernels"}[Kernels in generic code]
*
  * generic complex code
  * in addition `{K Ks : Type} [ComplexModelOps R K Ks]`
  * {ref "scalars-models"}[Model bundles]
*
  * a theorem about a program at an exact model
  * in addition `[ToReal R] [LawfulRealModelOps R]`
  * {ref "reasoning-real-lawful"}[Exact models]
*
  * a rounding bound that holds at the floats
  * `[ToReal R] [LawfulRoundingROps R]` instead of the exact laws
  * {ref "finite-precision-standard-model"}[The standard model]
*
  * a solver over a general state `X`
  * `{X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]`, and `[Inner R X]`, `[RNorm X R]`, `[CopyInto X]` as used
  * {ref "conventions-states"}[States]
:::

Code on single scalars, without tensors, takes the smaller classes `[FieldOps K]`, `[RCOps R K]` or
`[ROps R]` ({ref "scalars-classes"}[The operation classes]).

*(a) Generic code.* Additions, scalings, sums, dot products, norms and matrix products need only the
model:

```lean
def misfit {R Rs : Type} [RealModelOps R Rs] {n m : Nat}
    (A : R^[n, m]) (b : R^[n]) (x : R^[m]) : R :=
  ‖A *ᵥ x - b‖₂
```

*(b) Code that maps kernels.* `map`, `zipWith`, `mapSum`, `maxEntry`, `softmax` and `logSumExp`
come with the model too:

```lean
def sumSquares {R Rs : Type} [RealModelOps R Rs]
    {n : Nat} (x : R^[n]) : R :=
  x.mapSum fun v => v * v
```

*(c) Theorems at a lawful `R`.* The theorem adds `ToReal` and the lawful bundle, and reads the
program through `toReal` and `toRn`:

```lean
theorem misfit_eq {R Rs : Type} [RealModelOps R Rs]
    [ToReal R] [LawfulRealModelOps R] {n m : Nat}
    (A : R^[n, m]) (b : R^[n]) (x : R^[m]) :
    toReal (misfit A b x) = ‖(A *ᵥ x - b).toRn‖ := by
  rw [Tensor.Lemmas.norm_toRn]
  rfl
```

A theorem about `sumSquares` takes the same binders. Kernels have no law class.

*(d) SciLean solver states.* A state is any type with the operation classes the solver uses. The
scalar is named at the call, because a state can have several:

```lean
def relax {R X : Type} [AddGroupOps X] [Axpy R X]
    (ω : R) (x y : X) : X :=
  Axpy.axpy ω (y - x) x
```
```lean (name := relaxEval)
#eval relax (R := Float64) 0.5
  ((⊞[0.0, 0] : Float64^[2]), (⊞[1.0] : Float64^[1]))
  (⊞[2.0, 4], ⊞[3.0])
```
```leanOutput relaxEval
([1.000000,2.000000], [2.000000])
```

# Scalar Operation Classes
%%%
tag := "class-map-scalars"
%%%

:::table +header
*
  * Class
  * Provides
  * Extends
  * Instances
*
  * {name}`FieldOps` `K`
  * `+ - * / ⁻¹`, `0`, `1`, numerals, decimal literals, casts from `ℕ`, `ℤ`, `ℚ`
  * `RingOps K`, `GroupOps K`, the casts and `OfScientific`
  * `Float64`, `Float32`, `Complex64`, `Complex32`, every Mathlib field (`ℝ`, `ℂ`)
*
  * {name}`RCOps` `R K`
  * `‖z‖₂ : R` and `‖z‖₂² : R` (`RNorm K R`), `•` by `R`, `star`, `==`, `make`, `re`, `im`, `I`, `cexp` … `ctanh`, `cabs`, `carg`
  * `FieldOps K`, `RNorm K R`, `AlgebraOps R K`, `Star K`, `BEq K`
  * `Float64 Complex64`, `Float32 Complex32`, `ℝ ℂ`, and `R R` for every real `R`
*
  * {name}`ROps` `R`
  * `≤`, `<`, `exp`, `log`, `sqrt`, `pow`, `fma`, the trigonometric and hyperbolic functions, `abs`, `max`, `floor`, `isFinite`, `pi`, `machinePrec`, …
  * `FieldOps R`, `RCOps R R`
  * `Float64`, `Float32`, `ℝ`
:::

`R` is an `outParam` of {name}`RCOps`: a call site that knows `K` finds it. A real scalar is its own
complex scalar, so `[ROps R]` gives `RCOps R R`. Through `RingOps`, every scalar is an
{name}`AddGroupOps` state. Explained in {ref "scalars-classes"}[The operation classes].

```lean (name := parentsROps)
#eval parentsOf ``ROps
```
```leanOutput parentsROps
[`NumLean.FieldOps, `NumLean.RCOps]
```

```lean (name := parentsRCOps)
#eval parentsOf ``RCOps
```
```leanOutput parentsRCOps
[`NumLean.FieldOps, `NumLean.RNorm, `NumLean.AlgebraOps, `Star, `BEq]
```

```lean (name := parentsFieldOps)
#eval parentsOf ``FieldOps
```
```leanOutput parentsFieldOps
[`NumLean.RingOps, `NumLean.GroupOps, `NNRatCast, `RatCast, `OfScientific]
```

# Model Bundles
%%%
tag := "class-map-models"
%%%

:::table +header
*
  * Class
  * Provides
  * Instances
*
  * {name}`RealModelOps` `R Rs`
  * a real scalar with its storage `Rs`: `HasPlatform R`, `ROps R`, `ArrayType Rs R`, the tensor ring operations `TensorRingOps Rs R` (`+`, `•`, `sum`, `dot`, `*ᵥ`, …), `Axpy R R`, and two fields: the small tensors `toSmallTensorOps` and the backend `toKernelOps`, which launches kernels
  * `Float64` with `Buffer Float64`, `Float32` with `Buffer Float32`, `ℝ` with `Array ℝ`
*
  * {name}`ComplexModelOps` `R K Ks`
  * a complex scalar over a real model: `RCOps R K`, the storage `Ks`, `TensorRingOps Ks K`, `Axpy K K`
  * `Complex64` with `Buffer Complex64`, `Complex32` with `Buffer Complex32`, `ℂ` with `Array ℂ`
:::

`Rs` is an `outParam`, found from `R`; in {name}`ComplexModelOps`, `R` and `Ks` are found from `K`.
`RealModelOps R Rs` is an instance argument of {name}`ComplexModelOps`, not a parent, so `R`'s
arithmetic has one path. There is no instance `ComplexModelOps R R Rs`: code generic in a complex
`K` does not run at a real scalar. The real bundle contains the backend and the platform of the
scalar (`HasPlatform`, CPU or GPU). Complex kernels are launched by the backend of the real scalar
({ref "class-map-kernels"}[Kernel classes]). Explained in
{ref "scalars-models"}[Model bundles] and {ref "generic-code-binder"}[The scalar binder].

```lean (name := parentsReal)
#eval parentsOf ``RealModelOps
```
```leanOutput parentsReal
[`NumLean.HasPlatform, `NumLean.ROps, `NumLean.ArrayType, `NumLean.HasDefaultFlatRepr, `NumLean.HasHostScalar,
  `NumLean.TensorType, `NumLean.TensorRingOps, `NumLean.Axpy]
```

```lean (name := parentsComplex)
#eval parentsOf ``ComplexModelOps
```
```leanOutput parentsComplex
[`NumLean.RCOps, `NumLean.ArrayType, `NumLean.HasDefaultFlatRepr, `NumLean.TensorType, `NumLean.TensorRingOps,
  `NumLean.Axpy]
```

# Kernel Classes
%%%
tag := "class-map-kernels"
%%%

:::table +header
*
  * Class
  * Provides
  * Instances
*
  * {name}`KernelLang.KernelOps` `R`
  * the backend: it launches the kernels of `map`, `zipWith`, `mapSum`, `mapMax` (and through them `maxEntry`, `minEntry`, `logSumExp`, `softmax`), of `Tensor.ofFnK` and of `ElemKernel.run`
  * the CPU at `Float64`, `Float32` and `ℝ`; a device backend at its scalars
*
  * {name}`HasHostScalar` `R Rs`
  * what the CPU backend needs to run compiled code at `R`
  * `Float64`, `Float32`; `ℝ`, where it says that no C computes with the scalar
*
  * {name}`KernelLang.PairStorage` `R K Rs Ks`
  * complex tensors stored as the pairs of their parts
  * `Complex64`, `Complex32`, `ℂ`
*
  * {name}`ComplexPairMapArith` `R K`
  * the arithmetic of `K` is that of the pairs (a proposition)
  * `Complex64`, `Complex32`, `ℂ`
:::

{name}`RealModelOps` has the backend as its field `toKernelOps`, so code generic in a real scalar that
maps kernels takes no binder of its own. Where a generic map is compiled is in
{ref "generic-code-why"}[Where the kernel is compiled].

```lean (name := synthKernelOps)
#synth KernelLang.KernelOps Float64
```
```leanOutput synthKernelOps
RealModelOps.toKernelOps
```

Code generic in the complex scalar `K` takes the two pair classes to map kernels:

```lean
def rotate {R Rs : Type} [RealModelOps R Rs] {K Ks : Type}
    [ComplexModelOps R K Ks]
    [KernelLang.PairStorage R K Rs Ks]
    [ComplexPairMapArith R K]
    {n : Nat} (c : K) (z : K^[n]) : K^[n] :=
  z.map fun v => c * v
```
```lean (name := rotateEval)
#eval rotate (⟨0.0, 1.0⟩ : Complex64)
  ⊞[⟨1.0, 0.0⟩, ⟨0.0, 1.0⟩]
```
```leanOutput rotateEval
[(0.000000, 1.000000),(-1.000000, 0.000000)]
```

At `Complex64` and `Complex32` a map needs neither.

# Real Values and Laws
%%%
tag := "class-map-laws"
%%%

:::table +header
*
  * Class
  * Says
  * Extends
  * Instances
*
  * {name}`ToReal` `R`
  * the noncomputable map `toReal : R → ℝ` and its inverse `ToReal.ofReal`
  * —
  * `ℝ` (the identity), `Float64`, `Float32`
*
  * {name}`LawfulRCOps` `K`
  * through `toReal`, `K` is a complete normed field, with `re`, `im` and `star` as in `ℂ`
  * the normed-field laws `LawfulNormedFieldOps K`
  * `ℝ`, `ℂ`
*
  * {name}`LawfulROps` `R`
  * `toReal` is a bijective field and order homomorphism, and every `ROps` function is the real function
  * `LawfulRCOps R`
  * `ℝ`
*
  * {name}`LawfulTensorRingOps` `Ks K`
  * every tensor ring operation computes its `Vector` specification, in the order of the specification
  * —
  * `Array` storage (`ℝ`, `ℂ`), not the float buffers
*
  * {name}`LawfulRealModelOps` `R`
  * `R` is an exact model of `ℝ`
  * `LawfulROps R`, `LawfulTensorRingOps Rs R`
  * `ℝ`
*
  * {name}`LawfulComplexModelOps` `K`
  * `K` is an exact model of `ℂ`
  * `LawfulRCOps K`, `LawfulTensorRingOps Ks K`
  * `ℂ`
*
  * {name}`LawfulRoundingROps` `R`
  * the standard model of floating-point arithmetic: error bounds against `toReal`, with unit roundoff `u` and underflow bound `η`
  * —
  * `Float64`, `Float32`, and every `LawfulROps` model, with `u = η = 0`
*
  * {name}`LawfulRoundingRCOps` `K`
  * componentwise bounds of complex multiplication; exact `re` and `im` of `+` and `star`
  * —
  * `Complex64`, `Complex32`, `ℂ`
:::

Every law class takes `[ToReal R]` as a parameter, never as a parent, so the exact laws and the
rounding laws read values through one map. The exact classes are explained in
{ref "reasoning-real-lawful"}[Exact models], {name}`ToReal` in {ref "reasoning-real-toreal"}[The real
value of a scalar], and the rounding classes in {ref "finite-precision-standard-model"}[The standard
model]. The kernels of `map` and the other launches have no law class: what a launch computes is a field
of {name}`KernelLang.KernelOps`, at every scalar ({ref "finite-precision-allowed"}[Which facts are stated]).

```lean (name := parentsLawfulModel)
#eval parentsOf ``LawfulRealModelOps
```
```leanOutput parentsLawfulModel
[`NumLean.LawfulROps, `NumLean.LawfulTensorRingOps]
```

```lean (name := parentsLawfulROps)
#eval parentsOf ``LawfulROps
```
```leanOutput parentsLawfulROps
[`NumLean.LawfulRCOps]
```

{name}`LawfulRoundingROps` has no parents. Every exact model is a rounding model, through an
instance:

```lean (name := synthRoundingReal)
#synth LawfulRoundingROps ℝ
```
```leanOutput synthRoundingReal
LawfulROps.toLawfulRoundingROps
```

At `Float64` the tensor ring law does not hold:

```lean +error (name := noRingLaw)
#synth LawfulTensorRingOps (Buffer Float64) Float64
```
```leanOutput noRingLaw
failed to synthesize
  LawfulTensorRingOps (Buffer Float64) Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

## Component Classes in Rule Lemmas

NumLeanAD's derivative rules, and the theorems that `@[autodiff]` generates, take the components of
{name}`LawfulRealModelOps` rather than the bundle: `[ToReal R] [LawfulROps R]
[LawfulTensorRingOps Rs R]`, or only `[ToReal R] [LawfulROps R]` for scalar rules
({ref "own-functions-generated"}[What is generated]). A context with the bundle supplies them
through its parent projections, so the user writes the bundle:

```lean
example {R Rs : Type} [RealModelOps R Rs] [ToReal R]
    [LawfulRealModelOps R] : LawfulTensorRingOps Rs R :=
  inferInstance
```

When a side condition of a rule names one of these classes, the class is missing from the context.

# State Classes
%%%
tag := "class-map-states"
%%%

:::table +header
*
  * Class
  * Provides
  * Laws in statements at `ℝ`
  * Instances
*
  * {name}`AddGroupOps` `X`
  * `0`, `+`, `-`, unary `-`, multiples by `ℤ`
  * Mathlib's `AddCommGroup X`
  * scalars, tensors, products
*
  * `SMul R X`
  * `c • x`
  * Mathlib's `Module ℝ X`
  * scalars, tensors over `R`, products
*
  * {name}`Axpy` `R X`
  * `Axpy.axpy a x y = a • x + y`, fused
  * {name}`LawfulAxpy`
  * scalars, tensors, products; `Complex64^[I]` over `Float64` and over `Complex64`
*
  * `Inner R X` (Mathlib)
  * `inner R x y`
  * `AdjointSpace R X`, for Krylov methods
  * tensors, products; `Complex64^[I]` over `Float64` and over `Complex64`; not bare scalars
*
  * {name}`RNorm` `X R`
  * `‖x‖₂` and its square `‖x‖₂²`, the Euclidean norm, with values in `R`
  * {name}`LawfulRNorm`, {name}`LawfulRNormInner`
  * scalars, tensors, products (the Euclidean combination of the components)
*
  * {name}`CopyInto` `X`
  * `CopyInto.copyInto x dst`, the value `x` written into the buffer of `dst`
  * the field `copyInto_eq`, at every instance
  * scalars, tensors, products
:::

None of them extends another, and a signature lists the ones it uses. `R` is an `outParam` of
{name}`RNorm` but not of {name}`Axpy` or `Inner`, since a complex tensor is a vector space over two
scalars. The law classes hold at `ℝ^[I]`, nested real tensors and products, and never at the floats.
Explained in {ref "generic-code-states"}[Operation classes on states],
{ref "generic-code-products"}[Product states], {ref "conventions-states"}[States],
{ref "conventions-rnorm"}[‖·‖₂, not the Mathlib norm] and {ref "views-copy-into"}[CopyInto].

```lean (name := parentsAddGroupOps)
#eval parentsOf ``AddGroupOps
```
```leanOutput parentsAddGroupOps
[`NumLean.AddMonoidOps, `Sub, `Neg]
```

```lean (name := synthAxpyComplex)
#synth Axpy Float64 (Complex64^[3])
```
```leanOutput synthAxpyComplex
Tensor.instAxpyRealComplex64
```

`Inner` at a bare scalar is the one gap. The workaround is a vector of one entry:

```lean +error (name := noScalarInner)
#synth Inner Float64 Float64
```
```leanOutput noScalarInner
failed to synthesize
  Inner Float64 Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

# Index Classes
%%%
tag := "class-map-index"
%%%

:::table +header
*
  * Class
  * Provides
  * Instances
*
  * {name}`IndexType` `I n`
  * a bijection `toFin : I → Fin n` with inverse `fromFin`: the storage position of each index
  * `Fin n`, `Unit`, `Bool`, `Empty`, products `I × J` (row-major), sums `I ⊕ J`, `Idx lo hi`, triangular indices
*
  * {name}`TensorIndexType` `I n rank shape`
  * a rectangular shape: `rank` and `shape` are `outParam`s, with `I ≃ FinHTuple shape`
  * `Fin n`, `Unit` and their products; not triangles or sums
:::

`n` is an `outParam` of both, so the type determines the size. {name}`TensorIndexType` takes
`[IndexType I n]` as an argument and extends `TensorIndexTypeOfRank`, the variant whose rank is an
input. Printing a tensor needs it. Explained in {ref "index-types-class"}[The class IndexType],
{ref "index-types-triangular"}[Triangular index types] and
{ref "index-types-dimensions"}[Dimensions].

```lean (name := checkTIT)
#check @TensorIndexType
```
```leanOutput checkTIT
TensorIndexType : (I : Type u_1) →
  (n : outParam ℕ) → (rank : outParam Tensor.Rank) → outParam (HTuple ℕ rank) → [IndexType I n] → Type u_1
```

```lean (name := synthTIT)
#synth TensorIndexType (Fin 2 × Fin 3) _ _ _
```
```leanOutput synthTIT
TensorIndexType.instProdHMulNatProdProd
```

```lean -show
end ClassMapChapter
```
