import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Generic Code" =>
%%%
tag := "generic-code"
%%%

A numerical function in NumLean is written once, generic in the scalar `R`. It runs at `Float64`
and `Float32`, and its theorems are stated about the same function at `ℝ`. This chapter gives the
binders such code takes: the scalar binder, the extra binder for code that maps kernels, and the
operation classes for states that are not a single `R^[n]`. SciLean's solvers and NumLeanAD's
generic derivatives are written against exactly these binders.

The scalars themselves, and the classes `ROps`, `RCOps` and `ComplexModelOps`, are described in
{ref "scalars"}[Scalars]. This chapter does not repeat them.

```lean -show
namespace GenericCodeChapter
```

# The Scalar Binder
%%%
tag := "generic-code-binder"
%%%

Code generic in a real scalar takes

```
{R Rs : Type} [RealModelOps R Rs]
```

`R` is the scalar and `Rs` its packed storage. {name}`RealModelOps` bundles the scalar operations
`ROps R`, the storage `ArrayType Rs R` (the default storage of `R`, so that `R^[n]` can be
written), the tensor operations `TensorRingOps Rs R`, and `Axpy R R`. `Rs` is an `outParam`: a
call site that knows `R` finds it. The three instances are `Float64` and `Float32`, stored in a
`Buffer`, and `ℝ`, stored in an `Array`:

```lean
example : RealModelOps Float64 (Buffer Float64) :=
  inferInstance
example : RealModelOps Float32 (Buffer Float32) :=
  inferInstance
noncomputable example : RealModelOps ℝ (Array ℝ) :=
  inferInstance
```

With this binder, `R^[n]` has everything of {ref "arithmetic"}[Arithmetic and reductions] that
does not map a function over the entries: `+`, `•`, `Axpy.axpy`, `sum`, `dot`, `RNorm.rnorm` and
`*ᵥ`. The relative residual `‖A v - b‖ / ‖b‖`, once for every scalar:

```lean
def relResidual {R Rs : Type} [RealModelOps R Rs]
    {n m : Nat} (A : R^[n, m]) (b : R^[n]) (v : R^[m]) :
    R :=
  RNorm.rnorm (A *ᵥ v - b) / RNorm.rnorm b
```

At `ℝ` it is a statement about real matrices:

```lean
example {n m : Nat} (A : ℝ^[n, m]) (b : ℝ^[n]) (v : ℝ^[m]) :
    relResidual A b v = ‖A *ᵥ v - b‖ / ‖b‖ := by
  simp [relResidual,
    LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ),
    norm₂_eq_norm]
```

At the floats the scalar is found from the arguments:

```lean
def A64 : Float64^[2, 2] := ⊞[[2.0, 1], [1, 3]]
def A32 : Float32^[2, 2] := ⊞[[2.0, 1], [1, 3]]
```
```lean (name := relResidual)
#eval (relResidual A64 ⊞[3.0, 5] ⊞[1.0, 1],
       relResidual A32 ⊞[3.0, 5] ⊞[1.0, 1])
```
```leanOutput relResidual
(0.171499, 0.171499)
```

# Kernels Need a Second Binder
%%%
tag := "generic-code-kernels"
%%%

`map`, `zipWith`, `mapSum`, `mapMax`, `maxEntry`, `minEntry`, `logSumExp` and `softmax` run an
element-wise kernel. They need the class {name}`TensorKernelOps`, and {name}`RealModelOps` does not
provide it. Generic code that calls one of them without the class fails:

```lean +error (name := noKernel)
def scaleNo {R Rs : Type} [RealModelOps R Rs] {n : Nat}
    (c : R) (x : R^[n]) : R^[n] :=
  x.map fun v => c * v
```
```leanOutput noKernel
failed to synthesize instance of type class
  TensorKernelOps Rs R

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The fix is a second instance argument:

```
{R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R]
```

```lean
def scale {R Rs : Type} [RealModelOps R Rs]
    [TensorKernelOps Rs R] {n : Nat} (c : R) (x : R^[n]) :
    R^[n] :=
  x.map fun v => c * v
```

At a concrete scalar the instance is found. There is one instance per storage and scalar:
`Buffer Float64`, `Buffer Float32`, and `Array K` for every scalar `K` stored in an `Array`, which
covers `ℝ`:

```lean (name := synthKernel)
#synth TensorKernelOps (Buffer Float64) Float64
```
```leanOutput synthKernel
KernelLang.Host.instTensorKernelOpsF64
```

```lean (name := synthKernelReal)
#synth TensorKernelOps (Array ℝ) ℝ
```
```leanOutput synthKernelReal
instTensorKernelOpsArray
```

So the caller of `scale` writes nothing extra:

```lean (name := scaleEval)
#eval (scale 2.0 (⊞[1.0, 2, 3] : Float64^[3]),
       scale 2.0 (⊞[1.0, 2, 3] : Float32^[3]))
```
```leanOutput scaleEval
([2.000000,4.000000,6.000000], [2.000000,4.000000,6.000000])
```

## Why the Binder Is There
%%%
tag := "generic-code-why"
%%%

A map at a concrete scalar is compiled where it is written. Inside a declaration at `Float64` or
`Float32`, the default argument `map_code` of `Tensor.map` compiles the kernel of the lambda to C
and declares it next to the declaration, as a family of kernels. The map runs it from a tuned
size on:

```lean
def square64 (x : Float64^[3]) : Float64^[3] :=
  x.map fun v => v * v
```
```lean (name := square64Kernel)
#check @square64.map_1
```
```leanOutput square64Kernel
square64.map_1 : ℕ → KernelLang.Kernel
```

Code generic in `R` does not know the scalar where it is elaborated, so there is nothing to
compile. Neither `scale` nor a function that calls it at `Float64` gets a kernel of its own:

```lean
def scale64 (x : Float64^[3]) : Float64^[3] :=
  scale 2.0 x
```
```lean +error (name := scaleNoKernel)
#check @scale.map_1
```
```leanOutput scaleNoKernel
Unknown constant `GenericCodeChapter.scale.map_1`
```
```lean +error (name := scale64NoKernel)
#check @scale64.map_1
```
```leanOutput scale64NoKernel
Unknown constant `GenericCodeChapter.scale64.map_1`
```

A generic map runs the instance of `TensorKernelOps` that the caller passes: at `Float64` that is
NumLean's loop over the storage, not a kernel compiled for the lambda. The values are the same,
since the law of the class fixes them; the speed is not. One exception: `maxEntry` and `minEntry`
(and so `softmax` and `logSumExp`) are written generically in the library itself, and the `Float64`
and `Float32` instances recognise their two fixed kernels when they run and use a compiled fold
from a tuned size on.

Until 2026-11-22 {name}`RealModelOps` carried `TensorKernelOps` as a parent. NumLean commit
`445e9bc3` removed it: the compiled code of a kernel is found only where the scalar is known, and a
model that promised the kernels hid that generic code does not find it. Since commit `fac0d53`
(2026-12-01) NumLean's generic loops are a definition and no longer an instance, so no instance
fills in `TensorKernelOps` for code that forgot the argument. The error above is the result.

The binder is *expected to be temporary*. The intended fix is that the compiler specializes
kernel-generic code fully from the final `main`, so that every map is compiled at the scalar the
program runs at. Lean cannot enforce that today. Until then:

- Code that maps kernels takes `[TensorKernelOps Rs R]` next to `[RealModelOps R Rs]`.
- Code that only adds, scales, sums, and takes inner products, norms and matrix products does not.
- A map that must run as a compiled kernel is written in a function at the concrete scalar.

Complex code needs no second binder. `cmap`, `czipWith`, `cmapSum` and `cmapMax` resolve
`ComplexTensorKernelOps Ks K` to NumLean's one generic instance, which runs the loops on any
storage; `[ComplexModelOps R K Ks]` alone is enough. There are no compiled complex map kernels,
so there is nothing for a binder to carry (see {ref "class-map"}[Class Map]).

# One Function at Float64, Float32 and ℝ
%%%
tag := "generic-code-precisions"
%%%

The variance of `x₁, …, xₙ` is `(1/n) ∑ xᵢ² - ((1/n) ∑ xᵢ)²`. As a program generic in `R` it uses
a map in `mapSum`, so it takes both binders:

```lean
def variance {R Rs : Type} [RealModelOps R Rs]
    [TensorKernelOps Rs R] {n : Nat} (x : R^[n]) : R :=
  let mean := x.sum / n
  x.mapSum (fun v => v * v) / n - mean * mean
```

At `ℝ` it is the formula:

```lean
example {n : Nat} (x : ℝ^[n]) :
    let mean := (∑ i : Fin n, x[i]) / n
    let meanSq := (∑ i : Fin n, x[i] ^ 2) / n
    variance x = meanSq - mean ^ 2 := by
  simp [variance, Tensor.Lemmas.mapSum_eq_foldl_fin,
    Fin.foldl_add_eq_sum, pow_two, Tensor.Lemmas.sum_eq_sum]
```

The same function runs at both float types. The exact variance of `1000, 1001, 1002` is `2/3`.
The formula subtracts two numbers near `10⁶`, which `Float64` represents to about `10⁻¹⁰` and
`Float32` to about `0.06`:

```lean (name := variance)
#eval (variance (⊞[1000.0, 1001, 1002] : Float64^[3]),
       variance (⊞[1000.0, 1001, 1002] : Float32^[3]))
```
```leanOutput variance
(0.666667, 0.687500)
```

At `10000, 10001, 10002` the `Float32` result has no correct digit left:

```lean (name := variance32)
#eval variance (⊞[10000.0, 10001, 10002] : Float32^[3])
```
```leanOutput variance32
0.000000
```

The theorem at `ℝ` says nothing about this; {ref "finite-precision"}[Finite precision] gives the
bounds. The formula is checked once, and the precision is chosen at the call site.

# Operation Classes on States
%%%
tag := "generic-code-states"
%%%

A solver state is not always one `R^[n]`. It can be a matrix, a pair of tensors, or a complex
tensor. Code over a general state `X` takes the operations it uses, one class each:

:::table +header
*
  * Class
  * Provides
*
  * `[AddGroupOps X]`
  * `0`, `+`, `-`, unary `-`
*
  * `[SMul R X]`
  * `c • x`
*
  * `[Axpy R X]`
  * `Axpy.axpy a x y = a • x + y`, fused
*
  * `[Inner R X]`
  * `inner R x y`
*
  * `[RNorm X R]`
  * `RNorm.rnorm x`, the Euclidean norm, with values in `R`
*
  * `[CopyInto X]`
  * copying into an existing buffer, for in-place code ({ref "views-copy-into"}[CopyInto])
:::

They are operation classes, without laws, so the floats have instances. The laws are separate
classes (`LawfulAxpy`, `LawfulRNorm`, `LawfulRNormInner`) that hold at `ℝ`;
{ref "reasoning-real"}[Reasoning at ℝ] uses them.

One step of Richardson iteration for `A x = b` is `x + ω (b - A x)`:

```lean
def richardson {R X : Type} [AddGroupOps X] [Axpy R X]
    (A : X → X) (b : X) (ω : R) (x : X) : X :=
  Axpy.axpy ω (b - A x) x

example {n : Nat} (A : ℝ^[n] → ℝ^[n]) (b x : ℝ^[n])
    (ω : ℝ) :
    richardson A b ω x = ω • (b - A x) + x := by
  simp [richardson]
```

At `Float64`, with `A = 2 I`, from `0`:

```lean (name := richardsonEval)
#eval richardson (R := Float64)
  (fun x : Float64^[2] => 2.0 • x) ⊞[1.0, 1] 0.25 0
```
```leanOutput richardsonEval
[0.250000,0.250000]
```

`R` is named at the call. A state may have `Axpy` instances at several scalars (a complex tensor
has two, see below), so the state does not fix `R`.

The component of `x` orthogonal to `u`, `x - (⟪u, x⟫ / ⟪u, u⟫) u`, needs inner products:

```lean
def project {R Rs : Type} [RealModelOps R Rs]
    {X : Type} [AddGroupOps X] [SMul R X] [Inner R X]
    (u x : X) : X :=
  x - (inner R u x / inner R u u) • u
```

At ℝ the result is orthogonal to `u`:

```lean
example {n : Nat} (u x : ℝ^[n]) (hu : inner ℝ u u ≠ 0) :
    inner ℝ u (project (R := ℝ) u x) = 0 := by
  simp only [project, inner_sub_right, inner_smul_right]
  rw [div_mul_cancel₀ _ hu, sub_self]
```

```lean (name := projectEval)
#eval project (R := Float64)
  (⊞[1.0, 0] : Float64^[2]) ⊞[3.0, 4]
```
```leanOutput projectEval
[0.000000,4.000000]
```

`Inner` is not defined at a bare float scalar, so a scalar cannot be the state of code that needs
an inner product:

```lean +error (name := noInnerScalar)
#synth Inner Float64 Float64
```
```leanOutput noInnerScalar
failed to synthesize
  Inner Float64 Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

The workaround is a vector of one entry, `Float64^[1]`.

# Product States
%%%
tag := "generic-code-products"
%%%

A pair `X × Y` has every class of the table when `X` and `Y` have it, componentwise. The two
components may have different shapes: a velocity and a pressure on a staggered grid is
`R^[n] × R^[n + 1]`. The same `project` runs on a pair:

```lean
def u : Float64^[2] × Float64^[1] := (⊞[1.0, 0], ⊞[0.0])
def w : Float64^[2] × Float64^[1] := (⊞[3.0, 4], ⊞[5.0])
```
```lean (name := projectProd)
#eval project (R := Float64) u w
```
```leanOutput projectProd
([0.000000,4.000000], [5.000000])
```

The inner product of a pair is the sum of the inner products of the components, and
`RNorm.rnorm` is the Euclidean combination `√(‖x‖² + ‖y‖²)` of the component norms, here
`√(3² + 4² + 5²)`:

```lean (name := prodInnerNorm)
#eval (inner Float64 u w, (RNorm.rnorm w : Float64))
```
```leanOutput prodInnerNorm
(3.000000, 7.071068)
```

Mathlib's norm `‖·‖` on a product is the maximum norm, so on pairs `rnorm` and `‖·‖` are
different functions even at `ℝ`. Statements about general states use `RNorm.rnorm` or `norm₂ ℝ`,
never `‖·‖`; SciLean's {ref "conventions"}[conventions] follow this rule.

SciLean's ODE solvers take any such state. A harmonic oscillator as a pair of position and
momentum, `q' = p`, `p' = -q`, over a quarter period, from `q = (1, 0)` and `p = (0, 1)`, with
relative tolerance `10⁻⁸`:

```lean
def oscillator :
    SciLean.ODE.Result Float64
      (Float64^[2] × Float64^[2]) :=
  SciLean.ODE.solve (fun _ s => (s.2, -s.1))
    0 1.5707963267948966 (⊞[1.0, 0], ⊞[0.0, 1])
    .dopri5 { rtol := 1e-8, atol := 1e-10 }
```
```lean (name := oscillatorEval)
#eval (oscillator.succeeded, oscillator.x)
```
```leanOutput oscillatorEval
(true, ([-0.000000,1.000000], [-1.000000,-0.000000]))
```

The exact state is `q = (0, 1)`, `p = (-1, 0)`; `-0.000000` is a small negative error. {ref "ode"}[ODEs] covers the solver.

# Complex States as Vectors
%%%
tag := "generic-code-complex"
%%%

A complex tensor `Complex64^[n]` is also a real vector space over `Float64`, of dimension `2 n`.
It has `SMul Float64`, `Axpy Float64`, `Inner Float64` and `RNorm` with values in `Float64`, so
code generic in a real `R` and a state `X` takes it with `R := Float64`:

```lean
def z : Complex64^[2] := ⊞[⟨1.0, 2.0⟩, ⟨3.0, -1.0⟩]
```
```lean (name := complexRichardson)
#eval richardson (R := Float64)
  (fun x : Complex64^[2] => 2.0 • x) z 0.25 0
```
```leanOutput complexRichardson
[(0.250000, 0.500000),(0.750000, -0.250000)]
```

The real inner product is the real part of the complex one, `∑ (re xᵢ re yᵢ + im xᵢ im yᵢ)`. The
complex inner product `inner Complex64` is the sesquilinear `dot`:

```lean (name := complexInner)
#eval (inner Float64 z z, inner Complex64 z z,
  (RNorm.rnorm z : Float64))
```
```leanOutput complexInner
(15.000000, ⟨15.000000, 0.000000⟩, 3.872983)
```

Which inner product a solver uses is set by its scalar `K`. SciLean's `gmres` takes `[RCOps R K]`
and `[Inner K X]`: called with `K := Float64` on a complex state it works over ℝ, and with
`K := Complex64` over ℂ. {ref "linear-algebra"}[Linear algebra] covers the solver.

# What SciLean and NumLeanAD Assume
%%%
tag := "generic-code-libraries"
%%%

SciLean's solvers take the scalar binder and the state classes they use, and nothing else:

```lean (name := odeSolveSig)
#check @SciLean.ODE.solve
```
```leanOutput odeSolveSig
@SciLean.ODE.solve : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {X : Type} →
      [AddGroupOps X] →
        [SMul R X] →
          [Axpy R X] →
            (R → X → X) →
              R →
                R →
                  X →
                    optParam (SciLean.ODE.Method R) SciLean.ODE.Method.dopri5 →
                      optParam (SciLean.ODE.Config R) { } →
                        autoParam (SciLean.ODE.ErrorNorm R X) SciLean.ODE.solve._auto_1 → SciLean.ODE.Result R X
```

```lean (name := gmresSig)
#check @SciLean.LinearAlgebra.gmres
```
```leanOutput gmresSig
@SciLean.LinearAlgebra.gmres : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {K : Type} →
      [RCOps R K] →
        {X : Type} →
          [AddGroupOps X] →
            [Axpy K X] →
              [Inner K X] →
                [SMul K X] →
                  (X → X) →
                    X →
                      X →
                        SciLean.LinearAlgebra.KrylovConfig R →
                          (optParam (X → X) fun r => r) → optParam ℕ 20 → SciLean.LinearAlgebra.Result R X
```

Code passed to a solver, such as a right-hand side that maps kernels, takes `[TensorKernelOps Rs R]`
itself when it is generic; SciLean's Schrödinger example does. NumLeanAD's generic derivatives
(`assuming lawful`, {ref "computing-derivatives"}[Computing derivatives]) assume
`LawfulTensorKernelOps Rs R` next to `LawfulRealModelOps R`, for the same reason.

```lean -show
end GenericCodeChapter
```
