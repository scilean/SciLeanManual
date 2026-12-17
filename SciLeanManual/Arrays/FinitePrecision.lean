import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Finite Precision" =>
%%%
tag := "finite-precision"
%%%

A program run at `Float64` does not compute the value it computes at ℝ. NumLean states how far
apart the two are. Every rounding bound has the form

`|toReal computed - exact| ≤ C u + C' η`

where `toReal` is the real number a float represents, `u` the unit roundoff and `η` the underflow
bound, and `C`, `C'` depend only on the data and the length of the computation. The bounds are
theorems about the program as written. Nothing is computed or checked at run time unless the
program asks for it.

`toReal` and the exact models are introduced in {ref "reasoning-real"}[Reasoning at ℝ]; the scalar
types are in {ref "scalars"}[Scalars]. This chapter covers the constants `u` and `η`, the standard
model of one operation, which float facts the library states, the bounds of sums and products, how
a program uses a bound, the error-free transformations and double-double numbers, and what is not
covered.

```lean -show
namespace FinitePrecisionChapter
```

# The Unit Roundoff
%%%
tag := "finite-precision-constants"
%%%

Every real scalar has two computable constants, {name}`ROps.machinePrec` and
{name}`ROps.minSubnormal`: the spacing of the floats at `1` and the smallest positive subnormal.
Both are `0` at ℝ. The spacing is `2⁻⁵²` at `Float64` and `2⁻²³` at `Float32`; the printer
shows six decimals only, so the reciprocals are printed:

```lean (name := machinePrec)
#eval (1 / (ROps.machinePrec : Float64),
  1 / (ROps.machinePrec : Float32))
```
```leanOutput machinePrec
(4503599627370496.000000, 8388608.000000)
```

The bounds use half of them, as real numbers: {name}`unitRoundoff` is `u = toReal machinePrec / 2`
and {name}`underflowBound` is `η = toReal minSubnormal / 2`. Their values are theorems:

```lean
example : unitRoundoff Float64 = 2 ^ (-53 : ℤ) :=
  Float64.Lemmas.unitRoundoff_eq_two_zpow

example : underflowBound Float64 = 2 ^ (-1075 : ℤ) :=
  Float64.Lemmas.underflowBound_eq_two_zpow

example : unitRoundoff Float32 = 2 ^ (-24 : ℤ) :=
  Float32.Lemmas.unitRoundoff_eq_two_zpow

example : unitRoundoff ℝ = 0 := unitRoundoff_real
```

Both constants are irreducible. A proof rewrites with these lemmas; it does not unfold the
definitions.

`machinePrec` is also the tolerance of generic code. A quantity is negligible when it is at most
`machinePrec` times its natural scale, never when it is `== 0` and never against a bare
`machinePrec`. At ℝ the test is exact equality to zero:

```lean
def negligible {R : Type} [ROps R] (x scale : R) : Bool :=
  decide (ROps.abs x ≤ ROps.machinePrec * scale)
```
```lean (name := negligible)
#eval (negligible (1e-17 : Float64) 1,
  negligible (1e-17 : Float64) 1e-20)
```
```leanOutput negligible
(true, false)
```

# The Standard Model
%%%
tag := "finite-precision-standard-model"
%%%

At ℝ, `a + b` is the sum. At a float type it is the sum rounded once. The class
{name}`LawfulRoundingROps` states this standard model (Higham, *Accuracy and Stability of
Numerical Algorithms*, §2.2) for a scalar `R`. Its instances are `ℝ`, `Float64` and `Float32`. For
addition:

```lean (name := addError)
#check @LawfulRoundingROps.add_error_le
```
```leanOutput addError
@LawfulRoundingROps.add_error_le : ∀ {R : Type u_1} [inst : ROps R] [inst_1 : ToReal R] [LawfulRoundingROps R]
  {a b : R}, ROps.IsFinite (a + b) → |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff R * |toReal a + toReal b|
```

Multiplication and division add the absolute error `η`, for results in the subnormal range;
addition and subtraction are exact there and have no `η`:

```lean (name := mulError)
#check @LawfulRoundingROps.mul_error_le
```
```leanOutput mulError
@LawfulRoundingROps.mul_error_le : ∀ {R : Type u_1} [inst : ROps R] [inst_1 : ToReal R] [LawfulRoundingROps R]
  {a b : R},
  ROps.IsFinite (a * b) →
    |toReal (a * b) - toReal a * toReal b| ≤ unitRoundoff R * |toReal a * toReal b| + underflowBound R
```

Every bound assumes that the result is finite. `ROps.IsFinite x` is a decidable `Prop`, so a proof
for a literal is `by decide`, and a program can test it. Nothing is claimed about a result that is
`NaN` or infinite; `toReal` maps those to `0`.

The bound is sharp. `1 + u` lies exactly halfway between `1` and the next float `1 + 2u`, and
rounds to `1`; the error is `u`, and the bound is `u (1 + u)`:

```lean (name := sharpAdd)
#eval let u : Float64 := ROps.machinePrec / 2
  (1 + u == 1, 1 + 2 * u == 1)
```
```leanOutput sharpAdd
(true, false)
```

The class also states the operations that do not round. `neg`, `abs`, `max`, `min`, the
comparisons, `floor`, `ceil`, `round` and `0 + a` are exact on finite operands, and `√`, decimal
literals and `π` are correctly rounded:

```lean
example (a b : Float64) (ha : ROps.IsFinite a)
    (hb : ROps.IsFinite b) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) :=
  LawfulRoundingROps.toReal_max ha hb

example (a : Float64) (ha : ROps.IsFinite a) :
    toReal (ROps.floor a) = (⌊toReal a⌋ : ℝ) :=
  LawfulRoundingROps.toReal_floor ha
```

Complex scalars have {name}`LawfulRoundingRCOps`, with instances `ℂ`, `Complex64` and `Complex32`.
Complex multiplication is stated as bounds on the real and imaginary parts only.

# Which Facts Are Stated
%%%
tag := "finite-precision-allowed"
%%%

A fact about a float type is stated if and only if it holds for every IEEE-conforming evaluation:
in any order of the operations, with or without fused multiply-add. So the library states

- error bounds against `toReal`,
- the exact operations above,
- finiteness and NaN propagation (a finite `a + b` has finite operands).

It never states an algebraic identity that would fix the evaluation: no associativity, no
`Axpy.axpy a x y = a • x + y`, no `rfl` lemma about a float sum. Such an identity is false at
`Float64`, and a compiler or a kernel that sums in another order would contradict it:

```lean (name := assoc)
#eval let a : Float64 := 1e16
  ((a + 1) + 1, a + (1 + 1))
```
```leanOutput assoc
(10000000000000000.000000, 10000000000000002.000000)
```

The exact laws are {name}`LawfulROps`, and only exact models have them. A float type is not an
instance:

```lean +error (name := noLawful)
#synth LawfulROps Float64
```
```leanOutput noLawful
failed to synthesize
  LawfulROps Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

Exact algebra stays at ℝ and ℂ. A theorem about a generic program is stated at an exact model and
holds there; the same program at `Float64` gets error bounds through `LawfulRoundingROps`. Every
exact model is a rounding model with `u = η = 0`, by the instance
{name}`LawfulROps.toLawfulRoundingROps`, so a bound proved generically specializes to equality at
ℝ.

Some operations have an exact law at the floats too, because the law is the order of evaluation
itself. The element-wise maps and the sequential reductions of
{ref "arithmetic-map"}[element-wise functions] need no law class: `getElem_map`, `mapSum_eq_foldl`
and `mapMax_eq_foldl` (in `Tensor.Lemmas`) hold at every scalar. The scatter-add has the class
{name}`LawfulTensorScatterAddOps` (every destination adds its contributions in index order). An
implementation that keeps the order is an instance.

# Sums and Products
%%%
tag := "finite-precision-gamma"
%%%

## The Constant γ

`n` roundings in a row multiply the error by at most `(1 + u)ⁿ`. The bounds write `(1 + u)ⁿ - 1 ≤
γₙ` with `γₙ = n u / (1 - n u)`, Higham's constant. It is {name}`Rounding.gamma`, meaningful when
`n u < 1`, the side condition {name}`Rounding.GammaValid`:

```lean
example (u : ℝ) (n : ℕ) :
    Rounding.gamma u n = n * u / (1 - n * u) := rfl

example (u : ℝ) (n : ℕ) :
    Rounding.GammaValid u n ↔ (n : ℝ) * u < 1 :=
  Iff.rfl
```

At `Float64` the side condition is closed by rewriting `u` and `norm_num`:

```lean
example :
    Rounding.GammaValid (unitRoundoff Float64) 1000 := by
  rw [Float64.Lemmas.unitRoundoff_eq_two_zpow]
  unfold Rounding.GammaValid
  norm_num
```

## Dot Products

The dot product of two vectors of length `N` is within `γ_N` times the dot product of the absolute
values, plus an underflow term. The statement names its constants with `let` and compares with
Mathlib's `⬝ᵥ` on the real images `toRealVec`:

```lean (name := dotError)
#check @Tensor.Lemmas.dot_error_le
```
```leanOutput dotError
@Tensor.Lemmas.dot_error_le : ∀ {R Rs : Type} [inst : ArrayType Rs R] [inst_1 : HasDefaultFlatRepr R Rs] {I : Type}
  {nI : ℕ} [inst_2 : IndexType I nI] [inst_3 : ROps R] [inst_4 : TensorRingOps Rs R] [inst_5 : ToReal R]
  [LawfulRoundingTensorRingOps Rs R] [inst_7 : Fintype I] (x y : R^[I]),
  ROps.IsFinite (x.dot y) →
    Rounding.GammaValid (unitRoundoff R) nI →
      have N := nI;
      have u := unitRoundoff R;
      have η := underflowBound R;
      have γ := Rounding.gamma u N;
      have ε := Rounding.loopUnderflow u η N;
      |toReal (x.dot y) - x.toRealVec ⬝ᵥ y.toRealVec| ≤ γ * |x.toRealVec| ⬝ᵥ |y.toRealVec| + ε
```

{name}`Rounding.loopUnderflow` is `(1 + γ_{N-1}) N η`, below `10⁻³⁰⁰` for any length that fits in
memory. A sum with cancellation shows what the bound allows. The exact dot product of `x` with the
vector of ones is `1`; at `Float64` the `1` is absorbed by `10¹⁶`:

```lean
def x : Float64^[3] := ⊞[1e16, 1, -1e16]
def ones : Float64^[3] := ⊞[1.0, 1, 1]
```
```lean (name := dotCancel)
#eval x.dot ones
```
```leanOutput dotCancel
0.000000
```

The error is `1`. The bound is `γ₃ (|x| ⬝ᵥ |ones|) = γ₃ (2·10¹⁶ + 1)`, about `6.7`:

```lean (name := dotBound)
#eval let u : Float64 := ROps.machinePrec / 2
  let γ := 3 * u / (1 - 3 * u)
  γ * (2e16 + 1)
```
```leanOutput dotBound
6.661338
```

The bound holds for any order of summation. Reordered, the same entries give the exact result:

```lean (name := dotReorder)
#eval (⊞[1e16, -1e16, 1] : Float64^[3]).dot ones
```
```leanOutput dotReorder
1.000000
```

A summation tree with `n` leaves has depth at most `n - 1`, and the bound is `γ` of the depth. So
one statement covers the sequential loops of NumLean, the compiled kernels, which sum in chunks or
lanes, and a pairwise sum. The bound is a worst case: for random-like data the rounding errors
grow like `√n u`, not `n u`.

## Matrix Products

The matrix–vector product `A *ᵥ x` is bounded entry by entry against Mathlib's `Matrix.mulVec` on
{name}`Tensor.toRealMatrix` and {name}`Tensor.toRealVec`. `|M|` is the entry-wise absolute value,
from the scope `Matrix.EntrywiseOrder`:

```lean (name := gemvError)
#check @Tensor.Lemmas.matVecMul_error_le
```
```leanOutput gemvError
@Tensor.Lemmas.matVecMul_error_le : ∀ {R Rs : Type} [inst : ArrayType Rs R] [inst_1 : HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : ℕ} [inst_2 : IndexType I nI] [inst_3 : IndexType J nJ] [inst_4 : ROps R]
  [inst_5 : TensorRingOps Rs R] [inst_6 : ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]
  [inst_9 : Fintype J] (A : R^[I, J]) (x : R^[J]) (i : I),
  ROps.IsFinite (A *ᵥ x)[i] →
    Rounding.GammaValid (unitRoundoff R) (nJ + 2) →
      have N := nJ;
      have u := unitRoundoff R;
      have η := underflowBound R;
      have γ := Rounding.gamma u (N + 2);
      have ε := Rounding.gemvUnderflow u η N 1;
      |(A *ᵥ x).toRealVec i - A.toRealMatrix.mulVec x.toRealVec i| ≤ γ * |A.toRealMatrix|.mulVec |x.toRealVec| i + ε
```

The constant is `γ_{N+2}`: `A *ᵥ x` is the general `gemv` `α A x + β y` at `α = 1`, `β = 0`, and
keeps its two extra roundings. {name}`Rounding.gemvUnderflow` is its underflow term. At a concrete
size the side condition is discharged as above. With `open NumLean`, `*ᵥ` is the tensor product,
so the real side is written `Matrix.mulVec`:

```lean
open scoped Matrix.EntrywiseOrder in
example (A : Float64^[2, 3]) (v : Float64^[3]) (i : Fin 2)
    (hfin : ROps.IsFinite ((A *ᵥ v)[i])) :
    let u := unitRoundoff Float64
    let η := underflowBound Float64
    |(A *ᵥ v).toRealVec i -
        A.toRealMatrix.mulVec v.toRealVec i| ≤
      Rounding.gamma u 5 *
          |A.toRealMatrix|.mulVec |v.toRealVec| i +
        Rounding.gemvUnderflow u η 3 1 :=
  Tensor.Lemmas.matVecMul_error_le A v i hfin (by
    rw [Float64.Lemmas.unitRoundoff_eq_two_zpow]
    unfold Rounding.GammaValid
    norm_num)
```

The same file has {name}`Tensor.Lemmas.matMul_error_le` for `A *ᵥ B`, and
{name}`Tensor.Lemmas.rnorm_error_le` bounds `‖x‖₂` against `‖toRn x‖`. The sup,
Euclidean and Frobenius forms and the backward forms (`fl(A x) = (A + ΔA) x + e`) are in
`NumLean/Rounding/TensorLemmas.lean`. The bounds of each tensor kernel (`sum`, `dot`, `axpy`,
`gemv`, `gemm`, …) are the fields of the class {name}`LawfulRoundingTensorRingOps`
(`NumLean/Rounding/Interface.lean`), with instances at `Float64` and `Float32` storage for both
NumLean's loops and the compiled kernels.

# Using a Bound in a Program
%%%
tag := "finite-precision-using"
%%%

A bound needs a proof that the result is finite. A program tests finiteness at run time, with
`isFinite` compiled to C `isfinite`, and passes the proof on. The sum then carries its error bound
in its type:

```lean
def safeAdd (a b : Float64) :
    Option {r : Float64 //
      |toReal r - (toReal a + toReal b)| ≤
        unitRoundoff Float64 * |toReal a + toReal b|} :=
  if h : ROps.IsFinite (a + b) then
    some ⟨a + b, LawfulRoundingROps.add_error_le h⟩
  else none
```
```lean (name := safeAdd)
#eval ((safeAdd 1 2).map (·.val),
  (safeAdd 1e308 1e308).map (·.val))
```
```leanOutput safeAdd
(some 3.000000, none)
```

The proof is erased; the compiled code is one addition and one test.

# Fused Multiply-Add and Compiler Flags
%%%
tag := "finite-precision-fma"
%%%

{name}`ROps.fma` `a b c` is `a * b + c` rounded once at a float type, and exact at ℝ. Its law is
the standard model with the underflow term of `*`:

```lean
example (a b c : Float64)
    (h : ROps.IsFinite (ROps.fma a b c)) :
    let exact := toReal a * toReal b + toReal c
    |toReal (ROps.fma a b c) - exact| ≤
      unitRoundoff Float64 * |exact| +
        underflowBound Float64 :=
  LawfulRoundingROps.fma_error_le h
```

The compiled `axpy`, `gemv` and `gemm` kernels use the `fma`s they write, and their bounds cover
them. The C compiler must not contract anything else into an `fma`: the proofs of the fused kernels
model exactly the `fma`s the kernels write, and the error-free transformations of the next section
rely on every other operation being rounded on its own. NumLean and every downstream package
therefore compile with `-mfma -ffp-contract=off` (the lakefile line is in NumLean's `README.md`).
The bounds of plain summation loops hold with or without contraction.

# Error-Free Transformations
%%%
tag := "finite-precision-error-free"
%%%

Some float computations are exact. The rounding error of a sum or a product of two floats is itself
a float, and a few more operations compute it. `IEEEBinary.twoSum a b` returns the rounded sum `s`
and its error `t`, with `s + t = a + b` exactly:

```lean (name := twoSumSpec)
#check @IEEEBinary.twoSum_spec
```
```leanOutput twoSumSpec
@IEEEBinary.twoSum_spec : ∀ {F : Type} [inst : ROps F] [inst_1 : IEEEBinary F] {a b : F},
  ROps.IsFinite a →
    ROps.IsFinite b →
      2 * |toReal a| ≤ IEEEBinary.maxFinite F →
        2 * |toReal b| ≤ IEEEBinary.maxFinite F →
          have s := (IEEEBinary.twoSum a b).1;
          have t := (IEEEBinary.twoSum a b).2;
          have u := unitRoundoff F;
          ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧ |toReal t| ≤ u * |toReal s|
```

The `1` lost in the dot product above is the low part:

```lean (name := twoSum)
#eval IEEEBinary.twoSum (1e16 : Float64) 1
```
```leanOutput twoSum
(10000000000000000.000000, 1.000000)
```

`IEEEBinary.fastTwoSum` (three operations, needs `|b| ≤ |a|`) and `IEEEBinary.twoProd` (one
multiplication and one `fma`) are the others. The product `(10⁸ + 1)²` is not a float; `twoProd`
gives it as an unevaluated sum:

```lean (name := twoProd)
#eval IEEEBinary.twoProd (100000001 : Float64) 100000001
```
```leanOutput twoProd
(10000000200000000.000000, 1.000000)
```

The hypotheses are on exact values: finite operands, no overflow (`|a + b| ≤ maxFinite F`), and for
`twoProd` no underflow of the product. All of them are generic in `[ROps F] [IEEEBinary F]`, so
they hold at `Float64` and `Float32`, and they are `@[inline]`, so the pair is not allocated.

`IEEEBinary.roundToIntMagic x` rounds to the nearest integer by adding and subtracting
`1.5 · 2⁵²`, exactly, for `|x| ≤ 2⁵¹` ({name}`IEEEBinary.roundToIntMagic_spec`). It rounds ties to
even, unlike `ROps.round`, which rounds them away from zero:

```lean (name := magic)
#eval (IEEEBinary.roundToIntMagic (2.5 : Float64),
  IEEEBinary.roundToIntMagic (3.5 : Float64),
  ROps.round (2.5 : Float64),
  ROps.round (3.5 : Float64))
```
```leanOutput magic
(2.000000, 4.000000, 3.000000, 4.000000)
```

# Double-Double Numbers
%%%
tag := "finite-precision-double-double"
%%%

{name}`DoubleDouble` `F` is a pair `hi`, `lo` of floats standing for their exact sum; it carries
about twice the precision of `F`. The operations are built from the error-free transformations:
`DoubleDouble.add` (double-double plus double-double), `DoubleDouble.mulF` (times a float) and
`DoubleDouble.mul`, the algorithms of Joldes, Muller and Popescu (2017). Each has a relative error
bound of order `u²`. For addition it is `5 u² / (1 - 4 u)`:

```lean (name := ddAdd)
#check @DoubleDouble.Lemmas.add_spec
```
```leanOutput ddAdd
@DoubleDouble.Lemmas.add_spec : ∀ {F : Type} [inst : ROps F] [inst_1 : IEEEBinary F],
  3 ≤ IEEEBinary.precision F →
    ∀ {x y : DoubleDouble F},
      x.IsNormalized →
        y.IsNormalized →
          2 * (|toReal x.hi| + |toReal y.hi|) ≤ IEEEBinary.maxFinite F →
            have z := x.add y;
            have u := unitRoundoff F;
            z.IsNormalized ∧ |z.eval - (x.eval + y.eval)| ≤ 5 * u ^ 2 / (1 - 4 * u) * |x.eval + y.eval|
```

`IsNormalized` says that both parts are finite and `hi` is a nearest float of `hi + lo`. The sum of
the cancelling vector `x` from above, accumulated in double-double, keeps the `1`:

```lean
def ddSum (xs : List Float64) : DoubleDouble Float64 :=
  xs.foldl (fun s a => s.add (.ofFloat a)) (.ofFloat 0)
```
```lean (name := ddSum)
#eval let s := ddSum [1e16, 1, -1e16]
  (s.hi, s.lo)
```
```leanOutput ddSum
(1.000000, 0.000000)
```

`DoubleDouble` has no `ROps` instance, no arithmetic notation and no division or square root. It is
a toolkit for writing accurate kernels, not a scalar type for generic code. Exact arithmetic on
floats, as growing expansions built from `twoSum` and `twoProd`, is `AdaptiveFloat F`
(`NumLean/Scalar/AdaptiveFloat.lean`).

# Elementary Functions
%%%
tag := "finite-precision-elementary"
%%%

`exp`, `log`, `sin`, `pow` and the other elementary functions are calls of the C library, which Lean
treats as opaque. Their accuracy is an assumption, the class {name}`ElementaryFnAccuracy`, with one
budget in units of `u` per function. ℝ is an instance with budget `0`; the float types are not:

```lean +error (name := noElementary)
#synth ElementaryFnAccuracy Float64
```
```leanOutput noElementary
failed to synthesize
  ElementaryFnAccuracy Float64

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

A theorem about code that calls these functions takes `[ElementaryFnAccuracy Float64]` as a
hypothesis. The bounds of `logSumExp` and `softmax`
({ref "arithmetic-softmax"}[Log-sum-exp and softmax]) are of this kind:
{name}`Tensor.Lemmas.logSumExp_error_le` and {name}`Tensor.Lemmas.softmax_error_le`.

# What Is Not Covered
%%%
tag := "finite-precision-not-covered"
%%%

- Complex division and complex powers have no bound.
- Division and square root of double-double numbers do not exist.
- Compensated (Kahan) summation is not in the library.
- The accuracy of the C library's elementary functions is assumed, not proved.

The proofs are about Lean core's model of the floats (`Float.Model`). The compiled code calls the
C operators, which Lean already trusts to agree with that model. The other trusted run-time code is
the C `floor`/`ceil`/`round`, core's extern `fma` and the compiled kernels (`AGENTS.md` of NumLean,
"Trusted run-time code").

```lean -show
end FinitePrecisionChapter
```
