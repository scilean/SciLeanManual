import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Scalars" =>
%%%
tag := "scalars"
%%%

A scalar is the type of one entry of a tensor. NumLean has four machine scalars, `Float64`,
`Float32`, `Complex64` and `Complex32`, and two exact ones, `ℝ` and `ℂ`, which are used for
statements and do not run. `DoubleDouble` carries twice the precision of a float, as a pair of
floats.

Code does not call `Float.exp` or `Real.exp`. It calls the operations of a class: {name}`FieldOps`
for arithmetic, {name}`RCOps` for what real and complex scalars share, {name}`ROps` for the real
functions. A program written against these classes runs at every scalar that has their
instances. This chapter shows the scalars, then the classes and what each of them gives.

```lean -show
namespace ScalarsChapter
```

# Real Floats
%%%
tag := "scalars-real-floats"
%%%

{name}`NumLean.Float64` is Lean's `Float`, the IEEE `binary64` type, under a second name (an
`abbrev`). `Float32` is Lean's `binary32` type. A decimal literal takes its type from the expected
type, and without one it is a `Float`:

```lean (name := litTypes)
#check ((2.5 : Float64), (2.5 : Float32), 2.5)
```
```leanOutput litTypes
(2.5, 2.5, 2.5) : Float64 × Float32 × Float
```

A literal is rounded once, to the nearest value of its type, so `0.1` at `Float32` is a different
number from `0.1` at `Float64`. The conversions are `Float32.toFloat` (exact) and
`Float.toFloat32` (rounded):

```lean (name := convert)
#eval ((0.1 : Float32).toFloat == 0.1,
  (0.1 : Float64).toFloat32 == 0.1)
```
```leanOutput convert
(false, true)
```

There is no implicit conversion between the two, for scalars or for tensors
({ref "tensors-element-types"}[Element types]).

## Constants

{name}`ROps` gives the constants of a real scalar. `ROps.machinePrec` is the distance from `1` to
the next float, `2⁻⁵²` at `Float64` and `2⁻²³` at `Float32`:

```lean (name := machinePrec)
#eval
  let ε : Float64 := ROps.machinePrec
  (ε * 2 ^ 52, 1 + ε == 1, 1 + ε / 2 == 1)
```
```leanOutput machinePrec
(1.000000, false, true)
```

```lean (name := machinePrec32)
#eval
  let ε : Float32 := ROps.machinePrec
  (ε * 2 ^ 23, 1 + ε == 1, 1 + ε / 2 == 1)
```
```leanOutput machinePrec32
(1.000000, false, true)
```

`machinePrec` is how generic code decides that a quantity is zero: it compares the quantity with
`machinePrec * scale`, where `scale` is the size of the data it was computed from. At `ℝ` it is
`0`, so the same test is exact there.

`ROps.pi` is the correctly rounded `π`, and `ROps.minSubnormal` the smallest positive float.
Printing shows six decimals only, so the latter is tested rather than printed:

```lean (name := consts)
#eval
  let s : Float64 := ROps.minSubnormal
  ((ROps.pi : Float64), (ROps.pi : Float32),
    decide (0 < s), s / 2 == 0)
```
```leanOutput consts
(3.141593, 3.141593, true, true)
```

## Special Values

`NaN` and `±∞` are values of `Float64` and `Float32`. Their classification is part of
{name}`ROps`: `isNaN`, `isFinite` and `isInf`. `ROps.IsFinite x` is the decidable `Prop` form of
`isFinite`, in which theorems state their hypotheses:

```lean
def nan : Float64 := 0.0 / 0.0
def inf : Float64 := 1.0 / 0.0
```
```lean (name := classify)
#eval (ROps.isNaN nan, ROps.isFinite inf, ROps.isInf inf,
  decide (ROps.IsFinite (2.0 : Float64)))
```
```leanOutput classify
(true, false, true, true)
```

`==` on floats is IEEE equality, so `nan == nan` is `false`. `ROps.max` and `ROps.min` propagate
`NaN`, like IEEE `maximum` and unlike C's `fmax`:

```lean (name := nanOps)
#eval (nan == nan, ROps.max nan 1.0, ROps.min 1.0 nan)
```
```leanOutput nanOps
(false, NaN, NaN)
```

## Rounding to Integers

`ROps.floor`, `ROps.ceil` and `ROps.round` return a float and are exact. `round` takes halves away
from zero, like C's `round`. `ROps.floorInt` returns the exact `Int`:

```lean (name := rounding)
#eval
  let x : Float64 := -2.5
  (ROps.floor x, ROps.round x, ROps.round (-x),
    ROps.floorInt x)
```
```leanOutput rounding
(-3.000000, -3.000000, 3.000000, -3)
```

`ROps.cellIndex x n` is `⌊x⌋` clamped to `Fin (n + 1)`: the cell of `x` on a uniform grid, with
`NaN` sent to `0`.

```lean (name := cellIndex)
#eval
  let cell (x : Float64) := ROps.cellIndex x 5
  (cell 3.7, cell 7.3, cell nan)
```
```leanOutput cellIndex
(3, 5, 0)
```

# Complex Floats
%%%
tag := "scalars-complex-floats"
%%%

{name}`Complex64` is a structure of two `Float64`, `re` and `im`, stored unboxed. {name}`Complex32`
is the same over `Float32`. A value is written with the anonymous constructor, and a decimal
literal is a real number:

```lean
def z : Complex64 := ⟨1.0, 2.0⟩
def w : Complex64 := ⟨3.0, -1.0⟩
```
```lean (name := cxArith)
#eval (z * w, z / w, (2.5 : Complex64))
```
```leanOutput cxArith
(⟨5.000000, 5.000000⟩, ⟨0.100000, 0.700000⟩, ⟨2.500000, 0.000000⟩)
```

The generic constructor and projections are `RCOps.make`, `RCOps.re` and `RCOps.im`. The imaginary
unit is `RCOps.I`, and the conjugate is `star`:

```lean (name := cxParts)
#eval
  let i : Complex64 := RCOps.I
  ((RCOps.make 0.0 1.0 : Complex64), i * i,
    star z, RCOps.im z)
```
```leanOutput cxParts
(⟨0.000000, 1.000000⟩, ⟨-1.000000, 0.000000⟩, ⟨1.000000, -2.000000⟩, 2.000000)
```

The complex functions carry a `c` prefix: `cexp`, `clog`, `csqrt`, `cpow`, `csin`, `ccos`, `ctan`,
`csinh`, `ccosh` and `ctanh`. They are Mathlib's principal branches. `RCOps.cabs` and
`RCOps.carg` return a value of the real scalar, here `Float64`. `x • v` multiplies by a real `x`:

```lean (name := cxFns)
#eval
  let i : Complex64 := RCOps.I
  (RCOps.cabs (⟨3.0, 4.0⟩ : Complex64),
    RCOps.cexp ((ROps.pi : Float64) • i))
```
```leanOutput cxFns
(5.000000, ⟨-1.000000, 0.000000⟩)
```

On a branch cut, the sign of a zero imaginary part selects the side:

```lean (name := branchCut)
#eval (RCOps.csqrt (⟨-1.0, 0.0⟩ : Complex64),
  RCOps.csqrt (⟨-1.0, -0.0⟩ : Complex64))
```
```leanOutput branchCut
(⟨0.000000, 1.000000⟩, ⟨0.000000, -1.000000⟩)
```

## Complex Tensors

`Complex64^[n]` and `Complex32^[n]` are tensors like any other, with the arithmetic of
{ref "arithmetic"}[Arithmetic and reductions]. {name}`Tensor.re` and {name}`Tensor.im` take the
parts, and {name}`Tensor.ofReal` embeds a real tensor. Each is one pass over the storage:

```lean
def zs : Complex64^[3] :=
  ⊞[⟨1.0, 2.0⟩, ⟨0.0, -1.0⟩, ⟨3.0, 4.0⟩]
```
```lean (name := cxTensorParts)
#eval
  let x : Float64^[2] := ⊞[1.0, 2.0]
  (zs.re, zs.im, (Tensor.ofReal x : Complex64^[2]))
```
```leanOutput cxTensorParts
([1.000000,0.000000,3.000000], ([2.000000,-1.000000,4.000000], [(1.000000, 0.000000),(2.000000, 0.000000)]))
```

`map`, `zipWith`, `mapSum` and `mapMax` take real entries only:

```lean +error (name := cxMapReal)
#eval zs.map (· * 2)
```
```leanOutput cxMapReal
failed to synthesize instance of type class
  ROps Complex64

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
```leanOutput cxMapReal
could not synthesize default value for parameter 'hk' using tactics
```
```leanOutput cxMapReal
compile_map: unsupported term
  vars 0 * 2
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max` and `x ^ n` (a literal `n : Nat`).
```

Complex tensors have the same operations with a `c` prefix: {name}`Tensor.cmap`,
{name}`Tensor.czipWith`, and the reductions {name}`Tensor.cmapSum` and {name}`Tensor.cmapMax`,
whose function returns a value of the real scalar:

```lean (name := cxMap)
#eval (zs.cmap fun v => v * RCOps.I,
  zs.czipWith (fun a b => a * star b) zs)
```
```leanOutput cxMap
([(-2.000000, 1.000000),(1.000000, 0.000000),(-4.000000, 3.000000)], [(5.000000, 0.000000),(1.000000, 0.000000),(25.000000, 0.000000)])
```

```lean (name := cxReduce)
#eval
  (zs.cmapSum fun v =>
      RCOps.re v * RCOps.re v + RCOps.im v * RCOps.im v,
    zs.cmapMax RCOps.cabs)
```
```leanOutput cxReduce
(31.000000, 5.000000)
```

The kernel of `cmap` is compiled by `compile_map`, as for real tensors
({ref "arithmetic-map"}[Element-wise functions]). It accepts arithmetic, `star`, the parts and
`cabs`, but none of the complex functions:

```lean +error (name := cxMapExp)
#eval zs.cmap RCOps.cexp
```
```leanOutput cxMapExp
could not synthesize default value for parameter 'hk' using tactics
```
```leanOutput cxMapExp
compile_map: unsupported complex term
  RCOps.cexp (vars 0)
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max` and `x ^ n` (a literal `n : Nat`).
```

The workaround is a tensor built from a function, without a kernel:

```lean (name := cxExpOfFn)
#eval (⊞ i => RCOps.cexp zs[i] : Complex64^[3])
```
```leanOutput cxExpOfFn
[(-1.131204, 2.471727),(0.540302, -0.841471),(-13.128783, -15.200784)]
```

The norm and the inner product of a complex tensor are the Hermitian ones:

```lean (name := cxNorm)
#eval ((‖zs‖₂ : Float64), inner Complex64 zs zs)
```
```leanOutput cxNorm
(5.567764, ⟨31.000000, 0.000000⟩)
```

# The Exact Scalars ℝ and ℂ
%%%
tag := "scalars-exact"
%%%

`ℝ` and `ℂ` are Mathlib's real and complex numbers. They have the instances the floats have, so a
program written for a generic scalar can be read at `ℝ`. They are not computable:

```lean +error (name := realEval)
#eval ROps.sqrt (2 : ℝ)
```
```leanOutput realEval
failed to compile definition, consider marking it as 'noncomputable' because it depends on 'instRealModelOpsReal', which is 'noncomputable'
```

At `ℝ` and `ℂ` the operations are Mathlib's functions, by definition:

```lean
example (x : ℝ) : ROps.exp x = Real.exp x := rfl
example (x : ℝ) : ROps.sqrt x = Real.sqrt x := rfl
example (v : ℂ) : RCOps.cexp v = Complex.exp v := rfl
example : ROps.machinePrec (R := ℝ) = 0 := rfl
```

`ℝ^[n]` and `ℂ^[n]` are stored in an `Array`. How a float program relates to its reading at `ℝ` is
the subject of {ref "reasoning-real"}[Reasoning at ℝ].

# The Operation Classes
%%%
tag := "scalars-classes"
%%%

A program names the operations it uses by the class it takes. There are three classes, each
extending the one before:

- {name}`FieldOps` `K`: `+`, `-`, `*`, `/`, `⁻¹`, `0`, `1`, numerals, decimal literals and casts
  from `ℕ`, `ℤ` and `ℚ`.
- {name}`RCOps` `R K`, a real or complex scalar `K` over its real scalar `R`: in addition the norm
  `‖z‖₂ : R` and its square `‖z‖₂²` (class `RNorm K R`), the real action `•`, `star`, `==`, the parts `make`, `re`, `im` and `I`,
  and the complex functions `cexp` … `ctanh`, `cabs`, `carg`.
- {name}`ROps` `R`, a real scalar: in addition the order `≤` and `<`, `exp`, `log`, `sqrt`, `pow`,
  `fma`, the trigonometric and hyperbolic functions and their inverses, `atan2`, `exp2`, `log2`,
  `log10`, `cbrt`, `abs`, `max`, `min`, `floor`, `ceil`, `round`, `floorInt`, `cellIndex`, the
  classification `isNaN`, `isFinite` and `isInf`, and the constants `pi`, `machinePrec` and
  `minSubnormal`.

`ROps R` extends `RCOps R R`: a real scalar is its own complex scalar, with zero imaginary part and
complex functions equal to the real ones. The instances are:

:::table +header
*
  * Class
  * Instances
*
  * {name}`FieldOps`
  * `Float64`, `Float32`, `Complex64`, `Complex32`, `ℝ`, `ℂ`, and every Mathlib field
*
  * {name}`RCOps`
  * `RCOps Float64 Complex64`, `RCOps Float32 Complex32`, `RCOps ℝ ℂ`, and `RCOps R R` for every real scalar `R`
*
  * {name}`ROps`
  * `Float64`, `Float32`, `ℝ`
:::

## Which Class a Program Needs

An average uses only field arithmetic. With `[FieldOps K]` it runs at every scalar, real or
complex:

```lean
def average {K : Type} [FieldOps K] (a b : K) : K :=
  (a + b) / 2
```
```lean (name := average)
#eval (average (1.0 : Float64) 2.0, average z w)
```
```leanOutput average
(1.500000, ⟨2.000000, 0.500000⟩)
```

The modulus is in {name}`RCOps`. The real scalar `R` is an `outParam`, found from `K`, so the
function takes a real or a complex argument:

```lean
def modulus {R K : Type} [FieldOps R] [RCOps R K]
    (v : K) : R :=
  RCOps.cabs v
```
```lean (name := modulus)
#eval (modulus (-2.0 : Float64),
  modulus (⟨3.0, 4.0⟩ : Complex64))
```
```leanOutput modulus
(2.000000, 5.000000)
```

The real functions need {name}`ROps`. Under `[FieldOps K]` they are not found:

```lean +error (name := noExp)
def expField {K : Type} [FieldOps K] (v : K) : K :=
  ROps.exp v
```
```leanOutput noExp
failed to synthesize instance of type class
  ROps K

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

A function of a real scalar takes `[ROps R]`. The roots of `a t² + b t + c` by the textbook
formula, and with the root of larger magnitude computed first so that nothing cancels:

```lean
def rootsNaive {R : Type} [ROps R] (a b c : R) : R × R :=
  let d := ROps.sqrt (b * b - 4 * a * c)
  ((-b + d) / (2 * a), (-b - d) / (2 * a))

def roots {R : Type} [ROps R] (a b c : R) : R × R :=
  let d := ROps.sqrt (b * b - 4 * a * c)
  let q := if b < 0 then (-b + d) / 2 else (-b - d) / 2
  (q / a, c / q)
```

At `ℝ` the two agree. At `Float32` the small root of `t² - 10⁴ t + 1` cancels to zero in the
textbook formula:

```lean (name := roots)
#eval
  let (a, b, c) : Float32 × Float32 × Float32 :=
    (1.0, -1e4, 1.0)
  ((rootsNaive a b c).2, (roots a b c).2)
```
```leanOutput roots
(0.000000, 0.000100)
```

## Laws

The operation classes carry no arithmetic laws, because floats break them. The laws are separate
classes. `LawfulROps` and `LawfulRCOps` state the exact model through the map `toReal : R → ℝ`
and hold at `ℝ` and `ℂ`; they are the subject of {ref "reasoning-real"}[Reasoning at ℝ].
`LawfulRoundingROps` and `LawfulRoundingRCOps` bound the rounding errors, hold at the floats and at
`ℝ`, and are the subject of {ref "finite-precision"}[Finite precision].

# Model Bundles
%%%
tag := "scalars-models"
%%%

A tensor needs a storage as well as a scalar. {name}`RealModelOps` `R Rs` bundles the real scalar
`R` with its storage `Rs`: `ROps R`, the storage operations, the tensor ring operations (`+`, `•`,
`dot`, `*ᵥ`, …), the element-wise kernels (`map`, `zipWith`, `mapSum`, `maxEntry`, …) and
`Axpy R R`. The storage is an `outParam`, found from `R`:

```lean (name := realModel)
#synth RealModelOps Float64 _
```
```leanOutput realModel
instRealModelOpsFloat64Buffer
```

The instances are `Float64` with `Buffer Float64`, `Float32` with `Buffer Float32`, and `ℝ` with
`Array ℝ`. {name}`ComplexModelOps` `R K Ks` is the complex counterpart over a real model:
`RCOps R K`, the storage `Ks` of `K` and its tensor operations. Its instances are `Complex64`,
`Complex32` and `ℂ`:

```lean (name := complexModel)
#check (inferInstance : ComplexModelOps _ Complex32 _)
```
```leanOutput complexModel
inferInstance : ComplexModelOps Float32 Complex32 (Buffer Complex32)
```

The complex kernels (`cmap`, `czipWith`, …) are not in the complex bundle; a generic instance
provides them for every storage. How code generic in the scalar is written is the subject of
{ref "generic-code"}[Generic code].

There is no instance `ComplexModelOps R R Rs`: a real scalar is not a complex model.

```lean +error (name := noRealComplex)
#synth ComplexModelOps Float64 Float64 _
```
```leanOutput noRealComplex
failed to synthesize
  ComplexModelOps Float64 Float64 ?m.3

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

Code generic in a complex `K` therefore does not run at `Float64`; it needs a second version over
`[RealModelOps R Rs]`.

# Double-Double Numbers
%%%
tag := "scalars-double-double"
%%%

{name}`DoubleDouble` `F` is a pair `⟨hi, lo⟩` of floats that stands for the exact sum `hi + lo`.
It carries about twice the precision of `F`: 106 bits at `Float64`. The operations are plain
functions: {name}`DoubleDouble.ofFloat`, {name}`DoubleDouble.add`, {name}`DoubleDouble.mul`, and
{name}`DoubleDouble.mulF` (by a float). At `Float64`, `1` is lost when added to `10¹⁶`. In
double-double it is kept:

```lean
def big : Float64 := 1e16

def ddSum : DoubleDouble Float64 :=
  let s := DoubleDouble.add (.ofFloat big) (.ofFloat 1.0)
  DoubleDouble.add s (.ofFloat (-big))
```
```lean (name := ddSum)
#eval (big + 1 - big, ddSum.hi, ddSum.lo)
```
```leanOutput ddSum
(0.000000, 1.000000, 0.000000)
```

`DoubleDouble` has no `ROps`, no arithmetic notation and no division, and there is no rounding back
to a single float; the parts are read as `hi` and `lo`:

```lean +error (name := ddNoAdd)
#eval
  let a := DoubleDouble.ofFloat big
  a + a
```
```leanOutput ddNoAdd
failed to synthesize instance of type class
  HAdd (DoubleDouble Float64) (DoubleDouble Float64) ?m.1

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The error bounds of `add`, `mul` and `mulF` are proved and are stated in
{ref "finite-precision"}[Finite precision].

```lean -show
end ScalarsChapter
```
