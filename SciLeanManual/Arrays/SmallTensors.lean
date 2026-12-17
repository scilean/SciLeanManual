import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Small Tensors" =>
%%%
tag := "small-tensors"
%%%

A point in space, a velocity, a 3×3 stress or Jacobian: these are tensors whose shape is small and
known when the code is written. {name}`SmallTensor` is the type for them. `Float64^⟦3⟧` is a vector
of three doubles and `Float64^⟦3, 3⟧` a 3×3 matrix. A `Float64^[3]` is a packed buffer on the
heap; a `Float64^⟦3⟧` is a value with one unboxed field per entry. At a literal shape its
operations compile to straight-line scalar code, with no loop, no closure and no allocation
beyond the result.

This chapter covers the type, its operations, the determinant and the cross product, the
conversions to and from {name}`Tensor`, and how to store many small tensors in one tensor.

```lean -show
namespace SmallTensorsChapter
open SmallTensor Tensor
```

# The Type `R^⟦s⟧`
%%%
tag := "small-tensors-type"
%%%

`R^⟦m, n⟧` is notation for `SmallTensor R h(m, n)`, the counterpart of `R^[m, n]`. The shape is
part of the type, as for tensors:

```lean (name := typeCheck)
#check SmallTensor Float64 h(3, 3)
```
```leanOutput typeCheck
Float64^⟦3, 3⟧ : Type
```

The representation is chosen per scalar and per shape by the class {name}`SmallTensorOps`. At
`Float64` and `Float32`, vectors of length 1 to 16 and matrices up to 4×4 are generated structures
with one field per entry. Every other shape falls back to a packed buffer, with the same
operations. The scalars are `Float64`, `Float32`, `ℝ`, `ℚ`, `ℤ` and `AdaptiveFloat F`. Complex
scalars have no small tensors:

```lean +error (name := noComplex)
#synth SmallTensorOps Complex64 _
```
```leanOutput noComplex
failed to synthesize
  SmallTensorOps Complex64 ?m.1

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

Use a small tensor when the size is a small literal and the object is handled whole: one particle,
one element matrix, one quadrature point. Use `R^[n]` when the size is a run-time value or large.
Many small objects together form a tensor of small tensors
({ref "small-tensors-many"}[Many small tensors]).

# Building and Reading
%%%
tag := "small-tensors-building"
%%%

`⊞ i => body` builds a small tensor when the expected type is one. The binders follow the shape:
one `Fin n` binder for `R^⟦n⟧`, two for `R^⟦m, n⟧`.

```lean
def u : Float64^⟦3⟧ := ⊞ i => (i.val + 1).toFloat
def w : Float64^⟦3⟧ := ⊞ i => (2 * i.val).toFloat
def M : Float64^⟦3, 3⟧ := ⊞ i j =>
  if i = j then 2.0 else 1.0
```

Without that expected type the same `⊞` builds a `Tensor`. A body that does not use its binders
becomes {name}`SmallTensor.const`, and `0` is the zero tensor:

```lean (name := constCheck)
#check (⊞ _ => 2.0 : Float64^⟦3⟧)
```
```leanOutput constCheck
const 2.0 : Float64^⟦3⟧
```

There is no literal form. `⊞[1.0, 0, 2]` is always a `Tensor`:

```lean +error (name := noLiteral)
def v₀ : Float64^⟦3⟧ := ⊞[1.0, 0, 2]
```
```leanOutput noLiteral
Type mismatch
  ⊞[1.0, 0, 2]
has type
  Float^[3]
but is expected to have type
  Float64^⟦3⟧
```

The conversion of {ref "small-tensors-convert"}[Conversions] is the workaround:
`Tensor.toSmallTensor (⊞[1.0, 0, 2] : Float64^[3])`.

Entries are read as for tensors, with `Fin` or numeral indices, `x[i]` and `A[i, j]`. In the
compiled code a numeral index is one field read:

```lean (name := readEntries)
#eval (u[0], u[2], M[1, 1], M[1, 2])
```
```leanOutput readEntries
(1.000000, 3.000000, 2.000000, 1.000000)
```

`x.set i v` replaces one entry; its index is a multi-index such as `FinHTuple.ix2 1 0`.

A small tensor has no `ToString`. `#eval` falls back to the derived `Repr` of the generated
structure and shows its field names:

```lean (name := printRepr)
#eval u
```
```leanOutput printRepr
{ x0 := 1.000000, x1 := 2.000000, x2 := 3.000000 }
```

To print the entries as a tensor, convert with {name}`SmallTensor.toTensor`:

```lean (name := printTensor)
#eval (u.toTensor : Float64^[3])
```
```leanOutput printTensor
[1.000000,2.000000,3.000000]
```

# The Specification at ℝ
%%%
tag := "small-tensors-real"
%%%

`ℝ^⟦n⟧` is the model: the function `FinHTuple h(n) → ℝ`. Every operation of this chapter is
written once, generic in the scalar, and is stated at ℝ. The linear equivalences
{name}`SmallTensor.vecEquiv` and {name}`SmallTensor.matrixEquiv` send a small tensor to Mathlib's
`Fin n → ℝ` and `Matrix (Fin m) (Fin n) ℝ`, and the operations become Mathlib's there:

```lean
open SmallTensor.Lemmas in
example {m n : Nat} (A : ℝ^⟦m, n⟧) (v : ℝ^⟦n⟧) :
    vecEquiv (A.matVecMul v) =
      (matrixEquiv A).mulVec (vecEquiv v) :=
  matrixEquiv_mulVec A v

open SmallTensor.Lemmas in
example {n : Nat} (x y : ℝ^⟦n⟧) :
    x.dot y = vecEquiv x ⬝ᵥ vecEquiv y :=
  dot_eq_dotProduct x y

open SmallTensor.Lemmas in
example {n : Nat} (x : ℝ^⟦n⟧) :
    x.norm = ‖x.toEuclidean‖ :=
  norm_real x
```

The norm is stated through {name}`SmallTensor.toEuclidean`, because Mathlib's `‖·‖` on the bare
function type is the sup norm. The theorems live in the namespace `SmallTensor.Lemmas`, so `x.`
completion offers only the functions. {ref "reasoning-real"}[Reasoning at ℝ] does the same for
`R^[n]` with `toRn`.

# Arithmetic and Products
%%%
tag := "small-tensors-arithmetic"
%%%

`+`, `-`, unary `-` and `•` act entry by entry. The contractions are {name}`SmallTensor.dot`,
{name}`SmallTensor.norm`, {name}`SmallTensor.matVecMul`, {name}`SmallTensor.matMul`,
{name}`SmallTensor.transpose`, {name}`SmallTensor.trace`, {name}`SmallTensor.outer` and
{name}`SmallTensor.ddot`:

```lean (name := arith)
#eval ((u + 2.0 • w).dot u, u.norm, M.trace)
```
```leanOutput arith
(46.000000, 3.741657, 6.000000)
```

```lean (name := matVec)
#eval ((M.matVecMul u).toTensor : Float64^[3])
```
```leanOutput matVec
[7.000000,8.000000,9.000000]
```

The products are methods. The `*ᵥ` notation of tensors does not apply:

```lean +error (name := noVMul)
#check M *ᵥ u
```
```leanOutput noVMul
failed to synthesize instance of type class
  VMul (Float64^⟦3, 3⟧) (Float64^⟦3⟧) ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The sums are left-associated at every shape, `x.dot y = (x₀ y₀ + x₁ y₁) + x₂ y₂`, so the float
result does not depend on how the compiler unrolls them. `SmallTensor.min`, `SmallTensor.max`,
`SmallTensor.abs` and `SmallTensor.map` act entry by entry.

Small tensors have `Inner` and `RNorm` instances but no `Axpy`. They are therefore not states for
SciLean's generic solvers ({ref "generic-code-states"}[States]), which take an `R^[n]`.

Generic code takes the family of representations as a binder next to the scalar. The family is an
`outParam` of the scalar, so a call site never names it:

```lean
@[inline] def dist {R : Type}
    {Rs : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rs] [ROps R] {n : Nat}
    (a b : R^⟦n⟧) : R :=
  (a - b).norm
```
```lean (name := distEval)
#eval dist u w
```
```leanOutput distEval
1.414214
```

This `Rs` is not the storage `Rs` of {ref "generic-code-binder"}[the scalar binder]; code that
needs both gives them different names. The `@[inline]` matters in hot code: without it, the
specialization at `Float64` keeps `n` as a parameter and compiles the dimension-generic sum instead
of straight-line code.

# Determinant and Inverse
%%%
tag := "small-tensors-det"
%%%

{name}`SmallTensor.det` is the Laplace expansion along the first row, written once for every `n`
and every scalar. At a commutative ring it is Mathlib's determinant:

```lean
open SmallTensor.Lemmas in
example {n : Nat} (A : ℝ^⟦n, n⟧) :
    A.det = (matrixEquiv A).det :=
  det_eq_det A
```

There is no hand-written `det2` or `det3`. At `Float64` and sizes 1 to 4 the definition unrolls to
straight-line code with the operation counts of the closed forms: 2 products and 1 subtraction at
2×2, 9 products and 5 additions or subtractions at 3×3. From 5×5 on it runs the recursion, which
costs about `n!` products. It is meant for small matrices; a linear system of any size goes to
SciLean's LU ({ref "linear-algebra"}[Linear algebra]).

```lean (name := detEval)
#eval (M.det,
  (⊞ i j => if i = j then 2.0 else 1.0 :
    Float64^⟦5, 5⟧).det)
```
```leanOutput detEval
(4.000000, 6.000000)
```

At `ℚ` the same code runs exactly, which makes it a reference value for tests:

```lean (name := detRat)
#eval (⊞ i j => (i.val * i.val + 3 * j.val +
    i.val * j.val * j.val +
    if i.val == j.val then 7 else 0 : ℚ) :
  ℚ^⟦5, 5⟧).det
```
```leanOutput detRat
215747
```

{name}`SmallTensor.inv` is the adjugate times `1 / det A`, with the same unrolled cofactors. At ℝ
it is Mathlib's `A⁻¹` with no hypothesis, since both send a singular matrix to `0`:

```lean
open SmallTensor.Lemmas in
example {n : Nat} (A : ℝ^⟦n, n⟧) :
    matrixEquiv A.inv = (matrixEquiv A)⁻¹ :=
  matrixEquiv_inv A
```

```lean (name := invEval)
#eval ((M.inv.matMul M).toTensor : Float64^[3, 3])
```
```leanOutput invEval
[1.000000,0.000000,0.000000]
[0.000000,1.000000,0.000000]
[0.000000,0.000000,1.000000]
```

At `Float64` a singular matrix gives infinite or `NaN` entries: `inv` does not test `det A`.
{name}`SmallTensor.perm` is the permanent, the same recursion with every sign `+`.

## Exact Signs

Geometric predicates such as the orientation of three points need the sign of a determinant of
float entries, and the float determinant can get it wrong. Three points almost on the line
`y = x`, as the rows `(x, y, 1)` of a matrix:

```lean
def orient (a b c : Float64^⟦2⟧) : Float64^⟦3, 3⟧ :=
  ⊞ i j =>
    let p :=
      if i.val = 0 then a else if i.val = 1 then b else c
    if h : j.val < 2 then p[j.val] else 1

def ε : Float64 := 2.220446049250313e-16

def O : Float64^⟦3, 3⟧ :=
  orient (⊞ i => if i.val = 0 then 0.5 + ε else 0.5)
    (⊞ _ => 12.0) (⊞ _ => 24.0)
```
```lean (name := orientFloat)
#eval O.det
```
```leanOutput orientFloat
-0.000000
```

The float result says the points are collinear. `AdaptiveFloat Float64` holds an exact sum of
floats ({ref "finite-precision"}[Finite precision]). The same `det` at that scalar is exact, so its
sign is the sign of the real determinant ({name}`AdaptiveFloat.Lemmas.sign_det`):

```lean (name := orientExact)
#eval (O.map AdaptiveFloat.ofFloat).det.sign
```
```leanOutput orientExact
SignType.neg
```

```lean (name := orientValue)
#eval (O.map AdaptiveFloat.ofFloat).det.evalRat
```
```leanOutput orientValue
-3 / 1125899906842624
```

The exact value is `-3 · 2⁻⁵⁰`. An exact determinant allocates and is much slower than the float
one; it is the fallback of a filter, not the default.

# The Cross Product
%%%
tag := "small-tensors-cross"
%%%

{name}`SmallTensor.cross₃` is the cross product of two 3-vectors. At a commutative ring it is
Mathlib's `⨯₃`:

```lean
open scoped Matrix in
open SmallTensor.Lemmas in
example (a b : ℝ^⟦3⟧) :
    vecEquiv (cross₃ a b) =
      vecEquiv a ⨯₃ vecEquiv b :=
  vecEquiv_cross₃ a b
```

```lean (name := crossEval)
#eval ((cross₃ u w).toTensor : Float64^[3])
```
```leanOutput crossEval
[2.000000,-4.000000,2.000000]
```

It is not a hand-written formula. {name}`SmallTensor.cross` takes `n` vectors in dimension `n + 1`,
the rows of `A : R^⟦n, n + 1⟧`, and returns the vector of signed cofactors. For every `w`,
`(cross A).dot w` is the determinant of `A` with `w` appended as the last row, so the result is
orthogonal to every row:

```lean
open SmallTensor.Lemmas in
example {n : Nat} (A : ℝ^⟦n, n + 1⟧)
    (w : ℝ^⟦n + 1⟧) :
    (cross A).dot w = (snocRow A w).det :=
  dot_cross A w

open SmallTensor.Lemmas in
example {n : Nat} (A : ℝ^⟦n, n + 1⟧) (i : Fin n) :
    (cross A).dot (row A i) = 0 :=
  dot_cross_row A i
```

`cross₃ a b` is `cross` of the 2×3 matrix with rows `a` and `b`. At `n = 1` the cross product of
one vector in the plane is its normal:

```lean (name := cross2)
#eval ((cross (⊞ _ j => (j.val + 1).toFloat :
    Float64^⟦1, 2⟧)).toTensor : Float64^[2])
```
```leanOutput cross2
[-2.000000,1.000000]
```

At `Float64`, `cross₃` compiles to 6 products, 3 subtractions and one constructor.

# Conversions
%%%
tag := "small-tensors-convert"
%%%

{name}`SmallTensor.toTensor` and {name}`Tensor.toSmallTensor` copy the entries between the two
types. The index type of the tensor comes from the expected type or from the argument:

```lean (name := toSmall)
#eval (Tensor.toSmallTensor
    (⊞[[1.0, 2], [3, 4]] : Float64^[2, 2]) :
  Float64^⟦2, 2⟧).det
```
```leanOutput toSmall
-2.000000
```

They are inverse to each other, for every scalar:

```lean
example (x : Float64^⟦3, 3⟧) :
    Tensor.toSmallTensor
      (x.toTensor : Float64^[3, 3]) = x := by
  simp
```

# Many Small Tensors
%%%
tag := "small-tensors-many"
%%%

A tensor of small tensors, `Float64^⟦3⟧^[n]`, stores `n` points as `3 n` doubles in one buffer,
row-major, exactly like `Float64^[3]^[n]`. {name}`Tensor.toSmallTensors` and
{name}`Tensor.toTensors` switch between the two without copying: the result shares the buffer.
Data that arrives as an `n × 3` matrix is first curried ({ref "index-types-reshape"}[Reshaping]):

```lean
def P : Float64^[4, 3] :=
  ⊞ i j => (3 * i.val + j.val).toFloat

def pts : Float64^⟦3⟧^[4] := P.curry.toSmallTensors
```
```lean (name := ptsRead)
#eval (pts[1][2], pts[3].norm)
```
```leanOutput ptsRead
(5.000000, 17.378147)
```

A tensor of small tensors has no `ToString` either. Convert back to print it:

```lean (name := ptsPrint)
#eval (pts.toTensors : Float64^[3]^[4])
```
```leanOutput ptsPrint
[[0.000000,1.000000,2.000000],[3.000000,4.000000,5.000000],[6.000000,7.000000,8.000000],[9.000000,10.000000,11.000000]]
```

An operation on every object is a `⊞` over the outer index whose body is small-tensor code. At a
literal inner shape that body is straight-line code, and each result is written into the buffer
of the new tensor. A rotation by a quarter turn about the `z` axis, applied to every point:

```lean
def Q : Float64^⟦3, 3⟧ := ⊞ i j =>
  match i.val, j.val with
  | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0

def rotateAll {n : Nat} (R : Float64^⟦3, 3⟧)
    (xs : Float64^⟦3⟧^[n]) : Float64^⟦3⟧^[n] :=
  ⊞ i => R.matVecMul xs[i]
```
```lean (name := rotateEval)
#eval ((rotateAll Q pts).toTensors : Float64^[3]^[4])
```
```leanOutput rotateEval
[[-1.000000,0.000000,2.000000],[-4.000000,3.000000,5.000000],[-7.000000,6.000000,8.000000],[-10.000000,9.000000,11.000000]]
```

Entry-wise `+` and `-` of two tensors of small tensors work as for any tensor, and so do `map`,
`zipWith`, `mapSum` and `mapMax` of {ref "arithmetic"}[Arithmetic and reductions]. The function of a map
returns a small tensor, that of a reduction a scalar. Each is one kernel over the objects. The same
rotation as a map, and the sum of the squared lengths:

```lean
def rotateMap {n : Nat} (R : Float64^⟦3, 3⟧)
    (xs : Float64^⟦3⟧^[n]) : Float64^⟦3⟧^[n] :=
  xs.map fun x => R.matVecMul x
```
```lean (name := mapSmall)
#eval ((rotateMap Q pts).toTensors : Float64^[3]^[4])
```
```leanOutput mapSmall
[[-1.000000,0.000000,2.000000],[-4.000000,3.000000,5.000000],[-7.000000,6.000000,8.000000],[-10.000000,9.000000,11.000000]]
```
```lean (name := mapSumSmall)
#eval pts.mapSum fun p => p.dot p
```
```leanOutput mapSumSmall
506.000000
```

`sum` takes tensors of scalars only:

```lean +error (name := noSum)
#eval pts.sum
```
```leanOutput noSum
Application type mismatch: The argument
  pts
has type
  @Tensor (Float64^⟦3⟧) (Fin 4) (Buffer Float64) Float64 h(3).numel 4 instHasDefaultFlatRepr instArrayTypeBuffer
    instHasFlatRepr IndexType.instFin
but is expected to have type
  @Tensor ?m.1 ?m.2 ?m.3 ?m.1 1 ?m.5 ?m.7 ?m.6 HasFlatRepr.instOfNatNat ?m.8
in the application
  pts.sum
```

A sum over the objects is a fold with a small-tensor accumulator. When the accumulator is not
shared it is updated in place:

```lean
def centroid {n : Nat} (xs : Float64^⟦3⟧^[n + 1]) :
    Float64^⟦3⟧ :=
  (1.0 / (n + 1).toFloat) •
    Fin.foldl (n + 1) (fun acc i => acc + xs[i]) 0
```
```lean (name := centroidEval)
#eval ((centroid pts).toTensor : Float64^[3])
```
```leanOutput centroidEval
[4.500000,5.500000,6.500000]
```

The same `n` points as a `Float64^[n, 3]` matrix fit the tensor kernels: `P + P`, `c • P` and
`P *ᵥ x` are each one kernel call. A per-point operation that mixes the coordinates (a cross
product, a 3×3 product per point, a determinant) has no whole-tensor operation there. Over a
tensor of small tensors it is a `map`, or a {name}`Tensor.ofFnK` ({ref "performance-maps"}[Performance])
where the result is of another type. The rule: the large, run-time dimension is a `Tensor` index,
the small fixed one a `SmallTensor` shape. Block sparse matrices take this form too: their blocks
are small matrices, and the block products are in {ref "indirect-sparse"}[Gather, scatter and
sparse].

```lean -show
end SmallTensorsChapter
```
