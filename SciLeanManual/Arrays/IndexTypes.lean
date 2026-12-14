import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Index Types and Shapes" =>
%%%
tag := "index-types"
%%%

The `I` in `X^[I]` is a type, not a list of sizes. Any type with a numbering `0, …, n - 1` of its
elements can index a tensor, and the numbering says where each entry sits in storage. `Fin n` and
products of `Fin`s give the usual dense arrays. Other index types give other storage: a triangle,
an integer range with ghost cells, a disjoint union of blocks.

This chapter covers the class behind this, the shapes it produces, the integer indices for stencil
code, reshaping, the dimension arithmetic that types force on tensor code, and arrays whose shape is
known only at run time.

```lean -show
namespace IndexTypesChapter
```

# The Class `IndexType`
%%%
tag := "index-types-class"
%%%

{name}`IndexType` `I n` says that `I` is in bijection with `Fin n`, through `toFin` and `fromFin`.
The size `n` is an `outParam`: the type determines it.

```lean (name := classCheck)
#check IndexType
```
```leanOutput classCheck
NumLean.IndexType.{u_1} (I : Type u_1) (n : outParam ℕ) : Type u_1
```

A `Tensor X I` with `[IndexType I n]` stores `n` entries, entry `i` at position `toFin i`. The
library has instances for `Fin n`, `Unit`, `Bool`, products `I × J` and sums `I ⊕ J`. Products are
numbered row by row, so `(i, j) : Fin 2 × Fin 3` sits at `3 * i + j`:

```lean (name := prodToFin)
#eval (toFin ((1, 2) : Fin 2 × Fin 3))
```
```leanOutput prodToFin
5
```

```lean (name := prodFromFin)
#eval (fromFin (5 : Fin 6) : Fin 2 × Fin 3)
```
```leanOutput prodFromFin
(1, 2)
```

A sum numbers the left summand first. A `Float64^[Fin 2 ⊕ Fin 3]` is one buffer of five doubles,
read as a block of two followed by a block of three:

```lean (name := sumToFin)
#eval (toFin (.inr 0 : Fin 2 ⊕ Fin 3))
```
```leanOutput sumToFin
2
```

Any type can be made an index type by an instance. The instance must give `toFin`, `fromFin` and
the two inverse laws. `IndexType.ofEquiv` transports an instance along an equivalence.

# Products and Hierarchical Shapes
%%%
tag := "index-types-products"
%%%

`Float64^[2, 3, 4]` is `Tensor Float64 (Fin 2 × Fin 3 × Fin 4)`. The product nests to the right,
and `x[i, j, k]` reads the entry `(i, (j, k))`:

```lean
def C : Float64^[2, 3, 4] :=
  ⊞ (i : Fin 2) (j : Fin 3) (k : Fin 4) =>
    (100 * i.val + 10 * j.val + k.val).toFloat
```
```lean (name := rank3)
#eval (C.shape, C[1, 2, 3])
```
```leanOutput rank3
(h(2,3,4), 123.000000)
```

Inner brackets group axes. `X^[[I, J], K]` is `Tensor X ((I × J) × K)`: a matrix whose rows are
indexed by pairs. The storage is the same row-major buffer as `X^[I, J, K]`; only the grouping of the
index differs. The shape shows the grouping:

```lean
def H : Float64^[[2, 3], 4] :=
  ⊞ (ij : Fin 2 × Fin 3) (k : Fin 4) =>
    (100 * ij.1.val + 10 * ij.2.val + k.val).toFloat
```
```lean (name := hierShape)
#eval (H.shape, H[(1, 2), 3])
```
```leanOutput hierShape
(h((2,3),4), 123.000000)
```

A grouped index is the natural type for a matrix acting on a multi-index space. A linear map on
`Float64^[2, 3]` is a `Float64^[[2, 3], [2, 3]]`, and it needs no flattening to `6 × 6`.

# Triangular Matrices
%%%
tag := "index-types-triangular"
%%%

An upper triangular matrix $`U \in \mathbb{R}^{n \times n}` has $`U_{ij} = 0` for $`i > j`. Only the
$`n(n+1)/2` entries with $`i \le j` carry information. In NumLean this is a choice of index type:
`Float64^[UpperTriangularIndex n]` stores exactly those entries, in one packed buffer, with no
zeros and no padding.

{name}`TriangularIndex` `n k part order` is the structure of a row `i : Fin n`, a column `j : Fin n`,
and a proof that `(i, j)` lies in the triangle. The defaults are `k = 0` (the diagonal included),
`part = .upper`, and `order = .rowMajor`. The abbreviations are `UpperTriangularIndex n`,
`LowerTriangularIndex n`, `StrictUpperTriangularIndex n` and `StrictLowerTriangularIndex n`.

## Construction and Reading

A triangular tensor is built with {name}`Tensor.ofFn` from a function of the index. The function
sees `x.i` and `x.j`, and it is called only on the triangle:

```lean
def U : Float64^[UpperTriangularIndex 4] :=
  Tensor.ofFn fun x => (10 * x.i.val + x.j.val).toFloat
```

`U[(i, j)]` reads the entry `(i, j)` from a raw pair of naturals. The bound now includes the
triangle condition:

```lean (name := triRead)
#eval U[(1, 3)]
```
```leanOutput triRead
13.000000
```

```lean +error (name := triReadBelow)
#eval U[(3, 1)]
```
```leanOutput triReadBelow
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ (3, 1).1 < 4 ∧ (3, 1).2 < 4 ∧ TriangularIndex.Part.upper.Holds 0 (3, 1).1 (3, 1).2
```

A read below the diagonal is a type error, not a silent zero.

## Storage

The index type has `TriangularIndex.size n k` elements. For `n = 4` that is 10, not 16:

```lean (name := triInst)
#check (inferInstance :
  IndexType (UpperTriangularIndex 4) 10)
```
```leanOutput triInst
inferInstance : IndexType (UpperTriangularIndex 4) 10
```

```lean (name := triStorage)
#eval U.toArray
```
```leanOutput triStorage
#[0.000000, 1.000000, 2.000000, 3.000000, 11.000000, 12.000000, 13.000000, 22.000000, 23.000000, 33.000000]
```

The buffer holds the rows of the triangle one after another: `0 1 2 3`, then `11 12 13`, `22 23`,
`33`. For `n = 1000` the triangle stores half of the square:

```lean (name := triBig)
#eval (TriangularIndex.size 1000, 1000 * 1000)
```
```leanOutput triBig
(500500, 1000000)
```

The size formula is a theorem, for every `n`:

```lean
example (n : Nat) :
    TriangularIndex.size n = n * (n + 1) / 2 :=
  TriangularIndex.Lemmas.size_zero n
```

A read computes the flat position from `(i, j)` with one closed formula, in machine words, with no
branch and no search. The position of an index is `toFin`; `fromFin` inverts it with one integer
square root.

## Order, Part and Diagonals

The fourth parameter chooses the numbering. `.colMajor` stores the triangle column by column, which
is LAPACK's packed upper storage (`UPLO = 'U'`):

```lean
def Uc : Float64^[TriangularIndex 4 0 .upper .colMajor] :=
  Tensor.ofFn fun x => (10 * x.i.val + x.j.val).toFloat
```
```lean (name := triCol)
#eval Uc.toArray
```
```leanOutput triCol
#[0.000000, 1.000000, 11.000000, 2.000000, 12.000000, 22.000000, 3.000000, 13.000000, 23.000000, 33.000000]
```

`k` leaves out diagonals. The strict lower triangle of a `4 × 4` matrix has six entries:

```lean
def L : Float64^[StrictLowerTriangularIndex 4] :=
  Tensor.ofFn fun x => (10 * x.i.val + x.j.val).toFloat
```
```lean (name := triLower)
#eval L.toArray
```
```leanOutput triLower
#[10.000000, 20.000000, 21.000000, 30.000000, 31.000000, 32.000000]
```

`TriangularIndex.transpose` maps `(i, j)` to `(j, i)` in the other part and the other order, at
the same flat position. A row-major upper triangle and a column-major lower triangle therefore
share one buffer layout. {name}`UpperHessenbergIndex` `n` is the same idea for the
`(n + 1) × n` Hessenberg matrix of `n` Arnoldi steps, stored column by column.

## Using a Triangle

The storage is an ordinary buffer, so the zero-copy {name}`Tensor.reindex` reads ten numbers as a
triangle:

```lean
def flat : Float64^[10] := ⊞ i => i.val.toFloat
```
```lean (name := triReindex)
#eval (flat.reindex (J := UpperTriangularIndex 4))[(2, 3)]
```
```leanOutput triReindex
8.000000
```

The full square is one `⊞`. Below the diagonal the branch gives zero, and on the triangle the
proof `h` makes the index:

```lean
def dense {n : Nat} (U : Float64^[UpperTriangularIndex n]) :
    Float64^[n, n] :=
  ⊞ (i j : Fin n) =>
    if h : i ≤ j then
      U[(⟨i, j, h⟩ : UpperTriangularIndex n)]
    else 0
```
```lean (name := triDense)
#eval dense U
```
```leanOutput triDense
[0.000000,1.000000,2.000000,3.000000]
[0.000000,11.000000,12.000000,13.000000]
[0.000000,0.000000,22.000000,23.000000]
[0.000000,0.000000,0.000000,33.000000]
```

Back substitution solves $`U x = b` from the last row up,
$`x_i = (b_i - \sum_{j > i} U_{ij} x_j) / U_{ii}`. It reads only the triangle, so it runs on the
packed tensor directly. The bounds come from the loop ranges and one branch:

```lean
def backSubst {n : Nat}
    (U : Float64^[UpperTriangularIndex n])
    (b : Float64^[n]) : Float64^[n] := Id.run do
  let mut x := b
  for k in [0:n] do
    let i := n - 1 - k
    if hi : i < n then
      let mut s := b[i]
      for j in [i + 1:n] do
        if hj : j < n ∧ i ≤ j then
          s := s - U[(i, j)] * x[j]
      x[i] := s / U[(i, i)]
  return x
```

```lean
def U₂ : Float64^[UpperTriangularIndex 3] :=
  Tensor.ofFn fun x => if x.i = x.j then 2.0 else 1.0
```
```lean (name := triSolve)
#eval backSubst U₂ ⊞[4.0, 3, 2]
```
```leanOutput triSolve
[1.000000,1.000000,1.000000]
```

The check: with $`U_{ii} = 2` and $`U_{ij} = 1` above the diagonal, $`x = (1, 1, 1)` gives
$`Ux = (4, 3, 2)`.

NumLean has no triangular solver, triangular product or Cholesky factor on this type yet. The loop
above is the workaround.

## Printing

A triangular tensor has no `ToString`. Printing needs a rectangular shape (the class
`TensorIndexType`), and a triangle has none:

```lean +error (name := triPrint)
#eval U
```
```leanOutput triPrint
Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
  Float64^[UpperTriangularIndex 4]
```

Print `U.toArray` or `dense U` instead. Tensors over `Bool` and sum types have no `ToString`
either.

# Integer Indices
%%%
tag := "index-types-integer"
%%%

{ref "tensors-reading"}[Reading entries] covered `Nat` indices. A `Fin n` tensor also accepts
`Int`, `Int64`, `Int32` and `USize` indices. The bound is a hypothesis on the integer value, found
by `get_elem_tactic`:

```lean
def readAt {n : Nat} (x : Float64^[n]) (i : Int64)
    (h₀ : 0 ≤ i.toInt) (h₁ : i.toInt < n) : Float64 :=
  x[i]
```

## Ranges That Do Not Start at Zero

{name}`Idx` `lo hi` is the type of integers `i` with `lo ≤ i < hi`. A tensor over
`Idx (-1) (n + 1)` has entries `u[-1], …, u[n]`: a grid of `n` points with one ghost cell on each
side. The index arithmetic of a stencil is then written as in the textbook.

The second difference on the interior points is
$`(\Delta u)_i = u_{i-1} - 2 u_i + u_{i+1}` for $`i = 0, …, n - 1`:

```lean
def secondDiff {n : Nat} (u : Float64^[Idx (-1) (n + 1)]) :
    Float64^[Idx 0 n] :=
  ⊞ i => u[i - 1] - 2 * u[i] + u[i + 1]
```

`i - 1` and `i + 1` are raw `Int`s. Their bounds, `-1 ≤ i - 1` and `i + 1 < n + 1`, are proved by
the tactic `idx_bounds` from `0 ≤ i < n`, with no proof in the body. On $`u_i = i^2` the result is
$`2` everywhere:

```lean
def sq : Float64^[Idx (-1) 5] :=
  ⊞ i => (i.val * i.val).toNat.toFloat
```
```lean (name := stencilEval)
#eval (sq, secondDiff (n := 4) sq)
```
```leanOutput stencilEval
([1.000000,0.000000,1.000000,4.000000,9.000000,16.000000], [2.000000,2.000000,2.000000,2.000000])
```

A stencil that reaches past the ghost cells is rejected, with the bound in the goal:

```lean +error (name := stencilBad)
def reachTooFar {n : Nat} (u : Float64^[Idx (-1) (n + 1)]) :
    Float64^[Idx 0 n] :=
  ⊞ i => u[i + 2]
```
```leanOutput stencilBad
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
n : ℕ
u : Float64^[Idx (-1) (↑n + 1)]
i : Idx 0 ↑n
⊢ -1 ≤ i + 2 ∧ i + 2 < ↑n + 1
```

There is no numeral instance for `Idx`. A literal index is a raw integer (`u[-1]`), or
`Idx.ofInt 3` with the bound checked when the file is checked.

## Machine-Word Indices

A read of an `Idx` tensor computes its offset in `Int`. For hot loops, `Idx64 lo hi` is an `Int64`
known to lie in `[lo, hi)`. It is an index *into* tensors, not an index type: there is no
`Float64^[Idx64 0 n]`. The overflow bound is a hypothesis of the signature, never part of the type:

```lean
def readReversed {n : Nat} (x : Float64^[n]) (i : Idx64 0 n)
    (hn : n < 2 ^ 63) : Float64 :=
  x[n.toInt64 - 1 - i]
```

`idx_bounds` proves `0 ≤ n - 1 - i < n` here, including that the `Int64` subtraction does not wrap.

# Reshaping and Reindexing
%%%
tag := "index-types-reshape"
%%%

{name}`Tensor.reshape` reads the same buffer under the index type of a new shape. It copies
nothing. The new shape is written `h(…)`, and the sizes must agree:

```lean
def v : Float64^[6] := ⊞ i => i.val.toFloat
```
```lean (name := reshapeOk)
#eval v.reshape h(2, 3)
```
```leanOutput reshapeOk
[0.000000,1.000000,2.000000]
[3.000000,4.000000,5.000000]
```

```lean +error (name := reshapeBad)
#eval v.reshape h(4, 2)
```
```leanOutput reshapeBad
could not synthesize default value for parameter 'matching_size' using tactics
```

The size equation is an auto-parameter, proved by `simp`, `decide` or `ring`. With symbolic sizes it
is a goal like any other, see {ref "index-types-dimensions"}[Dimension arithmetic].

{name}`Tensor.reindex` does the same with a target index type given directly, any type of the same
size: a triangle, as above, or a product of other grouping. {name}`Tensor.curry` reads `X^[I, J]` as
a tensor of rows `(X^[J])^[I]`, and {name}`Tensor.uncurry` goes back. Both are free:

```lean (name := curryRow)
#eval (v.reshape h(2, 3)).curry[1]
```
```leanOutput curryRow
[3.000000,4.000000,5.000000]
```

{name}`Tensor.transpose` is not free. It copies, by one strided gather:

```lean (name := transposeEval)
#eval (v.reshape h(2, 3)).transpose
```
```leanOutput transposeEval
[0.000000,3.000000]
[1.000000,4.000000]
[2.000000,5.000000]
```

The matrix products that need a transposed operand read it in place, without this copy; see
{ref "arithmetic"}[Arithmetic and reductions].

# Dimension Arithmetic
%%%
tag := "index-types-dimensions"
%%%

Sizes in types are `Nat` terms, and two tensor types are equal only when Lean sees their sizes as
equal by unfolding. `m + n` and `n + m` are equal numbers but different types. This section lists the
cases that come up in tensor code and their fixes.

## Sums in the Other Order

{name}`Tensor.append` of `x : Float64^[m]` and `y : Float64^[n]` has type `Float64^[m + n]`. A
signature that says `n + m` does not accept it:

```lean +error (name := appendComm)
def joinBad {m n : Nat}
    (x : Float64^[m]) (y : Float64^[n]) :
    Float64^[n + m] :=
  x.append y
```
```leanOutput appendComm
Type mismatch
  x.append y
has type
  Float64^[m + n]
but is expected to have type
  Float64^[n + m]
```

`reindex` moves a tensor to an index type of provably equal size. Its default tactic proves
`m + n = n + m` by `ring`:

```lean
def join {m n : Nat}
    (x : Float64^[m]) (y : Float64^[n]) :
    Float64^[n + m] :=
  (x.append y).reindex
```

## Division

`n / 2` rounds down, so `n / 2 * 2 = n` holds only for even `n`. Splitting a vector into pairs
fails for a general `n`:

```lean +error (name := halvesBad)
def pairsBad {n : Nat} (x : Float64^[n]) :=
  x.reshape h(n / 2, 2)
```
```leanOutput halvesBad
unsolved goals
n : ℕ
x : Float64^[n]
⊢ n = n / 2 * 2
```

The fix is to state the evenness in the type. Take the length as `2 * k`, and the reshape proves
itself:

```lean
def pairs {k : Nat} (x : Float64^[2 * k]) :
    Float64^[k, 2] :=
  x.reshape h(k, 2)
```

The same rule applies to subtraction: write the larger size as `n + 1` in the signature, not the
smaller one as `n - 1`.

## `Fin` Arithmetic Wraps

`i + 1` on `Fin n` is addition modulo `n`. For a variable `n` the numeral `1 : Fin n` does not even
exist, since `n` may be zero:

```lean +error (name := finShiftBad)
def shiftBad {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  ⊞ i => x[i + 1]
```
```leanOutput finShiftBad
failed to synthesize instance of type class
  OfNat (Fin n) 1
numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
  Fin n
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

Adding `[NeZero n]` makes it compile, and the result is then periodic. The last entry reads `x[0]`:

```lean
def shiftWrap {n : Nat} [NeZero n] (x : Float64^[n]) :
    Float64^[n] :=
  ⊞ i => x[i + 1]
```
```lean (name := finShiftWrap)
#eval shiftWrap (⊞[1.0, 2, 3, 4] : Float64^[4])
```
```leanOutput finShiftWrap
[2.000000,3.000000,4.000000,1.000000]
```

This is right for a periodic grid and wrong for every other one. For a non-periodic shift, compute
in `Nat` (or `Int`) and handle the end by a branch:

```lean
def shift {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  ⊞ i => if h : i.val + 1 < n then x[i.val + 1] else 0
```
```lean (name := finShiftOk)
#eval shift (⊞[1.0, 2, 3, 4] : Float64^[4])
```
```leanOutput finShiftOk
[2.000000,3.000000,4.000000,0.000000]
```

When the output is one shorter than the input, the typed maps `Fin.succ` and `Fin.castSucc` from
`Fin n` into `Fin (n + 1)` need neither a branch nor a proof. The forward difference is:

```lean
def forwardDiff {n : Nat} (x : Float64^[n + 1]) :
    Float64^[n] :=
  ⊞ i => x[i.succ] - x[i.castSucc]
```
```lean (name := forwardDiffEval)
#eval forwardDiff (⊞[1.0, 4, 9, 16] : Float64^[4])
```
```leanOutput forwardDiffEval
[3.000000,5.000000,7.000000]
```

For stencils with ghost cells, `Idx` (above) is the cleaner fix.

# Runtime Shapes
%%%
tag := "index-types-ndarray"
%%%

Data read from a file or produced by foreign code has a shape known only at run time.
{name}`Tensor.NDArray` `X` stores a rank, a shape and a packed buffer, and checks the buffer against
the shape on construction. `toNDArray` forgets the static index type:

```lean
def A : Float64^[2, 3] := v.reshape h(2, 3)
```
```lean (name := ndShape)
#eval A.toNDArray.shape
```
```leanOutput ndShape
h(2,3)
```

`toTensor?` returns to a static type, after checking the rank and the shape. A wrong shape gives
`none`, even when the number of entries matches:

```lean (name := ndBack)
#eval (A.toNDArray.toTensor? (I := Fin 3 × Fin 2)).isSome
```
```leanOutput ndBack
false
```

```lean (name := ndBackOk)
#eval A.toNDArray.toTensor? (I := Fin 2 × Fin 3)
```
```leanOutput ndBackOk
(some [0.000000,1.000000,2.000000]
[3.000000,4.000000,5.000000])
```

An `NDArray` grows along its leading axis with `push` and `append`, through the buffer's own growth.
Everything else is done on the static `Tensor` after `toTensor?`.

```lean -show
end IndexTypesChapter
```
