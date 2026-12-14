import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Gather, Scatter and Sparse" =>
%%%
tag := "indirect-sparse"
%%%

A layout reaches the entries of a tensor by offsets and strides. Some access patterns have no
such formula: a permutation, the neighbours of a mesh node, the column indices of a sparse row.
NumLean reads and writes tensors through index tables for these. This chapter covers the tables,
the gather and the scatter-add through them, ragged tensors (rows of different lengths), and the
sparse formats built on top: COO tensors and CSR/CSC matrices.

```lean -show
namespace IndirectSparseChapter
open Tensor
```

# Index Tables
%%%
tag := "indirect-sparse-tables"
%%%

{name}`IndexArray` `n` is an array of `n` natural numbers. It is the one index storage of the
library: every table of this chapter is one. Its words are 32-bit, 64-bit or `Nat`s, chosen from
a bound on the entries. The choice is invisible in the logic: two arrays with the same entries are
equal, and statements speak of entries `x[i] : Nat`.

{name}`Tensor.LookupMap` `m n` is an `IndexArray m` whose entries are all below `n`, with the proof
of that bound. It is a function `Fin m → Fin n` stored as a table. `LookupMap.ofFn` builds one
from a function; `![…]` gives the function for a literal table:

```lean
def p : LookupMap 3 5 := LookupMap.ofFn ![4, 1, 3]
```
```lean (name := lookupGet)
#eval (p.get 0, p.table.toList)
```
```leanOutput lookupGet
(4, [4, 1, 3])
```

A table that comes from outside is checked by {name}`Tensor.LookupMap.mk?`. It runs one compiled
pass over the entries and returns `none` when an entry is out of range:

```lean (name := lookupMk)
#eval
  ((LookupMap.mk? 5 (IndexArray.ofArray #[4, 1, 3])
      : Option (LookupMap 3 5)).isSome,
   (LookupMap.mk? 5 (IndexArray.ofArray #[4, 1, 7])
      : Option (LookupMap 3 5)).isSome)
```
```leanOutput lookupMk
(true, false)
```

`decide` cannot prove the bound of a literal `IndexArray.ofArray`: the check is compiled code that
the kernel does not unfold. Use `ofFn` for literal tables and `mk?` for run-time data.

Print an `IndexArray` with `.toList`. `#eval` of an `IndexArray` itself does not finish: it runs
out of heartbeats while elaborating.

{name}`Tensor.LookupMap.comp` composes two maps, `i ↦ outer (inner i)`, in one kernel call:

```lean (name := lookupComp)
#eval (p.comp (LookupMap.ofFn ![2, 2, 0])).table.toList
```
```leanOutput lookupComp
[3, 3, 4]
```

# Gather
%%%
tag := "indirect-sparse-gather"
%%%

At `ℝ`, the gather of `x` through `p` is `x ∘ p`. Entry `i` is `x[p i]`
({name}`Tensor.Lemmas.getElem_gather`):

```lean
example {m n : Nat} (x : ℝ^[n]) (p : LookupMap m n)
    (i : Fin m) :
    (x.gather p)[i] = x[p.get i] := by
  simp
```

The program allocates the result and copies the selected entries, with one kernel call for the
whole table:

```lean
def x : Float64^[5] := ⊞[10.0, 20, 30, 40, 50]
```
```lean (name := gatherEval)
#eval x.gather p
```
```leanOutput gatherEval
[50.000000,20.000000,40.000000]
```

The gather takes a vector and returns a vector, `X^[n] → X^[m]`. A gather into a multi-index shape
is followed by a {ref "index-types-reshape"}[reshape].

# Scatter-Add
%%%
tag := "indirect-sparse-scatter"
%%%

{name}`Tensor.scatterAdd` is the transpose of the gather. `dst.scatterAdd p src` adds `src[k]` to
`dst` at the position `p k`, for every `k`. A position that `p` repeats receives the sum of all its
entries. At `ℝ` ({name}`Tensor.Lemmas.getElem_scatterAdd`):

```lean
example {m n : Nat} (dst : ℝ^[n]) (p : LookupMap m n)
    (src : ℝ^[m]) (i : Fin n) :
    (dst.scatterAdd p src)[i] =
      dst[i] + ∑ k : Fin m with p.get k = i, src[k] :=
  Tensor.Lemmas.getElem_scatterAdd dst p src i
```

`simp` does not prove this one; cite the lemma.

Here position `0` is hit three times and position `1` never:

```lean
def q : LookupMap 4 3 := LookupMap.ofFn ![0, 2, 0, 0]
```
```lean (name := scatterEval)
#eval (0 : Float64^[3]).scatterAdd q ⊞[1.0, 2, 3, 4]
```
```leanOutput scatterEval
[8.000000,0.000000,2.000000]
```

The program adds in table order, `k = 0, 1, …, m - 1`, with the accumulator on the left. This
order is part of the definition, so the float result is determined: the same inputs give the same
bits on every run. It is not the exact sum. Three entries sent to one position, in two orders:

```lean (name := scatterOrder)
#eval
  let r := LookupMap.ofFn ![0, 0, 0]
  ((0 : Float64^[1]).scatterAdd r ⊞[1e16, 1.0, -1e16],
   (0 : Float64^[1]).scatterAdd r ⊞[1e16, -1e16, 1.0])
```
```leanOutput scatterOrder
([0.000000], [1.000000])
```

In the first order `1e16 + 1` rounds to `1e16`. The exact sum at `ℝ` is `1` in both. The theorem
above holds at `ℝ`, or at any commutative monoid. NumLean states the table order in the docstring
of `scatterAdd` but has no tier-1 theorem for it; the ordered forms exist for the segmented
operations below.

The update is in place when `dst` is unshared ({ref "views-in-place"}[When an update is in
place]). There is no overwriting scatter (`dst[p k] := src[k]`) on tensors. A loop does it:

```lean
def scatterSet {m n : Nat} (dst : Float64^[n])
    (p : LookupMap m n) (src : Float64^[m]) :
    Float64^[n] := Id.run do
  let mut y := dst
  for k in List.finRange m do
    y := y.set (p.get k) src[k]
  return y
```
```lean (name := scatterSetEval)
#eval scatterSet (0 : Float64^[5]) p ⊞[1.0, 2, 3]
```
```leanOutput scatterSetEval
[0.000000,2.000000,0.000000,3.000000,1.000000]
```

When `p` repeats a position, the last write wins.

# Ragged Tensors
%%%
tag := "indirect-sparse-ragged"
%%%

A ragged tensor is a list of rows of different lengths, stored packed. {name}`Tensor.Ragged`
`X nSegments nValues` holds the `nValues` packed values and the offsets of the `nSegments`
segments (rows). The offsets are a {name}`Tensor.Offsets`: `nSegments + 1` non-decreasing entries
from `0` to `nValues`. Segment `s` is the run of values from `start s` to `finish s`, exclusive.

{name}`Tensor.Ragged.mk?` checks the offsets at run time. The three rows `[1, 2]`, `[]` and
`[3, 4, 5]`:

```lean
def rows? : Option (Ragged Float64 3 5) :=
  Ragged.mk? ⊞[1.0, 2, 3, 4, 5]
    (IndexArray.ofArray #[0, 2, 2, 5])
```

`Ragged` has no `Inhabited` instance, so `get!` does not apply, and `decide` cannot prove the
offsets of a literal valid. The result stays an `Option`; the examples map over it:

```lean +error (name := raggedGet)
def rows : Ragged Float64 3 5 := rows?.get!
```
```leanOutput raggedGet
failed to synthesize instance of type class
  Inhabited (Ragged Float64 3 5)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

{name}`Tensor.Ragged.segment` is a view of one segment, without a copy
({ref "views-slices"}[Slices]):

```lean (name := raggedSegment)
#eval rows?.map fun r => (r.segment 2).extract.toArray
```
```leanOutput raggedSegment
some #[3.000000, 4.000000, 5.000000]
```

The length of a segment is a run-time value, `r.segmentLength 2`, so the extracted segment has a
type that depends on `r`. `toArray` drops it, so that `Option.map` can return it.

## Segmented Reductions

{name}`Tensor.Ragged.segmentFold` folds every segment from the left, one result per segment. At an
additive commutative monoid with `0` and `+` it is the segment sum
({name}`Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum`). An empty segment gives the initial
value:

```lean (name := raggedFold)
#eval rows?.map fun r => r.segmentFold 0.0 (· + ·)
```
```leanOutput raggedFold
(some [3.000000,0.000000,12.000000])
```

{name}`Tensor.Ragged.segmentGatherDot` fuses a gather with the segment sum. With a lookup map
`col` from the values into `Fin n` and a vector `y : R^[n]`, entry `s` is
`∑ k ∈ segment s, values[k] * y[col k]`. This is the CSR product: the values and the offsets are
those of a sparse matrix, and `col` holds the column of every value. At a semiring:

```lean
example {nS nV n : Nat} (r : Ragged ℝ nS nV)
    (col : LookupMap nV n) (y : ℝ^[n]) (s : Fin nS) :
    (r.segmentGatherDot col y)[s] =
      ∑ k : Fin nV with r.offsets.segmentOf k = s,
        r.values[k] * y[col.get k] :=
  Tensor.Lemmas.Ragged.getElem_segmentGatherDot r col y s
```

For every scalar, floats included, the sum runs over the segment in increasing position, starting
from `0` ({name}`Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment`). The gathered
operand is never stored: the kernel reads `y[col k]` and accumulates in a register.

```lean
def col : LookupMap 5 4 := LookupMap.ofFn ![0, 3, 1, 2, 3]
```
```lean (name := raggedDot)
#eval rows?.map fun r =>
  r.segmentGatherDot col ⊞[1.0, 10, 100, 1000]
```
```leanOutput raggedDot
(some [2001.000000,0.000000,5430.000000])
```

{name}`Tensor.Ragged.scatterAddScaled` is the transposed product: `dst` with
`values[k] * scale[s]` added at `col k`, for every value `k` of every segment `s`. Repeated
columns accumulate, in segment order and then in position order
({name}`Tensor.Lemmas.Ragged.getElem_scatterAddScaled_eq_foldl`):

```lean (name := raggedScatter)
#eval rows?.map fun r =>
  r.scatterAddScaled col ⊞[1.0, 10, 100] 0
```
```leanOutput raggedScatter
(some [1.000000,300.000000,400.000000,502.000000])
```

`segmentGatherRowsDot` and `scatterAddScaledRows` are the same two operations with a dense matrix
`B : R^[n, w]` in place of the vector. Their block forms, with a small matrix per value, are in
{ref "indirect-sparse-blocks"}[Block matrices] below.

## Grouping by Key

{name}`Tensor.bucket?` sorts the positions `0, …, n - 1` stably by a key below `nBuckets`. The
result {name}`Tensor.Bucketed` carries the permutation, the offsets of the buckets, and a proof
that they are a stable sort. `toRagged` reorders a tensor of values into a ragged tensor with one
segment per key. Summing per key is then a segment fold:

```lean
def keys : IndexArray 5 :=
  IndexArray.ofArray #[2, 0, 1, 0, 2]
```
```lean (name := bucketPerm)
#eval (Tensor.bucket? 3 keys).map fun b =>
  (b.permutation.toList, b.offsets.table.toList)
```
```leanOutput bucketPerm
some ([1, 3, 2, 0, 4], [0, 2, 3, 5])
```

```lean (name := bucketSum)
#eval (Tensor.bucket? 3 keys).map fun b =>
  (b.toRagged x).segmentFold 0.0 (· + ·)
```
```leanOutput bucketSum
(some [60.000000,30.000000,60.000000])
```

Key `0` sits at positions `1` and `3`, so bucket `0` sums `20 + 40`. A key that is not below
`nBuckets` gives `none`. The sums alone, without the permutation, are a scatter-add through the
keys.

# COO Tensors
%%%
tag := "indirect-sparse-coo"
%%%

A coordinate tensor {name}`CooTensor` `X I` is a list of entries `(index, value)`. Indices may
repeat, and the order is free. A repeated index means the sum of its values. This makes COO the
assembly format: each element of a mesh adds its local matrix, and the overlaps add up.

The index type `I` is any {ref "index-types-class"}[index type]; a matrix has `I × J`. Each index is
stored as its row-major position, in one lookup map.

The stiffness matrix of `-u''` on `n` linear elements of unit length is the sum of the element
matrices. Element `e` adds `[[1, -1], [-1, 1]]` at the nodes `e` and `e + 1`. `CooTensor.ofFn`
lists the `4n` entries:

```lean
def stiffness (n : Nat) :
    CooTensor Float64 (Fin (n + 1) × Fin (n + 1)) :=
  CooTensor.ofFn fun k : Fin (n * 4) =>
    let a := k.divNat.castSucc
    let b := k.divNat.succ
    match k.modNat.val with
    | 0 => ((a, a), 1.0)
    | 1 => ((a, b), -1.0)
    | 2 => ((b, a), -1.0)
    | _ => ((b, b), 1.0)
```

{name}`CooTensor.toDense` adds the entries at each index:

```lean (name := cooDense)
#eval ((stiffness 4).nnz, CooTensor.toDense (stiffness 4))
```
```leanOutput cooDense
(16, [1.000000,-1.000000,0.000000,0.000000,0.000000]
[-1.000000,2.000000,-1.000000,0.000000,0.000000]
[0.000000,-1.000000,2.000000,-1.000000,0.000000]
[0.000000,0.000000,-1.000000,2.000000,-1.000000]
[0.000000,0.000000,0.000000,-1.000000,1.000000])
```

At a commutative monoid, entry `i` is the sum of the values stored at `i`
({name}`CooTensor.Lemmas.getElem_toDense_eq_sum`). For every scalar, the values at one index are
added in stored order, from `0` ({name}`CooTensor.Lemmas.getElem_toDense`).

`CooTensor.empty`, `push` and `++` build a COO tensor step by step. {name}`CooTensor.compress`
sorts the entries by position and sums the duplicates, with a radix sort: a few passes, each
linear in the number of entries.

# Sparse Matrices: CSR and CSC
%%%
tag := "indirect-sparse-csr"
%%%

{name}`SparseMatrix` `o X I J` is a matrix with rows `I` and columns `J` in compressed sparse
layout, with the three arrays of SuiteSparse:
- `pointers`: the offsets of the segments;
- `indices`: the inner index of each stored entry;
- `values`: the stored values.

The orientation `o` says what a segment is. `CsrMatrix X I J` is `SparseMatrix .rows X I J`: the
segments are rows and the indices columns. `CscMatrix X I J` is `SparseMatrix .cols X I J`: the
segments are columns and the indices rows. Every operation is defined once for both. Entries that
are not stored are `0`.

## Construction

{name}`SparseMatrix.ofCoo` sorts and sums a COO tensor. The assembled stiffness matrix stores
`3n + 1` entries:

```lean
def K : CsrMatrix Float64 (Fin 5) (Fin 5) :=
  SparseMatrix.ofCoo (stiffness 4)
```
```lean (name := csrArrays)
#eval (K.nnz, K.pointers.table.toList,
  K.indices.table.toList)
```
```leanOutput csrArrays
(13, [0, 2, 5, 8, 11, 13], [0, 1, 0, 1, 2, 1, 2, 3, 2, 3, 4, 3, 4])
```

Its meaning is the dense tensor of the COO tensor ({name}`SparseMatrix.Lemmas.toDense_ofCoo`):

```lean
example {n m : Nat} (c : CooTensor ℝ (Fin n × Fin m)) :
    let A : CsrMatrix ℝ (Fin n) (Fin m) :=
      SparseMatrix.ofCoo c
    SparseMatrix.toDense A = CooTensor.toDense c :=
  SparseMatrix.Lemmas.toDense_ofCoo c
```

{name}`SparseMatrix.ofDense` keeps the entries of a dense matrix that are not `0`:

```lean
def T : Float64^[3, 3] :=
  ⊞[[2.0, -1, 0], [-1, 2, -1], [0, -1, 2]]
```
```lean (name := ofDense)
#eval
  let A : CsrMatrix Float64 (Fin 3) (Fin 3) :=
    SparseMatrix.ofDense T
  (A.nnz, A.indices.table.toList)
```
```leanOutput ofDense
(7, [0, 1, 0, 1, 2, 1, 2])
```

{name}`SparseMatrix.mk?` takes the three arrays as they come from a file or from foreign code. It
checks that the pointers are valid offsets and that the indices are in range and strictly
increasing within each segment. The orientation comes from the expected type:

```lean (name := mkSome)
#eval
  (SparseMatrix.mk?
    (IndexArray.ofArray #[0, 2, 2, 3])
    (IndexArray.ofArray #[1, 3, 0]) ⊞[1.0, 2, 3]
    : Option (CsrMatrix Float64 (Fin 3) (Fin 4))).map
    SparseMatrix.toDense
```
```leanOutput mkSome
(some [0.000000,1.000000,0.000000,2.000000]
[0.000000,0.000000,0.000000,0.000000]
[3.000000,0.000000,0.000000,0.000000])
```

Row `0` with the columns `3, 1` is rejected:

```lean (name := mkNone)
#eval
  (SparseMatrix.mk?
    (IndexArray.ofArray #[0, 2, 2, 3])
    (IndexArray.ofArray #[3, 1, 0]) ⊞[1.0, 2, 3]
    : Option (CsrMatrix Float64 (Fin 3) (Fin 4))).isSome
```
```leanOutput mkNone
false
```

## Reading Entries

`A[i, j]` searches the segment of `(i, j)` by bisection and returns `0` when the entry is not
stored. {name}`SparseMatrix.toDense` expands the whole matrix. {name}`SparseMatrix.row` copies one
row of a CSR matrix as a {name}`SparseVector`. The indices must have their types: unlike a dense
matrix, `K[0, 4]` with bare numerals fails: the first numeral elaborates as `ℕ` before the index
type is known, and no `GetElem` instance matches `ℕ × _`.

```lean (name := csrRead)
#eval
  let i : Fin 5 := 1
  let j : Fin 5 := 4
  (K[i, i + 1], K[i - 1, j], (K.row i).indices.table.toList)
```
```leanOutput csrRead
(-1.000000, 0.000000, [0, 1, 2])
```

`foldRow`, `foldCol` and `foldStored` fold the stored entries in stored order. `diagonal` returns
the diagonal of a square matrix, and `isSymmetric` compares every stored entry with its mirror:

```lean (name := csrDiag)
#eval (K.diagonal, K.isSymmetric)
```
```leanOutput csrDiag
([1.000000,2.000000,2.000000,2.000000,1.000000], true)
```

## Products

`*ᵥ` multiplies a sparse matrix with a dense vector or matrix, on either side, as for dense
matrices ({ref "arithmetic-products"}[Matrix products]). At `ℝ`:

```lean
example {n m : Nat} (A : CsrMatrix ℝ (Fin n) (Fin m))
    (y : ℝ^[m]) (i : Fin n) :
    (A *ᵥ y)[i] = ∑ j : Fin m, A[i, j] * y[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul A y i
```

`K` is minus the second difference, so `K u` for `u = i²` is `-2` at every interior node:

```lean (name := csrMatVec)
#eval K *ᵥ (⊞[0.0, 1, 4, 9, 16] : Float64^[5])
```
```leanOutput csrMatVec
[-1.000000,-2.000000,-2.000000,-2.000000,7.000000]
```

The float result adds the stored entries of each row in stored order, from `0`, with the value
on the left. {name}`SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow` states this for every
scalar:

```lean
example {n m : Nat} (A : CsrMatrix Float64 (Fin n) (Fin m))
    (y : Float64^[m]) (i : Fin n) :
    (A *ᵥ y)[i] =
      A.foldRow i 0 fun acc j v => acc + v * y[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow A y i
```

Each product is one call of a segmented operation of the previous section. By rows, `A *ᵥ y` is
`segmentGatherDot` and `y *ᵥ A` is `scatterAddScaled` into zeros; by columns the two exchange.
A product with a dense matrix, `A *ᵥ B`, uses the row forms:

```lean (name := csrMatMat)
#eval
  let A : CsrMatrix Float64 (Fin 3) (Fin 3) :=
    SparseMatrix.ofDense T
  A *ᵥ T
```
```leanOutput csrMatMat
[5.000000,-4.000000,1.000000]
[-4.000000,6.000000,-4.000000]
[1.000000,-4.000000,5.000000]
```

## Conversion

{name}`SparseMatrix.transpose` reads the same arrays in the other orientation. It moves no data.
The transpose of a CSR matrix is a CSC matrix:

```lean
def A₀ : CsrMatrix Float64 (Fin 3) (Fin 4) :=
  SparseMatrix.ofCoo (CooTensor.ofFn fun k : Fin 4 =>
    #[((0, 1), 4.0), ((2, 3), 2.0), ((1, 0), 4.0),
      ((2, 0), 5.0)][k])
```
```lean (name := transposeType)
#check (A₀.transpose : CscMatrix Float64 (Fin 4) (Fin 3))
```
```leanOutput transposeType
SparseMatrix.transpose A₀ : SparseMatrix SparseMatrix.Orientation.rows.flip Float64 (Fin 4) (Fin 3)
```

The printed orientation `rows.flip` reduces to `cols`, so the ascription to `CscMatrix` is
accepted.

{name}`SparseMatrix.toCsc` and {name}`SparseMatrix.toCsr` change the orientation of the same
matrix. They move every entry (a counting sort by the other index):

```lean (name := toCsc)
#eval
  ((A₀.pointers.table.toList, A₀.indices.table.toList),
   (A₀.toCsc.pointers.table.toList,
    A₀.toCsc.indices.table.toList))
```
```leanOutput toCsc
(([0, 1, 2, 4], [1, 0, 0, 3]), [0, 2, 3, 3, 4], [1, 2, 0, 2])
```

Both have the dense meaning of `A₀` ({name}`SparseMatrix.Lemmas.toDense_toCsc`). Choose the
orientation by the product used most: `A *ᵥ y` is a gather along rows for CSR and a scatter-add
for CSC. `A.toCoo` lists the stored entries as a COO tensor.

## Block Matrices
%%%
tag := "indirect-sparse-blocks"
%%%

The entries of a CSR matrix may be {ref "small-tensors"}[small matrices]. A
`CsrMatrix R^⟦m, n⟧ I J` is a block sparse row (BSR) matrix. It multiplies a vector of small
vectors `R^⟦n⟧^[J]`, and at a literal block shape each block product is straight-line code:

```lean
def B₀ : Float64^⟦2, 2⟧ := ⊞ i j =>
  (2 * i.val + j.val + 1).toFloat

def Ab : CsrMatrix Float64^⟦2, 2⟧ (Fin 2) (Fin 3) :=
  SparseMatrix.ofCoo (CooTensor.ofFn fun k : Fin 2 =>
    #[((0, 2), B₀), ((1, 0), B₀)][k])

def yb : Float64^⟦2⟧^[3] := ⊞ j =>
  (⊞ a => (10 * j.val + a.val).toFloat : Float64^⟦2⟧)
```
```lean (name := bsr)
#eval (((Ab *ᵥ yb)[0]).toTensor : Float64^[2])
```
```leanOutput bsr
[62.000000,144.000000]
```

Block row `0` holds `B₀ = [[1, 2], [3, 4]]` at block column `2`, and `B₀ (20, 21) = (62, 144)`.
Block products exist only by rows. `expandBlocks` gives the scalar CSR matrix of the blocks.

# What Is Missing
%%%
tag := "indirect-sparse-missing"
%%%

The sparse formats are part of NumLean itself (`NumLean/Sparse/`), imported by `import NumLean`.
What they do not have:

- No sum of two sparse matrices with different patterns, and no sparse–sparse product. `A + B`
  has no instance. {name}`SparseMatrix.addSamePattern` adds two matrices with one pattern, given
  the proof. Otherwise go through COO: `SparseMatrix.ofCoo (A.toCoo ++ B.toCoo)` is `A + B`.
- No factorization or direct solver for sparse matrices in NumLean. The arrays can be handed to SuiteSparse
  (`pointersBuffer`, `indicesBuffer`, `valuesData`).
- No printing: `SparseMatrix`, `CooTensor` and `Ragged` have no `ToString`. Print `toDense` or the
  arrays with `.toList`.

The sum through COO:

```lean (name := addViaCoo)
#eval SparseMatrix.toDense
  (SparseMatrix.ofCoo (A₀.toCoo ++ A₀.toCoo)
    : CsrMatrix Float64 (Fin 3) (Fin 4))
```
```leanOutput addViaCoo
[0.000000,8.000000,0.000000,0.000000]
[8.000000,0.000000,0.000000,0.000000]
[10.000000,0.000000,0.000000,4.000000]
```

```lean -show
end IndirectSparseChapter
```
