import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Tensors" =>
%%%
tag := "tensors"
%%%

A tensor in NumLean is an array whose shape is part of its type. A vector of three floats has
type `Float64^[3]`, a matrix with two rows and three columns has type `Float64^[2, 3]`. A shape
mismatch or a literal index out of range is therefore an error when the file is checked, not when
the program runs.

This chapter shows how to write down tensor types, build tensors, read their entries, and print
them. Arithmetic comes in {ref "arithmetic"}[Arithmetic and reductions].

```lean -show
namespace TensorsChapter
```

# The Type `X^[I]`
%%%
tag := "tensors-type"
%%%

`X^[I]` is notation for `Tensor X I`: one value of type `X` for every index of type `I`.
A numeral `n` in the brackets stands for `Fin n`, and commas build products:

```lean (name := typeMatrix)
#check Tensor Float64 (Fin 2 × Fin 3)
```
```leanOutput typeMatrix
Float64^[2, 3] : Type
```

Mathematically, `X^[I]` is the function space `I → X`. A tensor `x` is determined by its entries
`x[i]`, and the tensor built from a function `f` has entries `f i`. At `ℝ` this reads:

```lean
example {n : Nat} (f : Fin n → ℝ) (i : Fin n) :
    (⊞ j => f j)[i] = f i := by
  simp

example {n : Nat} (x y : ℝ^[n])
    (h : ∀ i : Fin n, x[i] = y[i]) : x = y :=
  Tensor.Lemmas.ext h
```

The program side is a packed array. The entries of a `Float64^[2, 3]` are six doubles in one
byte buffer, in row-major order, in the field {name}`Tensor.data`:

```lean
def A : Float64^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
```
```lean (name := typeData)
#check A.data
```
```leanOutput typeData
A.data : Buffer Float64
```

{name}`NumLean.Float64` is NumLean's name for Lean's `Float` (an `abbrev`), the IEEE `binary64`
type. The two names are the same type, and Lean prints whichever name the term was written with.

Dimensions do not have to be numerals. A `Float64^[n]` is a vector of any length `n`, where `n`
is an ordinary value known only when the program runs. Hierarchical shapes such as `X^[[I, J], K]`
and index types other than `Fin n` are the subject of {ref "index-types"}[Index types and shapes].

# Building Tensors
%%%
tag := "tensors-building"
%%%

## Literals

A literal is written with `⊞` (typed `\b+`). The shape is read from the brackets:

```lean (name := litVector)
#check ⊞[1.0, 2, 3]
```
```leanOutput litVector
⊞[1.0, 2, 3] : Float^[3]
```

```lean (name := litMatrix)
#check (⊞[[1, 2, 3], [4, 5, 6]] : Float64^[2, 3])
```
```leanOutput litMatrix
⊞[[1, 2, 3], [4, 5, 6]] : Float64^[2, 3]
```

The scalar type comes from the expected type, or else from the first entry. Without either, the
entries are natural numbers, which have no tensor storage:

```lean +error (name := litNat)
#check ⊞[1, 2, 3]
```
```leanOutput litNat
failed to synthesize instance of type class
  HasDefaultFlatRepr ℕ ?m.11

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

Every row must have the same shape, and the shape must match the expected type:

```lean +error (name := litRagged)
#check ⊞[[1.0, 2, 3], [4]]
```
```leanOutput litRagged
ill-shaped Tensor literal: expected sub-shape [3], got [1]
```

```lean +error (name := litMismatch)
#check (⊞[[1.0, 2], [3, 4]] : Float64^[2, 3])
```
```leanOutput litMismatch
Tensor literal shape mismatch: expected [2, 3], got [2, 2]
```

## From a Function

`⊞ i => body` is {name}`Tensor.ofFn`: the tensor whose entry at `i` is `body`. This is the
general constructor. The index type, and with it the shape, comes from the binder or from the
expected type. With several binders the tensor is over the product of their types:

```lean (name := ofFnMatrix)
#eval ⊞ (i : Fin 3) (j : Fin 4) =>
  (10 * i.val + j.val).toFloat
```
```leanOutput ofFnMatrix
[0.000000,1.000000,2.000000,3.000000]
[10.000000,11.000000,12.000000,13.000000]
[20.000000,21.000000,22.000000,23.000000]
```

An identity matrix is one line:

```lean (name := ofFnEye)
#eval ⊞ (i j : Fin 3) =>
  if i = j then (1.0 : Float64) else 0.0
```
```leanOutput ofFnEye
[1.000000,0.000000,0.000000]
[0.000000,1.000000,0.000000]
[0.000000,0.000000,1.000000]
```

With a symbolic dimension, the expected type fixes the index type of `i`. NumLean has no
`arange` or `linspace`. They are short definitions:

```lean
def arange (n : Nat) : Float64^[n] :=
  ⊞ i => i.val.toFloat

def linspace (lo hi : Float64) (n : Nat) :
    Float64^[n] :=
  ⊞ i => lo + (hi - lo) * i.val.toFloat / (n - 1).toFloat
```
```lean (name := linspaceEval)
#eval linspace 0.0 2.0 5
```
```leanOutput linspaceEval
[0.000000,0.500000,1.000000,1.500000,2.000000]
```

`⊞ i => …` evaluates the body once per entry and writes the result straight into the storage;
nothing is filled first.

## Constant Tensors

The numerals `0` and `1` at a tensor type are the tensors of all zeros and all ones. `1` is not
the identity matrix. {name}`Tensor.replicate` fills a tensor with any value:

```lean (name := zeros)
#eval (0 : Float64^[2, 3])
```
```leanOutput zeros
[0.000000,0.000000,0.000000]
[0.000000,0.000000,0.000000]
```

```lean (name := ones)
#eval (1 : Float64^[2, 3])
```
```leanOutput ones
[1.000000,1.000000,1.000000]
[1.000000,1.000000,1.000000]
```

```lean (name := replicate)
#eval (Tensor.replicate 7.0 : Float64^[2, 2])
```
```leanOutput replicate
[7.000000,7.000000]
[7.000000,7.000000]
```

## From an Array

{name}`Tensor.ofArray` takes a flat `Array` and a proof of its size, and reads it in row-major
order. {name}`Tensor.toArray` gives the entries back in the same order:

```lean (name := ofArray)
#eval (Tensor.ofArray #[1.0, 2, 3, 4, 5, 6] rfl :
  Float64^[2, 3])
```
```leanOutput ofArray
[1.000000,2.000000,3.000000]
[4.000000,5.000000,6.000000]
```

```lean (name := toArray)
#eval A.toArray
```
```leanOutput toArray
#[1.000000, 2.000000, 3.000000, 4.000000, 5.000000, 6.000000]
```

# Reading Entries
%%%
tag := "tensors-reading"
%%%

`x[i]` reads entry `i`, and a matrix entry is `A[i, j]`. The comma form is the pair index
`A[(i, j)]`:

```lean (name := readEntry)
#eval A[1, 2]
```
```leanOutput readEntry
6.000000
```

```lean (name := readPair)
#check fun (i : Fin 2) (j : Fin 3) => A[i, j]
```
```leanOutput readPair
fun i j => A[(i, j)] : Fin 2 → Fin 3 → Float64
```

An index of the tensor's own type, here `Fin 2 × Fin 3`, needs no proof. A numeral or a `Nat`
index needs a proof that it is in bounds, found by `get_elem_tactic`. For a numeral the proof is
a computation, so an index out of range fails when the file is checked:

```lean +error (name := readOutOfRange)
#eval A[1, 3]
```
```leanOutput readOutOfRange
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
⊢ (1, 3).1 < 2 ∧ (1, 3).2 < 3
```

A `Nat` index of unknown value needs the bound in the context:

```lean +error (name := readNoBound)
def entry (n : Nat) (x : Float64^[n]) (i : Nat) :
    Float64 :=
  x[i]
```
```leanOutput readNoBound
failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
n : ℕ
x : Float64^[n]
i : ℕ
⊢ i < n
```

The usual fixes are a hypothesis or a branch, or an index of type `Fin n`:

```lean
def entry₁ (n : Nat) (x : Float64^[n]) (i : Nat)
    (h : i < n) : Float64 :=
  x[i]

def entry₂ (n : Nat) (x : Float64^[n]) (i : Nat) :
    Float64 :=
  if h : i < n then x[i] else 0
```

`x[i]?` checks the bound at run time and returns an `Option`; `x[i]!` panics when it fails:

```lean (name := readOption)
#eval (arange 3)[(5 : Nat)]?
```
```leanOutput readOption
none
```

For a vector of length `n + 1`, {name}`Tensor.head` and {name}`Tensor.last` read the first and
the last entry without a bound argument, which is what generic code over a length `n + 1` needs:

```lean (name := readLast)
#eval (arange 4).last
```
```leanOutput readLast
3.000000
```

Indices of other integer types (`Int`, `Int64`, `USize`), and the `idx_bounds` tactic that proves
their bounds, are covered in {ref "index-types"}[Index types and shapes]. Writing entries
(`x.set i v`, `x[i] := v`) is covered in {ref "views"}[Updates and views].

# Shape and Rank
%%%
tag := "tensors-shape"
%%%

{name}`Tensor.shape` and {name}`Tensor.rank` read the shape and the rank from the type. They do
not inspect the data:

```lean (name := shape)
#eval A.shape
```
```leanOutput shape
h(2,3)
```

```lean (name := rank)
#eval (A.rank, A.shape.numel)
```
```leanOutput rank
(hp(•,•), 6)
```

With symbolic dimensions the shape is a function of them:

```lean
def shapeOf (n : Nat) (x : Float64^[n, 2 * n]) :=
  x.shape
```
```lean (name := shapeSymbolic)
#eval shapeOf 2 0
```
```leanOutput shapeSymbolic
h(2,4)
```

# Tensors of Tensors
%%%
tag := "tensors-nested"
%%%

The entries of a tensor can be tensors. `Float64^[3]^[2]` is a vector of two entries, each a
`Float64^[3]`. It is read `(Float64^[3])^[2]`, so the outer dimension is written last:

```lean (name := nestedCheck)
#check (⊞ (i : Fin 2) => ⊞ (j : Fin 3) =>
  (10 * i.val + j.val).toFloat)
```
```leanOutput nestedCheck
⊞ i => ⊞ j => (10 * ↑i + ↑j).toFloat : Float^[3]^[2]
```

`B[i]` is a whole row and `B[i][j]` an entry. The storage is still one packed buffer:

```lean
def B : Float64^[3]^[2] :=
  ⊞ i => ⊞ j => (10 * i.val + j.val).toFloat
```
```lean (name := nestedRead)
#eval B[1][2]
```
```leanOutput nestedRead
12.000000
```

A tensor of tensors and a tensor over a product index (`Float64^[2, 3]`) have the same storage.
Converting between them (`curry`, `uncurry`) is covered in {ref "index-types"}[Index types and
shapes].

# Printing
%%%
tag := "tensors-printing"
%%%

`#eval` and `toString` print a vector as one bracketed row and a matrix as one row per line.
Higher ranks print one matrix at a time, separated by `---`:

```lean (name := printRank3)
#eval ⊞[[[1.0, 2], [3, 4]], [[5, 6], [7, 8]]]
```
```leanOutput printRank3
[1.000000,2.000000]
[3.000000,4.000000]
---
[5.000000,6.000000]
[7.000000,8.000000]
```

A tensor of tensors prints its rows nested, on one line:

```lean (name := printNested)
#eval B
```
```leanOutput printNested
[[0.000000,1.000000,2.000000],[10.000000,11.000000,12.000000]]
```

Each entry is printed with its own `toString`. For `Float64` that is Lean's `Float.toString`,
with six digits after the point and no exponent. Small values print as zero and large ones in
full. There is no abbreviation of long tensors:

```lean (name := printSmall)
#eval (⊞[1e-20, 1e20, 0.0 / 0.0] : Float64^[3])
```
```leanOutput printSmall
[0.000000,100000000000000000000.000000,NaN]
```

# Element Types
%%%
tag := "tensors-element-types"
%%%

The element type plays the role of NumPy's `dtype`, and it is fixed when the file is checked.
Every scalar with a packed storage can be an entry: `Float64`, `Float32`, `Complex64`,
`Complex32`, and the fixed-width integers `UInt8` … `UInt64`, `Int8` … `Int64`. The type is
chosen by the annotation:

```lean (name := elemFloat32)
#eval (⊞[1.5, 2.5] : Float32^[2])
```
```leanOutput elemFloat32
[1.500000,2.500000]
```

```lean (name := elemComplex)
#eval (⊞[⟨1.0, 2.0⟩, ⟨0.0, 1.0⟩] : Complex64^[2])
```
```leanOutput elemComplex
[(1.000000, 2.000000),(0.000000, 1.000000)]
```

```lean (name := elemInt)
#eval (⊞[1, -2, 3] : Int32^[3])
```
```leanOutput elemInt
[1,-2,3]
```

`ℝ^[n]` and `ℂ^[n]` exist too, stored in an `Array`. They are not computable, and they are used
for statements, as in the specification above. {ref "reasoning-real"}[Reasoning at ℝ] relates
them to the float tensors.

There is no implicit promotion. A `Float32` tensor and a `Float64` tensor do not add:

```lean
def u : Float32^[2] := ⊞[1.5, 2.5]
def v : Float64^[2] := ⊞[1.0, 1.0]
```
```lean +error (name := noPromotion)
#eval u + v
```
```leanOutput noPromotion
failed to synthesize instance of type class
  HAdd (Float32^[2]) (Float64^[2]) ?m.4

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

NumLean has no whole-tensor conversion between precisions. Convert entry by entry with the scalar
conversion (`Float32.toFloat`, `Float.toFloat32`):

```lean (name := convert)
#eval (⊞ i => u[i].toFloat : Float64^[2]) + v
```
```leanOutput convert
[2.500000,3.500000]
```

The scalar types and their operation classes are the subject of {ref "scalars"}[Scalars].

```lean -show
end TensorsChapter
```
