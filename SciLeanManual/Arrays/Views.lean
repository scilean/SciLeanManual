import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Updates and Views" =>
%%%
tag := "views"
%%%

A tensor is a value. An update such as `x.set i v` returns a new tensor, and `x` keeps its old
entries. Lean counts references at run time, so when nothing else refers to `x`, the update writes
into the storage of `x` and allocates nothing. This chapter states when that happens, how to check
it, and how to update a part of a tensor through a view.

The in-place solvers of SciLean ({ref "ode"}[ODEs], {ref "linear-algebra"}[Linear algebra]) and
the {ref "heat-equation"}[heat equation] rely on the rules below.

```lean -show
namespace ViewsChapter
open Tensor
```

# Value Semantics
%%%
tag := "views-values"
%%%

{name}`Tensor.set` replaces one entry. At `ℝ`, its specification is that of a function update: the
new entry at `i`, the old entries elsewhere.

```lean
example {n : Nat} (x : ℝ^[n]) (i j : Fin n) (v : ℝ)
    (hij : i ≠ j) :
    (x.set i v)[i] = v ∧ (x.set i v)[j] = x[j] := by
  simp [← Tensor.Lemmas.setElem_eq_set, hij]
```

The program has the same meaning. Both the old and the new tensor can be used afterwards:

```lean
def x₀ : Float64^[4] := ⊞[1.0, 2, 3, 4]
```
```lean (name := setValue)
#eval (x₀.set 0 9.0, x₀)
```
```leanOutput setValue
([9.000000,2.000000,3.000000,4.000000], [1.000000,2.000000,3.000000,4.000000])
```

Reading an entry gives a value too. For a tensor of tensors, `B[i]` is a fresh copy of row `i`, not
a reference into `B`. To change an entry of a row, update the row and write it back:

```lean
def B : Float64^[3]^[2] :=
  ⊞ i => ⊞ j => (10 * i.val + j.val).toFloat
```
```lean (name := setNested)
#eval B.set 1 (B[1].set 0 7.0)
```
```leanOutput setNested
[[0.000000,1.000000,2.000000],[7.000000,11.000000,12.000000]]
```

# When an Update Is in Place
%%%
tag := "views-in-place"
%%%

Every tensor holds its entries in one buffer with a reference count. An update of `x` writes into
that buffer when the count is one at the moment of the update. Otherwise it copies the whole buffer
first, updates the copy, and returns the copy. The copy has count one, so later updates of the
result are in place again.

The buffer is shared, and the update copies, when
- the old value `x` is used after the update;
- another variable, structure field or closure still holds `x`;
- `x` is a top-level `def` or a closed term. Lean computes such values once and never frees them,
  so they always count as shared.

Core Lean's {name}`dbgTraceIfShared` makes this visible. `dbgTraceIfShared "msg" x` returns `x`
and prints `shared RC msg` when `x` is shared at that point:

```lean
def setFirst (x : Float64^[4]) : Float64^[4] :=
  let x := dbgTraceIfShared "x" x
  x.set 0 9.0

def fresh (k : Float64) : Float64^[4] :=
  ⊞ i => k + i.val.toFloat
```

The top-level `x₀` is shared, so the update copies:

```lean (name := traceConst)
#eval setFirst x₀
```
```leanOutput traceConst
shared RC x
```

A tensor built at run time and passed on is not shared. Nothing is printed, and `set` writes into
the buffer that `fresh` allocated:

```lean
def setFirstFresh (k : Float64) : Float64^[4] :=
  setFirst (fresh k)
```
```lean (name := traceFresh)
#eval setFirstFresh 1.0
```
```leanOutput traceFresh
[9.000000,2.000000,3.000000,4.000000]
```

`#eval setFirst (fresh 1.0)` prints `shared RC x`: `fresh 1.0` is a closed term. The parameter `k`
above keeps it from being one.

Using the old value afterwards forces the copy:

```lean
def setAndKeep (x : Float64^[4]) :
    Float64^[4] × Float64^[4] :=
  let y := dbgTraceIfShared "x" x
  (y.set 0 9.0, x)

def setAndKeepFresh (k : Float64) :=
  setAndKeep (fresh k)
```
```lean (name := traceKeep)
#eval setAndKeepFresh 1.0
```
```leanOutput traceKeep
shared RC x
```

## Which Operand Is Reused

Whole-tensor operations follow the same rule. Each reuses the buffer of one operand when it is
unique and only reads the others:

- `x.set i v`: `x`;
- `x + y` and `x - y`: the left operand `x`;
- `a • x` and `-x`: `x`;
- `axpy a x y` (that is `y + a • x`): `y`;
- `x.map f` and `x.zipWith f y`: `x`.

`⊞ i => …`, `0`, `Tensor.replicate` and the products `*ᵥ` allocate a new tensor.

An operand that appears twice is shared. `x + x` copies `x`; `2 • x` does not:

```lean
def doubleByAdd (x : Float64^[4]) : Float64^[4] :=
  let x := dbgTraceIfShared "x + x" x
  x + x

def doubleBySMul (x : Float64^[4]) : Float64^[4] :=
  let x := dbgTraceIfShared "2 • x" x
  (2.0 : Float64) • x

def doubleBoth (k : Float64) :=
  (doubleByAdd (fresh k), doubleBySMul (fresh k))
```
```lean (name := traceOperands)
#eval doubleBoth 1.0
```
```leanOutput traceOperands
shared RC x + x
```
```leanOutput traceOperands
([2.000000,4.000000,6.000000,8.000000], [2.000000,4.000000,6.000000,8.000000])
```

# `let mut` and `x[i] := v`
%%%
tag := "views-let-mut"
%%%

In a `do` block, `x[i] := v` stands for `x := setElem x i v`, with the bound proved by
`get_elem_tactic`. The variable must be declared with `let mut`. A function parameter is usually
shared by its caller, so the first write copies it and every later write is in place:

```lean
def scaleAll (n : Nat) (x : Float64^[n]) :
    Float64^[n] := Id.run do
  let mut x := x
  for h : i in [0:n] do
    x := dbgTraceIfShared s!"write {i}" x
    x[i] := 2.0 * x[i]
  return x
```
```lean (name := letMutLoop)
#eval scaleAll 4 x₀
```
```leanOutput letMutLoop
shared RC write 0
```
```leanOutput letMutLoop
[2.000000,4.000000,6.000000,8.000000]
```

Only `write 0` is reported: one copy for the whole loop. The proof `h : i ∈ [0:n]` gives
`get_elem_tactic` the bound `i < n` for the `Nat` index. With an index of type `Fin n` no proof is
needed. A loop that scales every entry is only an illustration: `a • x` does the same in one
kernel. Loops are the subject of {ref "loops"}[Loops].

There is no `x[i] += v`. Write `x[i] := x[i] + v`. The read happens before the write, so the update
is still in place.

A matrix entry is written with the pair index `A[(i, j)]`. The comma form `A[i, j]`, which reads an
entry, does not parse as an update:

```lean +error (name := setComma)
def setCornerComma (A : Float64^[3, 4]) :
    Float64^[3, 4] := Id.run do
  let mut A := A
  A[2, 3] := 1.0
  return A
```
```leanOutput setComma
Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`
```

```lean
def setCorner (A : Float64^[3, 4]) :
    Float64^[3, 4] := Id.run do
  let mut A := A
  A[(2, 3)] := 1.0
  return A
```
```lean (name := setPair)
#eval setCorner 0
```
```leanOutput setPair
[0.000000,0.000000,0.000000,0.000000]
[0.000000,0.000000,0.000000,0.000000]
[0.000000,0.000000,0.000000,1.000000]
```

# Slices
%%%
tag := "views-slices"
%%%

`A[axes]&` is a slice of `A`: a view of some of its entries, with no copy. Each axis is one of
- `i`: a fixed coordinate, which drops the axis;
- `:`: the whole axis;
- `lo:hi`, `lo:` and `:hi`: the range `[lo, hi)`, where `-k` counts from the end.

```lean
def A : Float64^[3, 4] :=
  ⊞ (i : Fin 3) (j : Fin 4) =>
    (10 * i.val + j.val).toFloat
```

A slice has type {name}`Tensor.InjectiveView`. `InjectiveView X J I` is a `J`-shaped window into a
`Tensor X I`. Row `1` of `A` is a view of shape `Fin 4` into `Fin 3 × Fin 4`:

```lean
example : InjectiveView Float64 (Fin 4) (Fin 3 × Fin 4) :=
  A[1, :]&
```

`#check A[1, :]&` prints the term the notation expands to (`A.mkView … |>.toInjective …`), not the
slice notation.

{name}`Tensor.View.extract` copies the entries of a view into a new tensor:

```lean (name := sliceBlock)
#eval (A[:, 1:3]&).extract
```
```leanOutput sliceBlock
[1.000000,2.000000]
[11.000000,12.000000]
[21.000000,22.000000]
```

```lean (name := sliceLast)
#eval (A[1:, -2:]&).extract
```
```leanOutput sliceLast
[12.000000,13.000000]
[22.000000,23.000000]
```

With a symbolic dimension, the bounds of a range need proofs in the context. Without them, the
slice fails with an unhelpful message:

```lean +error (name := sliceNoBound)
def windowNoBound (n lo hi : Nat) (x : Float64^[n]) :=
  x[lo:hi]&
```
```leanOutput sliceNoBound
`simp` made no progress
```

The hypotheses `lo ≤ hi` and `hi ≤ n` fix it:

```lean (name := sliceBound)
def window (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (x : Float64^[n]) :=
  x[lo:hi]&

#check window
```
```leanOutput sliceBound
ViewsChapter.window (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x : Float64^[n]) :
  InjectiveView Float64 (Fin (hi - lo)) (Fin n)
```

The interior `x[1:-1]&` of a vector needs `2 ≤ n`. Its length is `n - 1 - 1`, as the elaborator
writes it:

```lean (name := sliceInterior)
def interior (n : Nat) (h : 2 ≤ n) (x : Float64^[n]) :=
  x[1:-1]&

#check interior
```
```leanOutput sliceInterior
ViewsChapter.interior (n : ℕ) (h : 2 ≤ n) (x : Float64^[n]) : InjectiveView Float64 (Fin (n - 1 - 1)) (Fin n)
```

# Writing Through Views
%%%
tag := "views-writing"
%%%

A view owns the tensor it was cut from. The field {name}`Tensor.View.data` gives the whole tensor
back. An operation on an injective view writes into the selected entries of `data` and leaves the
others unchanged. "Injective" means that no two entries of the view are the same entry of the data,
so a write has one meaning.

{name}`Tensor.InjectiveView.set` writes a view into a view. A tensor is passed as its identity view
`u.asView`:

```lean
def u : Float64^[4] := ⊞[1.0, 1, 1, 1]
```
```lean (name := viewSet)
#eval ((A[1, :]&).set u.asView).data
```
```leanOutput viewSet
[0.000000,1.000000,2.000000,3.000000]
[1.000000,1.000000,1.000000,1.000000]
[20.000000,21.000000,22.000000,23.000000]
```

The tensor itself is not accepted:

```lean +error (name := viewSetTensor)
#eval ((A[1, :]&).set u).data
```
```leanOutput viewSetTensor
Application type mismatch: The argument
  u
has type
  Float64^[4]
but is expected to have type
  View Float64 (Fin 4) ?m.86
in the application
  ((A.mkView ((FinHTupleMap.const (h(4)) (h(3)) (h(1)) ?m.32).prod (FinHTupleMap.contiguous1D 0 ?m.41))).toInjective
        ?m.65).set
    u
```

{name}`Tensor.InjectiveView.fill` sets every selected entry to one value. Here it zeroes the first
column:

```lean (name := viewFill)
#eval ((A[:, 0]&).fill 0.0).data
```
```leanOutput viewFill
[0.000000,1.000000,2.000000,3.000000]
[0.000000,11.000000,12.000000,13.000000]
[0.000000,21.000000,22.000000,23.000000]
```

`+`, `-`, `•` and unary `-` take an injective view on the left. The right operand is a tensor of the
view's shape or another view of that shape:

```lean (name := viewAdd)
#eval (A[1, :]& + u).data
```
```leanOutput viewAdd
[0.000000,1.000000,2.000000,3.000000]
[11.000000,12.000000,13.000000,14.000000]
[20.000000,21.000000,22.000000,23.000000]
```

```lean (name := viewSub)
#eval (A[1, :]& - A[2, :]&).data
```
```leanOutput viewSub
[0.000000,1.000000,2.000000,3.000000]
[-10.000000,-10.000000,-10.000000,-10.000000]
[20.000000,21.000000,22.000000,23.000000]
```

```lean (name := viewSMul)
#eval ((2.0 : Float64) • A[0:2, :]&).data
```
```leanOutput viewSMul
[0.000000,2.000000,4.000000,6.000000]
[20.000000,22.000000,24.000000,26.000000]
[20.000000,21.000000,22.000000,23.000000]
```

At `ℝ`, writing a view puts entry `j` of the source at the index of the data that entry `j` of the
destination reads ({name}`Tensor.View.index`):

```lean
example {n : Nat}
    (dst : InjectiveView ℝ (Fin n) (Fin 3 × Fin n))
    (u : ℝ^[n]) (j : Fin n) :
    (dst.set u.asView).data[dst.toView.index j] = u[j] := by
  simp
```

## In Place Through a View

A write through a view is in place when the view is the only owner of the tensor. Slicing `A` does
not copy, but the view now holds `A`. If `A` is used after the slice, the write copies. Write the
update and recover the tensor in one step, and do not touch `A` in between:

```lean
def addToRow (A : Float64^[3, 4]) (v : Float64^[4]) :
    Float64^[3, 4] :=
  let A := dbgTraceIfShared "A" A
  (A[1, :]& + v).data

def addToRowAndRead (A : Float64^[3, 4])
    (v : Float64^[4]) : Float64^[3, 4] × Float64 :=
  let A := dbgTraceIfShared "A" A
  ((A[1, :]& + v).data, A[0, 0])

def freshMat (k : Float64) : Float64^[3, 4] :=
  ⊞ (i : Fin 3) (j : Fin 4) => k + j.val.toFloat
```

The first function writes into the buffer of its argument:

```lean (name := viewInPlace)
#eval addToRow (freshMat 0.0) u
```
```leanOutput viewInPlace
[0.000000,1.000000,2.000000,3.000000]
[1.000000,2.000000,3.000000,4.000000]
[0.000000,1.000000,2.000000,3.000000]
```

The second reads `A[0, 0]` after the write, so `A` is shared and the write copies:

```lean (name := viewShared)
#eval addToRowAndRead (freshMat 0.0) u
```
```leanOutput viewShared
shared RC A
```

Read what you need before slicing, or read it from the result.

## Reading Through Views

{name}`Tensor.View.sum` and {name}`Tensor.View.dot` read a view without copying it. Their arguments
are plain views, so an injective view is converted with `.toView`:

```lean (name := viewDot)
#eval ((A[1, :]&).sum, (A[0, :]&).dot (A[1, :]&).toView)
```
```leanOutput viewDot
(46.000000, 74.000000)
```

The products `*ᵥ` accept views as well, again after `.toView`:

```lean (name := viewMatVec)
#eval (A[0:2, 1:3]&).toView *ᵥ (⊞[1.0, 1] : Float64^[2])
```
```leanOutput viewMatVec
[3.000000,23.000000]
```

# Writing into a Destination: `CopyInto`
%%%
tag := "views-copy-into"
%%%

The in-place solvers of SciLean take functions in destination-passing style. `f x dst` returns
`f x`, written into the buffer of `dst`. The solver allocates `dst` once and passes it back in every
step. Such an `f` follows three rules:
- it never reads `dst`, whose entries are stale;
- it overwrites all of `dst`;
- it builds its result by updating `dst`, so that the result reuses the buffer when `dst` is unique.

{name}`CopyInto` is the base case. `CopyInto.copyInto x dst` is `x`, written into `dst`. At `ℝ` its
specification is the law {name}`CopyInto.copyInto_eq`:

```lean
example {n : Nat} (x dst : ℝ^[n]) :
    CopyInto.copyInto x dst = x := by
  simp
```

The law holds for floats too, because `dst` is never read. A NaN in `dst` does not reach the result,
which `axpy 1 x (0 • dst)` would not guarantee (`0 * NaN = NaN`):

```lean (name := copyIntoNaN)
#eval CopyInto.copyInto u ⊞[0.0 / 0.0, 0, 0, 0]
```
```leanOutput copyIntoNaN
[1.000000,1.000000,1.000000,1.000000]
```

The right-hand side `x' = -x`, in this style, is a copy followed by a scaling. `•` reuses the
buffer of its operand, which is the buffer of `dst`:

```lean
def negInto (x dst : Float64^[4]) : Float64^[4] :=
  let dst := dbgTraceIfShared "dst" dst
  (-1.0 : Float64) • CopyInto.copyInto x dst

def negIntoFresh (k : Float64) : Float64^[4] :=
  negInto u (fresh k)
```
```lean (name := negInto)
#eval negIntoFresh 0.0
```
```leanOutput negInto
[-1.000000,-1.000000,-1.000000,-1.000000]
```

Nothing is reported: no copy. A function that builds its result with `⊞ i => …` and ignores `dst`
also satisfies the law, but it allocates in every step, which is what the in-place solvers exist to
avoid. `CopyInto` has instances for the scalars, for every tensor (one `memcpy` for contiguous
storage) and for products, so it works for product states as well.

```lean -show
end ViewsChapter
```
