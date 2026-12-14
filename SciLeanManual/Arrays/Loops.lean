import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Loops" =>
%%%
tag := "loops"
%%%

NumLean has two loops of its own, `for_all` and `for_all_fast`. Both run a body once for every
member of a range, in order, with the mutable variables of the loop as the state. Neither has
`break` or `return`. That restriction is what makes a loop a fold: a function from the initial
state to the final state, which a proof can unfold and NumLeanAD can differentiate.

This chapter shows both loops, the ranges they run over, the fold behind them, what
`for_all_fast` guarantees, and when a whole-tensor operation is the better choice.

```lean -show
namespace LoopsChapter
```

# The Two Loops
%%%
tag := "loops-two"
%%%

A loop is a `do` element of a pure `Id` block. `0...n` is the half-open range `[0, n)`:

```lean
def sumBelow (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all i in 0...n do
    acc := acc + i
  return acc
```
```lean (name := sumBelow)
#eval sumBelow 10
```
```leanOutput sumBelow
45
```

`for_all` elaborates to {name}`NumLean.Fold.fold`: the range, the initial state, and a function
of the index, its membership proof and the state. This is the whole meaning of the loop:

```lean (name := forAllElab)
#check fun n : Nat => Id.run do
  let mut acc := 0
  for_all i in 0...n do
    acc := acc + i
  return acc
```
```leanOutput forAllElab
fun n =>
  (let acc := 0;
    do
    let __s ←
      Fold.fold (0...n) acc fun i __h __s =>
          (let acc := __s;
            let acc := acc + i;
            pure acc).run
    let acc : ℕ := __s
    pure acc).run : ℕ → ℕ
```

`for_all_fast` is the same loop with another backend, {name}`NumLean.ForAllIn'.forAllIn'`. Its
state type is a parameter of the class, so a loop with several mutable variables runs a loop
specialized to that many variables, with unboxed components:

```lean (name := forAllFastElab)
#check fun (n : Nat) (x : Float64^[n]) => Id.run do
  let mut s := 0
  for_all_fast (i : Fin n) in 0...n do
    s := s + x[i]
  return s
```
```leanOutput forAllFastElab
fun n x =>
  (let s := 0;
    do
    let __s ←
      ForAllIn'.forAllIn' (0...n) s fun j h __s =>
          (let s := __s;
            let i := ⟨j, ⋯⟩;
            let s := s + x[i];
            pure s).run
    let s : Float64 := __s
    pure s).run : (n : ℕ) → Float64^[n] → Float64
```

`continue` is allowed; it ends the pass with the state as it is:

```lean
def oddSum (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in 0...n do
    if i % 2 = 0 then continue
    acc := acc + i
  return acc
```
```lean (name := oddSum)
#eval oddSum 10
```
```leanOutput oddSum
25
```

`break` and `return` are errors, and so is a loop in any monad other than `Id`:

```lean +error (name := noBreak)
def firstBig (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all i in 0...n do
    if i > 3 then break
    acc := acc + i
  return acc
```
```leanOutput noBreak
`for_all` does not support `break`; use `for` for early exit
```

```lean +error (name := noIO)
def printAll (n : Nat) : IO Unit := do
  for_all i in 0...n do
    IO.println i
```
```leanOutput noIO
`for_all` is currently supported only in pure `Id` do-blocks
```

For early exit or effects, use Lean's `for`. It is an ordinary loop, without the fold semantics
below.

# Ranges
%%%
tag := "loops-ranges"
%%%

A range `lo...hi` is a `Std.Rco`, the integers `lo ≤ i < hi`, visited in increasing order. It
is empty when `hi ≤ lo`:

```lean
def visit (lo hi : Nat) : Array Nat := Id.run do
  let mut seen := #[]
  for_all i in lo...hi do
    seen := seen.push i
  return seen
```
```lean (name := visit)
#eval (visit 2 6, visit 6 2)
```
```leanOutput visit
(#[2, 3, 4, 5], #[])
```

The counter can be `Nat`, `Int`, `UInt64`, `USize`, `Int64` or `Int32`. Each is a native loop
on the machine type; a `Nat` counter runs on a `UInt64` while it fits. An `Int` range may start
below zero:

```lean (name := intRange)
#eval Id.run do
  let mut acc : Int := 0
  for_all i in (-2 : Int)...3 do
    acc := acc + i
  return acc
```
```leanOutput intRange
0
```

## Tensor Indices

The binder `(i : Fin n)` over a `Nat` range with upper bound `n` hands out the index as a
`Fin n`, so `x[i]` needs no proof. The lower bound is free:

```lean
def diffs {n : Nat} (x : Float64^[n]) :
    Float64^[n] := Id.run do
  let mut y : Float64^[n] := 0
  for_all_fast (i : Fin n) in 1...n do
    y[i] := x[i] - x[i.val - 1]
  return y
```
```lean (name := diffs)
#eval diffs (⊞[1.0, 4, 9, 16] : Float64^[4])
```
```leanOutput diffs
[0.000000,3.000000,5.000000,7.000000]
```

The read `x[i.val - 1]` uses a `Nat` index; its bound follows from `i : Fin n`. The write
`y[i] := …` updates `y` in place when `y` is not shared ({ref "views"}[Updates and views]).
The upper bound of the range must be `n` itself:

```lean +error (name := finUpper)
def overrun {n : Nat} (x : Float64^[n]) :
    Float64 := Id.run do
  let mut s := 0
  for_all_fast (i : Fin n) in 0...(n + 1) do
    s := s + x[i]
  return s
```
```leanOutput finUpper
Application type mismatch: The argument
  h✝.right
has type
  j✝ < (0...n + 1).upper
but is expected to have type
  j✝ < n
in the application
  ⟨j✝, ⋯⟩
```

A matrix is two nested loops, one per index:

```lean
def matVecLoop {n m : Nat} (A : Float64^[n, m])
    (v : Float64^[m]) : Float64^[n] := Id.run do
  let mut y : Float64^[n] := 0
  for_all_fast (i : Fin n) in 0...n do
    let mut s := 0
    for_all_fast (j : Fin m) in 0...m do
      s := s + A[i, j] * v[j]
    y[i] := s
  return y

def A : Float64^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
def v : Float64^[3] := ⊞[1.0, 1, 1]
```
```lean (name := matVecLoop)
#eval matVecLoop A v
```
```leanOutput matVecLoop
[6.000000,15.000000]
```

## Stencils with `Idx64`

The binder `(i : Idx64 lo hi)` runs the loop on an `Int64` counter and hands out a machine
index of `[lo, hi)`. Shifted reads such as `u[i + 2]` are proved in bounds by `idx_bounds`, from
a size hypothesis in the signature. A three-point second difference:

```lean
def secondDiff (n : Nat) (hn : n + 2 < 2^63)
    (u : Float64^[n + 2]) : Float64^[n] := Id.run do
  let mut y : Float64^[n] := 0
  for_all_fast (i : Idx64 0 n) in 0...n do
    y[i] := u[i] - 2 * u[i + 1] + u[i + 2]
  return y
```
```lean (name := secondDiff)
#eval secondDiff 3 (by decide) ⊞[0.0, 1, 4, 9, 16]
```
```leanOutput secondDiff
[2.000000,2.000000,2.000000]
```

Without the hypothesis the range is not known to fit `Int64`, and the loop is rejected with a
message naming what is missing:

```lean +error (name := idxNoHyp)
def secondDiff' (n : Nat) (u : Float64^[n + 2]) :
    Float64^[n] := Id.run do
  let mut y : Float64^[n] := 0
  for_all_fast (i : Idx64 0 n) in 0...n do
    y[i] := u[i] - 2 * u[i + 1] + u[i + 2]
  return y
```
```leanOutput idxNoHyp
the range of the `Idx64` loop must fit the width: add a hypothesis that bounds it, such as `hn : n < 2^63` for the range `0...n`
n : ℕ
u : Float64^[n + 2]
y✝ : Float64^[n] := 0
j✝ : Int64
h✝ : j✝ ∈ IdxOf.rcoInt64 0 ↑n
y : Float64^[n] := __s✝
⊢ -2 ^ 63 ≤ 0 ∧ ↑n < 2 ^ 63
```

`Idx32` is the same at 32 bits. The binder `(i : Idx lo hi)` checks once at run time whether
the range fits `Int64` and needs no hypothesis. The index types themselves are covered in
{ref "index-types"}[Index types and shapes].

## Several Indices at Once

A range of hierarchical tuples, `0...h(n, m)`, runs over all pairs in row-major order, first
index outer. The pattern `h(i, j)` binds the components:

```lean (name := htupleRange)
#eval Id.run do
  let mut acc := #[]
  for_all h(i, j) in 0...h((2 : Nat), 3) do
    acc := acc.push (10 * i + j)
  return acc
```
```leanOutput htupleRange
#[0, 1, 2, 10, 11, 12]
```

Here `i` and `j` are `Nat`s. For tensor reads, the nested `Fin` loops above are simpler.

# What a Loop Computes
%%%
tag := "loops-spec"
%%%

A loop with state `s`, initial state `s₀` and body `s ← f i s` over `lo...hi` computes the left
fold `f (hi - 1) (… (f (lo + 1) (f lo s₀)) …)`. Each member of the range is visited exactly
once, in increasing order. The library states this as the law of the class behind each loop. For
`for_all` it is {name}`NumLean.LawfulFold.fold_eq_foldl`, over the enumeration `entries xs` of
the range; {name}`NumLean.LawfulFold` also says that `entries xs` lists every member once:

```lean (name := foldLaw)
#check @LawfulFold.fold_eq_foldl
```
```leanOutput foldLaw
@LawfulFold.fold_eq_foldl : ∀ {ρ : Type u_1} {α : outParam (Type u_2)} {d : outParam (Membership α ρ)}
  {inst : FoldEntries ρ α d} {inst_1 : Fold ρ} [self : LawfulFold ρ α d] {β : Type u_3} (xs : ρ) (init : β)
  (f : (a : α) → a ∈ xs → β → β), Fold.fold xs init f = List.foldl (fun acc a => f ↑a ⋯ acc) init (entries xs)
```

For `for_all_fast` over a `Nat` range, the enumeration is `List.range'`:

```lean (name := fastLaw)
#check @ForAllIn'.forAllIn'_rco_eq_foldl_range'
```
```leanOutput fastLaw
@ForAllIn'.forAllIn'_rco_eq_foldl_range' : ∀ {β : Type u_1} (xs : Std.Rco ℕ) (init : β) (F : ℕ → β → β)
  (f : (a : ℕ) → a ∈ xs → β → β),
  (∀ (a : ℕ) (ha : a ∈ xs) (s : β), f a ha s = F a s) →
    ForAllIn'.forAllIn' xs init f = List.foldl (fun s a => F a s) init (List.range' xs.lower (xs.upper - xs.lower))
```

These laws turn a loop into a statement at ℝ. A dot product written as a loop, generic in the
scalar ({ref "generic-code"}[Generic code]):

```lean
def dotLoop {R Rs : Type} [RealModelOps R Rs] {n : Nat}
    (x y : R^[n]) : R := Id.run do
  let mut s := 0
  for_all (i : Fin n) in 0...n do
    s := s + x[i] * y[i]
  return s
```

At ℝ it is the textbook sum. {name}`NumLean.Fold.finViewNat` views the range `0...n` as
`Fin n`, and the additive form of {name}`NumLean.Fold.FinRangeView.Lemmas.fold_eq_fin_prod`
turns the fold into a `Finset` sum:

```lean
theorem dotLoop_eq {n : Nat} (x y : ℝ^[n]) :
    dotLoop x y = ∑ i : Fin n, x[i] * y[i] := by
  simp only [dotLoop, Id.run_bind, Id.run_pure]
  rw [Fold.FinRangeView.Lemmas.fold_eq_fin_sum
    (Fold.finViewNat 0 n)]
  simp [Fold.finViewNat, Fold.FinRangeView.fromFin]
  rfl
```

A `for_all_fast` block is brought to its loop by the simp set `for_all_simp`, which removes the
`Id` wrappers of the `do` block:

```lean
def sumSquares (n : Nat) : Nat := Id.run do
  let mut s := 0
  for_all_fast i in 0...n do
    s := s + i * i
  return s

theorem sumSquares_eq (n : Nat) :
    sumSquares n = ∑ i ∈ Finset.range n, i * i := by
  simp only [sumSquares, for_all_simp]
  rw [ForAllIn'.forAllIn'_rco_eq_foldl_range'
    (F := fun i s => s + i * i) (hf := fun _ _ _ => rfl)]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp_all [List.range'_concat, Finset.sum_range_succ]
```

At `Float64` the loop adds in exactly this order, with one rounding per operation. The theorem at
ℝ says nothing about rounding; {ref "finite-precision"}[Finite precision] covers the error
bounds.

```lean (name := dotFloat)
#eval dotLoop (⊞[1.0, 2, 3] : Float64^[3]) ⊞[4.0, 5, 6]
```
```leanOutput dotFloat
32.000000
```

# `Fold` Without the Notation
%%%
tag := "loops-fold"
%%%

{name}`NumLean.Fold.fold` can be called directly, in term mode. The body receives the member,
its membership proof and the state:

```lean (name := foldDirect)
#eval Fold.fold ((2 : Nat)...6) #[] fun i _ acc =>
  acc.push i
```
```leanOutput foldDirect
#[2, 3, 4, 5]
```

{name}`NumLean.Fold` is a class over the range type, with {name}`NumLean.FoldEntries` holding
the reference enumeration. Besides the counter ranges and the tuple ranges, `for_all` has a fold
over a product range `(lo₁, lo₂)...(hi₁, hi₂)`, row-major:

```lean
def box : Std.Rco (Nat × Nat) := (0, 0)...(2, 3)
```
```lean (name := foldProd)
#eval Id.run do
  let mut acc := #[]
  for_all ij in box do
    acc := acc.push ij
  return acc
```
```leanOutput foldProd
#[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
```

`for_all_fast` has no instance for product ranges:

```lean +error (name := fastProd)
#eval Id.run do
  let mut acc := #[]
  for_all_fast ij in box do
    acc := acc.push ij
  return acc
```
```leanOutput fastProd
failed to synthesize
  ForAllIn' (Std.Rco (ℕ × ℕ)) (ℕ × ℕ) (Array (ℕ × ℕ)) Fold.instMembershipRcoProd

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
```

# What `for_all_fast` Guarantees
%%%
tag := "loops-fast"
%%%

`for_all_fast i in xs do body` elaborates to `ForAllIn'.forAllIn' xs init f`. The state type is
the type of the single mutable variable, or the nested `MProd` of several. The guarantees:

* *It is a left fold.* {name}`NumLean.LawfulForAllIn'` states that `forAllIn' xs init f` is
  `List.foldl` over the enumeration of `xs`. Over a counter range the enumeration is the increasing
  list of members, each once ({name}`NumLean.LawfulForAllIn'.entries_rco_nat` for `Nat`).
* *It is sequential.* One pass after another, in that order. Nothing is reordered or run
  on several threads.
* *It is pure.* The body is a function of the index, its membership proof and the state, and
  there is no early exit.
* *It is compiled as a counter loop.* Over `Std.Rco α` with a native step, with two to six
  mutable variables as unboxed components of a specialized loop.

The requirements are those of the notation: a pure `Id` block, no `break`, no `return`, and a
range with a `ForAllIn'` instance, which is `Std.Rco α` for the six counter types and the tuple
ranges `0...h(…)`. The binders `(i : Fin n)`, `(i : Idx64 lo hi)` and `(i : Idx lo hi)` all
expand to a loop over such a range.

NumLeanAD differentiates a `for_all_fast` loop through rules stated on `ForAllIn'.forAllIn'` over
`Std.Rco α`. This needs more than the notation:

* the range is a counter range `Std.Rco α` (with the `Fin n` binder, `0...n` is one); a loop
  over a tuple range is not covered;
* the loop has one or two mutable variables. With three or more, the derivative stops with
  `no rule for ForAllIn'.forAllIn'`; pack the extra variables into one variable of a product type;
* the loop is `for_all_fast`. A `for_all` loop is `Fold.fold`, for which NumLeanAD has no rule.

How the derivative is formed, and its side conditions, are in
{ref "ad-tensors-loops"}[Tensors, loops and side conditions].

# Loop or Whole-Tensor Operation
%%%
tag := "loops-vs-map"
%%%

A loop runs one scalar at a time, in the order written. A whole-tensor operation is one library
call. At `Float64` and `Float32`, `sum`, `dot` and `*ᵥ` choose by size between NumLean's loops and
kernels compiled to C; `map`, `zipWith` and `mapSum` run NumLean's loops, specialized to the
function ({ref "performance"}[Performance]). A faster backend reaches every caller of an
operation, never a hand-written loop. Where an operation exists, use it. The matrix-vector loop
above is `A *ᵥ v`:

```lean (name := matVecOp)
#eval A *ᵥ v
```
```leanOutput matVecOp
[6.000000,15.000000]
```

A sum of squares is a `mapSum`, not a loop with an accumulator:

```lean (name := mapSumOp)
#eval (⊞[1.0, 2, 3, 4] : Float64^[4]).mapSum fun t => t * t
```
```leanOutput mapSumOp
30.000000
```

A loop is the right tool when one pass depends on the previous one. NumLean has no prefix sum,
so a running sum is a loop:

```lean
def cumsum {n : Nat} (x : Float64^[n]) :
    Float64^[n] := Id.run do
  let mut y : Float64^[n] := 0
  let mut s := 0
  for_all_fast (i : Fin n) in 0...n do
    s := s + x[i]
    y[i] := s
  return y
```
```lean (name := cumsum)
#eval cumsum (⊞[1.0, 2, 3, 4] : Float64^[4])
```
```leanOutput cumsum
[1.000000,3.000000,6.000000,10.000000]
```

Horner's rule for `c₀ xⁿ⁻¹ + … + cₙ₋₁` is another recurrence:

```lean
def horner {n : Nat} (c : Float64^[n]) (x : Float64) :
    Float64 := Id.run do
  let mut p := 0
  for_all_fast (i : Fin n) in 0...n do
    p := p * x + c[i]
  return p
```
```lean (name := horner)
#eval horner (⊞[1.0, 2, 3] : Float64^[3]) 2.0
```
```leanOutput horner
11.000000
```

The other cases are index arithmetic, as in the stencil above, and sweeps whose passes read the
results of earlier ones, such as a tridiagonal solve. The rule is the same in every NumLean-based
library: kernels for whole-tensor work, loops for recurrences and index arithmetic.

```lean -show
end LoopsChapter
```
