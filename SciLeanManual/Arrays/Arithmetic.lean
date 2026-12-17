import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Arithmetic and Reductions" =>
%%%
tag := "arithmetic"
%%%

Arithmetic on tensors works on whole tensors. `x + y`, `c • x`, `A *ᵥ x` and `x.sum` are each one
call of a kernel on the packed storage, not a loop over entries written in Lean. Shapes are part of
the types, so an operation on mismatched shapes is rejected when the file is checked.

Every operation below is stated first at `ℝ`, where the tensors are exact, and then run at
`Float64`. The examples use these three tensors:

```lean -show
namespace ArithmeticChapter
```

```lean
def x : Float64^[3] := ⊞[1.0, 2, 3]
def y : Float64^[3] := ⊞[4.0, 5, 6]
def A : Float64^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
```

# Entry-wise Arithmetic
%%%
tag := "arithmetic-entrywise"
%%%

`+`, `-`, unary `-` and the scalar action `•` act entry by entry. At `ℝ`:

```lean
example {n : Nat} (x y : ℝ^[n]) (i : Fin n) :
    (x + y)[i] = x[i] + y[i] := by
  simp

example {n : Nat} (c : ℝ) (x : ℝ^[n]) (i : Fin n) :
    (c • x)[i] = c * x[i] := by
  simp
```

At `Float64` each entry is one rounded operation:

```lean (name := addSub)
#eval (x + y, x - y)
```
```leanOutput addSub
([5.000000,7.000000,9.000000], [-3.000000,-3.000000,-3.000000])
```

```lean (name := smulNeg)
#eval (2.0 • x, -x)
```
```leanOutput smulNeg
([2.000000,4.000000,6.000000], [-1.000000,-2.000000,-3.000000])
```

The result is written into the storage of the left operand when that storage is not shared, and
`-x` is `(-1) • x`. {ref "views"}[Updates and views] explains when an operation runs in place.
`Axpy.axpy a x y` is `a • x + y` as one kernel, updating `y`:

```lean (name := axpy)
#eval Axpy.axpy 2.0 x y
```
```leanOutput axpy
[6.000000,9.000000,12.000000]
```

The scalar of `•` must be the entry type. There is no entry-wise product `x * y` of two tensors:
`*` on tensors is not defined at all, because the matrix product has its own symbol `*ᵥ`.

```lean +error (name := noMul)
#eval x * y
```
```leanOutput noMul
failed to synthesize instance of type class
  HMul (Float64^[3]) (Float64^[3]) ?m.4

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The entry-wise product is a `zipWith`, the subject of the next section.

# Element-wise Functions
%%%
tag := "arithmetic-map"
%%%

{name}`Tensor.map` applies a scalar function to every entry, and {name}`Tensor.zipWith` combines
two tensors of the same shape entry by entry. At `ℝ`:

```lean
example {n : Nat} (x : ℝ^[n]) (i : Fin n) :
    (x.map fun v => ROps.exp v)[i] = Real.exp x[i] := by
  simp; rfl

example {n : Nat} (x y : ℝ^[n]) (i : Fin n) :
    (x.zipWith (fun a b => a * b) y)[i] = x[i] * y[i] := by
  simp
```

The scalar functions are those of {name}`ROps`: `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.sqrt`,
`ROps.abs`, and so on.

```lean (name := mapExp)
#eval x.map ROps.exp
```
```leanOutput mapExp
[2.718282,7.389056,20.085537]
```

```lean (name := zipMul)
#eval x.zipWith (fun a b => a * b) y
```
```leanOutput zipMul
[4.000000,10.000000,18.000000]
```

When the code is elaborated, the tactic `compile_map` translates the lambda to a kernel, together with
a proof that the kernel computes the lambda. A long tensor runs the kernel, as one launch over the
storage; a short one runs the same function in a Lean loop
({ref "performance-maps"}[Performance]). Scalars captured from the context become parameters of the
kernel:

```lean
def shift (c : Float64) (v : Float64^[3]) : Float64^[3] :=
  v.map (· + c)
```
```lean (name := shiftEval)
#eval shift 10 x
```
```leanOutput shiftEval
[11.000000,12.000000,13.000000]
```

The lambda may branch, and it may call functions defined elsewhere, which `compile_map` unfolds:

```lean
def posPart (t : Float64) : Float64 :=
  if t < 0 then 0 else t

def relu (v : Float64^[3]) : Float64^[3] :=
  v.map fun t => posPart t
```
```lean (name := reluEval)
#eval relu (shift (-2) x)
```
```leanOutput reluEval
[0.000000,0.000000,1.000000]
```

The kernel language has a fixed set of scalar functions. A lambda that needs another one, here
`ROps.tan`, is rejected:

```lean +error (name := mapTan)
def tanAll (v : Float64^[3]) : Float64^[3] :=
  v.map fun t => ROps.tan t
```
```leanOutput mapTan
could not synthesize default value for parameter 'c' using tactics
```
```leanOutput mapTan
compile_ofFn: unsupported scalar term
  Float.tan x✝[i]
The body of the function may use: `let`, `if`/`dite`, `+ - * /`, unary `-`, `x ^ n` (a literal `n : Nat`), `ROps.exp`/`log`/`sqrt`/`sin`/`cos`/`tanh`/`abs`/`min`/`max`, numeric literals, reads `x[t]` of captured tensors of scalars, and on indices `Fin.val`, `Fin.succ`, `Fin.castSucc`, `Fin.mk`, pairs and their projections, natural numbers with `+ - * / %`, comparisons, `¬ ∧ ∨`, folds `Fin.foldl`, small tensors of literal shapes; closed subterms are computed by the caller. Other definitions are unfolded.
```

Often the function has a supported form, here `ROps.sin t / ROps.cos t`. Otherwise `⊞ i => …` takes
any body, at the price of an index computation per entry and no kernel:

```lean
def tanAll₁ (v : Float64^[3]) : Float64^[3] :=
  v.map fun t => ROps.sin t / ROps.cos t

def tanAll₂ (v : Float64^[3]) : Float64^[3] :=
  ⊞ i => ROps.tan v[i]
```
```lean (name := tanEval)
#eval (tanAll₁ x, tanAll₂ x)
```
```leanOutput tanEval
([1.557408,-2.185040,-0.142547], [1.557408,-2.185040,-0.142547])
```

Complex tensors have the same functions; they are covered in {ref "scalars"}[Scalars].

# Reductions
%%%
tag := "arithmetic-reductions"
%%%

## Sums and Inner Products

{name}`Tensor.sum` adds all entries, of a tensor of any shape. {name}`Tensor.mapSum` adds `f x[i]`
without building the mapped tensor. {name}`Tensor.dot` is the inner product, which is also the
instance of `Inner`. At `ℝ`:

```lean
example {n : Nat} (x : ℝ^[n]) :
    x.sum = ∑ i : Fin n, x[i] :=
  Tensor.Lemmas.sum_eq_sum x

example {n : Nat} (x y : ℝ^[n]) :
    inner ℝ x y = ∑ i : Fin n, x[i] * y[i] := by
  rw [Tensor.Lemmas.inner_eq_sum_star]; rfl
```

```lean (name := sums)
#eval (x.sum, A.sum, x.mapSum fun v => v * v)
```
```leanOutput sums
(6.000000, 21.000000, 14.000000)
```

```lean (name := dots)
#eval (x.dot y, inner Float64 x y)
```
```leanOutput dots
(32.000000, 32.000000)
```

At `Float64` the sum is a left fold from `0` over the entries, in row-major order. The order is
visible when terms cancel. Here `0.1 + 0.2 + 0.3` is absorbed by `1e16` before `-1e16` cancels it:

```lean (name := sumOrder)
#eval (⊞[0.1, 0.2, 0.3, 1e16, -1e16] : Float64^[5]).sum
```
```leanOutput sumOrder
0.000000
```

The exact sum is `0.6`. The bounds on such rounding errors are in
{ref "finite-precision"}[Finite precision].

## Maximum and Minimum

{name}`Tensor.maxEntry` and {name}`Tensor.minEntry` are the largest and the smallest entry, and
{name}`Tensor.mapMax` is the largest `f x[i]`. They are defined for nonempty vectors only, of type
`Float64^[n + 1]`:

```lean (name := maxMin)
#eval (x.maxEntry, x.minEntry, x.mapMax fun v => -v)
```
```leanOutput maxMin
(3.000000, 1.000000, -1.000000)
```

A vector of length `n` is not enough, because `n` may be `0`:

```lean +error (name := maxEmpty)
def largest {n : Nat} (v : Float64^[n]) : Float64 :=
  v.maxEntry
```
```leanOutput maxEmpty
Application type mismatch: The argument
  v
has type
  Float64^[n]
but is expected to have type
  Float64^[?m.15 + 1]
in the application
  v.maxEntry
```

Code generic in the length takes `Float64^[n + 1]`. A matrix is first reshaped to a vector
(no copy; {ref "index-types"}[Index types and shapes]):

```lean (name := maxMatrix)
#eval (A.reshape h(6)).maxEntry
```
```leanOutput maxMatrix
6.000000
```

A `NaN` entry makes the result `NaN`. For finite entries the result is an entry and an upper bound
of all entries, a theorem that holds at `Float64` itself, because the maximum does not round:

```lean
example {n : Nat} (v : Float64^[n + 1])
    (hv : ∀ i : Fin (n + 1), ROps.IsFinite v[i])
    (i : Fin (n + 1)) :
    toReal v[i] ≤ toReal v.maxEntry :=
  Tensor.Lemmas.toReal_le_toReal_maxEntry v hv i
```

```lean (name := maxNaN)
#eval (⊞[1.0, 0.0 / 0.0, 3.0] : Float64^[3]).maxEntry
```
```leanOutput maxNaN
NaN
```

# Norms
%%%
tag := "arithmetic-norms"
%%%

The Euclidean norm of a tensor is `‖x‖₂` (`RNorm.rnorm x`), the square root of `⟪x, x⟫`, and its
square is `‖x‖₂²` (`RNorm.rnormSq x`), one `dot` without the root. At `ℝ` the norm is
Mathlib's norm:

```lean
example {n : Nat} (x : ℝ^[n]) :
    ‖x‖₂ = ‖x‖ := by
  simp [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ),
    norm₂_eq_norm]
```

At `Float64` the norm is a `Float64`:

```lean (name := rnorm)
#eval (‖x‖₂ : Float64)
```
```leanOutput rnorm
3.741657
```

`‖x‖` is not available on float tensors. Mathlib's `Norm` has values in `ℝ`, and a computed norm
cannot be a real number:

```lean +error (name := noNorm)
#check ‖x‖
```
```leanOutput noNorm
failed to synthesize instance of type class
  Norm (Float64^[3])

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

`norm₂ ℝ x` is the same Euclidean norm, defined from any `Inner ℝ` for statements; it is not
computable, and `LawfulRNormInner.rnorm_eq_norm₂` links it to `‖x‖₂`. Other norms (maximum, `ℓ¹`) are reductions: `v.mapMax ROps.abs` and
`v.mapSum ROps.abs`.

# Matrix Products
%%%
tag := "arithmetic-products"
%%%

`*ᵥ` is the matrix–vector, the vector–matrix and the matrix–matrix product. The notation is scoped
in the namespace `NumLean`. At `ℝ`:

```lean
example {n m : Nat} (A : ℝ^[n, m]) (x : ℝ^[m])
    (i : Fin n) :
    (A *ᵥ x)[i] = ∑ j : Fin m, A[i, j] * x[j] := by
  simp
```

```lean (name := matVec)
#eval (A *ᵥ x, ⊞[1.0, 2] *ᵥ A)
```
```leanOutput matVec
([14.000000,32.000000], [9.000000,12.000000,15.000000])
```

```lean (name := matMat)
#eval A *ᵥ A.transpose
```
```leanOutput matMat
[14.000000,32.000000]
[32.000000,77.000000]
```

The inner dimensions must agree, and a mismatch is a missing instance:

```lean +error (name := matMismatch)
#eval A *ᵥ A
```
```leanOutput matMismatch
failed to synthesize instance of type class
  VMul (Float64^[2, 3]) (Float64^[2, 3]) ?m.4

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

{name}`Tensor.transpose` copies the matrix. A product with a transposed operand needs no copy:
{name}`Tensor.conjTransposeMatMul` is `Aᴴ B` and {name}`Tensor.matMulConjTranspose` is `A Bᴴ`,
reading the operand through its layout. At a real scalar `ᴴ` is the transpose:

```lean (name := gram)
#eval A.conjTransposeMatMul A
```
```leanOutput gram
[17.000000,22.000000,27.000000]
[22.000000,29.000000,36.000000]
[27.000000,36.000000,45.000000]
```

{name}`Tensor.outer` is the outer product:

```lean
example {n m : Nat} (x : ℝ^[n]) (y : ℝ^[m])
    (i : Fin n) (j : Fin m) :
    (x.outer y)[i, j] = x[i] * y[j] := by
  simp
```
```lean (name := outer)
#eval x.outer y
```
```leanOutput outer
[4.000000,5.000000,6.000000]
[8.000000,10.000000,12.000000]
[12.000000,15.000000,18.000000]
```

Stacks of matrices are multiplied by {name}`Tensor.batchMatMul`, and by
{name}`Tensor.batchMatMulSharedLeft` and {name}`Tensor.batchMatMulSharedRight` when one factor is
the same for the whole stack. They are named functions and not `*ᵥ`, because `R^[S, I, J]` is also
a matrix over `S × (I × J)`. Products of slices without a copy are in {ref "views"}[Updates and
views].

# Log-Sum-Exp and Softmax
%%%
tag := "arithmetic-softmax"
%%%

At `ℝ`, `logsumexp x = log (∑ i, exp xᵢ)` and `softmax x i = exp xᵢ / ∑ j, exp xⱼ`:

```lean
example {n : Nat} (x : ℝ^[n + 1]) :
    x.logSumExp =
      Real.log (∑ i : Fin (n + 1), Real.exp x[i]) :=
  Tensor.Lemmas.logSumExp_eq x
```

The direct formulas overflow at `Float64` when an entry is large. {name}`Tensor.logSumExp` and
{name}`Tensor.softmax` subtract the maximum first; {name}`Tensor.logSumExpNaive` and
{name}`Tensor.softmaxNaive` do not:

```lean
def big : Float64^[3] := ⊞[1000.0, 1000, 999]
```
```lean (name := lseNaive)
#eval (big.logSumExpNaive, big.softmaxNaive)
```
```leanOutput lseNaive
(inf, [NaN,NaN,NaN])
```
```lean (name := lseShifted)
#eval (big.logSumExp, big.softmax)
```
```leanOutput lseShifted
(1000.861995, [0.422319,0.422319,0.155362])
```

The shifted versions need a nonempty vector, for the maximum.

# Functions Generic in Dimensions
%%%
tag := "arithmetic-generic-dims"
%%%

A function over tensors takes the dimensions as ordinary arguments. The types say how the shapes
fit together, and every call is checked against them. The residual norm `‖A v - b‖` of a linear
system:

```lean
def residual {n m : Nat} (A : Float64^[n, m])
    (b : Float64^[n]) (v : Float64^[m]) : Float64 :=
  ‖A *ᵥ v - b‖₂
```
```lean (name := residualEval)
#eval residual A ⊞[14.0, 30] x
```
```leanOutput residualEval
2.000000
```

The dimensions `n` and `m` are found from the arguments. A call with the right-hand side of the
wrong length fails:

```lean +error (name := residualMismatch)
#eval residual A x x
```
```leanOutput residualMismatch
Application type mismatch: The argument
  x
has type
  Float64^[3]
but is expected to have type
  Float64^[2]
in the application
  residual A x
```

Code generic in the scalar as well, written once for `Float64`, `Float32` and `ℝ`, is the subject
of {ref "generic-code"}[Generic code].

# No Broadcasting
%%%
tag := "arithmetic-broadcasting"
%%%

NumLean has no broadcasting. Both operands of `+` have the same type, and a vector is not
stretched to a matrix, nor a scalar to a vector:

```lean +error (name := noBroadcastRow)
#eval A + x
```
```leanOutput noBroadcastRow
failed to synthesize instance of type class
  HAdd (Float64^[2, 3]) (Float64^[3]) ?m.4

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

```lean +error (name := noBroadcastScalar)
#eval x + 1.0
```
```leanOutput noBroadcastScalar
failed to synthesize instance of type class
  OfScientific (Float64^[3])

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The replication is written out. A scalar offset is a map, and a row added to every row of a matrix
is a tensor built from a function:

```lean (name := bcScalar)
#eval x.map (· + 1.0)
```
```leanOutput bcScalar
[2.000000,3.000000,4.000000]
```

```lean (name := bcRow)
#eval (⊞ i j => A[i, j] + x[j] : Float64^[2, 3])
```
```leanOutput bcRow
[2.000000,4.000000,6.000000]
[5.000000,7.000000,9.000000]
```

There is no `axis` argument to the reductions either. Sums along one axis are products with a
vector of ones, one kernel each: `A *ᵥ 1` gives the row sums and `1 *ᵥ A` the column sums.

```lean (name := axisSums)
#eval (A *ᵥ (1 : Float64^[3]), (1 : Float64^[2]) *ᵥ A)
```
```leanOutput axisSums
([6.000000,15.000000], [5.000000,7.000000,9.000000])
```

```lean -show
end ArithmeticChapter
```
