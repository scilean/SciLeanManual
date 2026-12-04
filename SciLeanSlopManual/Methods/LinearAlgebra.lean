import VersoManual
import NumLean
import SciLean.LinearAlgebra
import SciLean.FiniteDifferences

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Linear Algebra" =>
%%%
tag := "linear-algebra"
%%%

The problems are those of SciPy's `scipy.linalg` and `scipy.sparse.linalg`: solve $`A x = b`,
minimize $`\|A x - b\|`, and find eigenvalues and singular values. SciLean's functions are in the
namespace `SciLean.LinearAlgebra`, imported with `SciLean.LinearAlgebra`:

:::table +header
*
  * Problem
  * SciLean
  * SciPy
*
  * general square system
  * {name}`LinearAlgebra.LU.factor`, {name}`LinearAlgebra.LU.solve`
  * `lu_factor`, `lu_solve`
*
  * symmetric positive definite system
  * {name}`LinearAlgebra.Cholesky.factor`, {name}`LinearAlgebra.Cholesky.solve`
  * `cho_factor`, `cho_solve`
*
  * triangular or tridiagonal system
  * {name}`LinearAlgebra.solveUpperTriangular`, {name}`LinearAlgebra.solveTridiagonal`
  * `solve_triangular`, `solve_banded`
*
  * least squares
  * {name}`LinearAlgebra.lstsq`, {name}`LinearAlgebra.lstsqMinNorm`
  * `lstsq`
*
  * eigenvalues, singular values
  * {name}`LinearAlgebra.schur`, {name}`LinearAlgebra.svd`
  * `eigvals`, `schur`, `svd`
*
  * eigenvalues of a large operator
  * {name}`LinearAlgebra.lanczos`, {name}`LinearAlgebra.arnoldi`
  * `eigsh`, `eigs`
*
  * large sparse or matrix-free system
  * {name}`LinearAlgebra.cg`, {name}`LinearAlgebra.gmres`
  * `sparse.linalg.cg`, `gmres`
:::

A matrix is `R^[I, J]`, a vector `R^[I]`, over any index types. The factorizations are plain loops
over dense storage, meant for matrices up to about `100 × 100`. They return an `Option`, `none`
when the matrix cannot be factored. The Krylov methods take the operator as a function `X → X` on any
state type, and return a {name}`LinearAlgebra.Result` with a {name}`LinearAlgebra.Status`
({ref "conventions-results"}[Options and outcomes]). Nothing panics.

```lean -show
namespace LinearAlgebraChapter
```

# Direct Solvers
%%%
tag := "linear-algebra-direct"
%%%

## LU
%%%
tag := "linear-algebra-lu"
%%%

The system below has a zero in the leading position, so Gaussian elimination needs a row exchange.
Its solution is $`(5/3, 2/3, -1/3)`:

```lean
def A : Float64^[3, 3] :=
  ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
def b : Float64^[3] := ⊞[1.0, 2.0, 3.0]
```
```lean (name := luSolve)
#eval (LinearAlgebra.LU.factor A).map
  fun f => LinearAlgebra.LU.solve f b
```
```leanOutput luSolve
(some [1.666667,0.666667,-0.333333])
```

{name}`LinearAlgebra.LU.factor` computes $`P A = L U` with partial pivoting, once; `solve` then
costs $`O(n^2)` per right-hand side. The factors and the determinant come from the same value:

```lean (name := luFactors)
#eval (LinearAlgebra.LU.factor A).map fun f =>
  (LinearAlgebra.LU.lower f, LinearAlgebra.LU.upper f,
   LinearAlgebra.LU.det f)
```
```leanOutput luFactors
(some ([1.000000,0.000000,0.000000]
[0.000000,1.000000,0.000000]
[0.500000,0.250000,1.000000], ([2.000000,1.000000,3.000000]
[0.000000,2.000000,1.000000]
[0.000000,0.000000,-0.750000], -3.000000)))
```

A singular matrix gives `none`, so the determinant `0` of a singular matrix is the `none` case.

The theorems in `SciLean/LinearAlgebra/DirectSpec.lean` are at `R := ℝ`
({ref "conventions-specs"}[Reading the specs]). A factorization that succeeds solves the system,
and it succeeds exactly on invertible matrices:

```lean (name := luSolveSpec)
#check LinearAlgebra.LU.mulVec_solve
```
```leanOutput luSolveSpec
SciLean.LinearAlgebra.LU.mulVec_solve {I : Type} {nI : ℕ} [IndexType I nI] (A : ℝ^[I, I]) (f : LinearAlgebra.LU ℝ I)
  (h : LinearAlgebra.LU.factor A = some f) (b : ℝ^[I]) : A *ᵥ f.solve b = b
```

```lean (name := luSomeSpec)
#check LinearAlgebra.LU.factor_isSome_iff
```
```leanOutput luSomeSpec
SciLean.LinearAlgebra.LU.factor_isSome_iff {I : Type} {nI : ℕ} [IndexType I nI] [Fintype I] [DecidableEq I]
  (A : ℝ^[I, I]) : (LinearAlgebra.LU.factor A).isSome = true ↔ IsUnit (Tensor.matrixEquiv A)
```

`Tensor.matrixEquiv` reads the tensor as a Mathlib `Matrix`, so that `IsUnit`, `det` and `PosDef`
are Mathlib's.

## Cholesky
%%%
tag := "linear-algebra-cholesky"
%%%

{name}`LinearAlgebra.Cholesky.factor` computes $`A = L L^T` for a symmetric positive definite
matrix. It reads only the lower triangle. With $`b = S \mathbf 1` the solution is $`\mathbf 1`:

```lean
def S : Float64^[3, 3] :=
  ⊞[[4.0, 2.0, 2.0], [2.0, 5.0, 3.0], [2.0, 3.0, 6.0]]
```
```lean (name := cholFactor)
#eval (LinearAlgebra.Cholesky.factor S).map fun c =>
  (c.l, LinearAlgebra.Cholesky.solve c ⊞[8.0, 10.0, 11.0])
```
```leanOutput cholFactor
(some ([2.000000,0.000000,0.000000]
[1.000000,2.000000,0.000000]
[1.000000,1.000000,2.000000], [1.000000,1.000000,1.000000]))
```

The factorization is also the test for definiteness: it returns `none` unless the matrix is positive
definite, and at ℝ, on a symmetric matrix, the test is exact:

```lean (name := cholSpec)
#check LinearAlgebra.Cholesky.factor_isSome_iff
```
```leanOutput cholSpec
SciLean.LinearAlgebra.Cholesky.factor_isSome_iff {I : Type} {nI : ℕ} [IndexType I nI] (A : ℝ^[I, I])
  (hA : (Tensor.matrixEquiv A).IsSymm) : (LinearAlgebra.Cholesky.factor A).isSome = true ↔ (Tensor.matrixEquiv A).PosDef
```

## Triangular and Tridiagonal Systems
%%%
tag := "linear-algebra-tridiagonal"
%%%

{name}`LinearAlgebra.solveLowerTriangular` and {name}`LinearAlgebra.solveUpperTriangular` read only
their triangle of a full square matrix. The packed triangular storage of
{ref "index-types-triangular"}[Triangular index types] has no solver.

{name}`LinearAlgebra.solveTridiagonal` is the Thomas algorithm, $`O(n)`. It takes the three
diagonals as vectors of length `n`; `lower[0]` and `upper[n-1]` are not read. The 1D Laplacian
`tridiag(-1, 2, -1)` with $`b = (1, 0, 0, 1)` has the solution $`(1, 1, 1, 1)`. The entries of the
right-hand side can be vectors, which solves for several right-hand sides in one pass; the second
components below form $`b = (0, 0, 0, 5)`, with the solution $`(1, 2, 3, 4)`:

```lean (name := tridiagMulti)
#eval LinearAlgebra.solveTridiagonal
  ⊞[0.0, -1, -1, -1] ⊞[2.0, 2, 2, 2]
  ⊞[-1.0, -1, -1, 0]
  (⊞[⊞[1.0, 0.0], ⊞[0.0, 0.0], ⊞[0.0, 0.0],
      ⊞[1.0, 5.0]] : (Float64^[2])^[4])
```
```leanOutput tridiagMulti
(some [[1.000000,1.000000],[1.000000,2.000000],[1.000000,3.000000],[1.000000,4.000000]])
```

The algorithm does not pivot. A zero in `diag[0]` gives `none`, although this system has the
solution $`(1, 1)`:

```lean (name := tridiagNoPivot)
#eval LinearAlgebra.solveTridiagonal
  ⊞[0.0, 1.0] ⊞[0.0, 1.0] ⊞[1.0, 0.0]
  (⊞[1.0, 1.0] : Float64^[2])
```
```leanOutput tridiagNoPivot
none
```

So the theorem about success, {name}`LinearAlgebra.solveTridiagonal_isSome_of_dominant`, asks for
strict diagonal dominance, not invertibility.

{name}`LinearAlgebra.solveCyclicTridiagonal` is the same with periodic corners.

# QR and Least Squares
%%%
tag := "linear-algebra-least-squares"
%%%

The line $`y = c_0 + c_1 t` through $`(0, 1)`, $`(1, 2)`, $`(2, 2)`, $`(3, 4)` in the least-squares
sense has $`c_0 = c_1 = 0.9`. The design matrix has the columns $`1` and $`t`:

```lean
def D : Float64^[4, 2] :=
  ⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]]
def y : Float64^[4] := ⊞[1.0, 2.0, 2.0, 4.0]
```
```lean (name := lineFit)
#eval LinearAlgebra.lstsq D y
```
```leanOutput lineFit
(some [0.900000,0.900000])
```

{name}`LinearAlgebra.lstsq` uses Householder QR. The factorization is also available:
{name}`LinearAlgebra.QR.factor` keeps $`Q` as reflectors, {name}`LinearAlgebra.QR.applyQT` applies
it without forming it, and {name}`LinearAlgebra.QR.q` and {name}`LinearAlgebra.QR.r` form the thin
factors. The diagonal of $`R` is not normalized to be positive.

A result of `lstsq` minimizes the residual, and `lstsq` succeeds exactly when the columns are
independent ({name}`LinearAlgebra.lstsq_isSome_iff`):

```lean (name := lstsqSpec)
#check LinearAlgebra.lstsq_isMin
```
```leanOutput lstsqSpec
SciLean.LinearAlgebra.lstsq_isMin {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]
  (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : LinearAlgebra.lstsq A b = some x) (y : ℝ^[J]) :
  ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖
```

## Rank Deficiency
%%%
tag := "linear-algebra-min-norm"
%%%

When the columns are dependent, the minimizer is not unique. NumPy's `lstsq` returns the one of
least norm, computed from the SVD; that is {name}`LinearAlgebra.lstsqMinNorm`. Its third argument
`rcond` is the relative cutoff for singular values, and `0` keeps every one above rounding. The
second column below is twice the first, and $`b` is the first column, so every $`x` with
$`x_0 + 2 x_1 = 1` fits exactly. The shortest one is $`(0.2, 0.4)`:

```lean
def Rk : Float64^[3, 2] :=
  ⊞[[1.0, 2.0], [2.0, 4.0], [3.0, 6.0]]
```
```lean (name := minNorm)
#eval
  let r :=
    LinearAlgebra.lstsqMinNorm Rk ⊞[1.0, 2.0, 3.0] 0
  (r.x, r.residualNorm, r.converged)
```
```leanOutput minNorm
([0.200000,0.400000], (0.000000, true))
```

The result is a {name}`LinearAlgebra.Result`, because the SVD iterates; check `converged`. It also
accepts a wide matrix, with fewer equations than unknowns, which `lstsq` rejects.

With `rcond ≤ 0`, the default tolerance and `.converged`, the result is the minimum-norm
minimizer:

```lean (name := minNormSpec)
#check LinearAlgebra.lstsqMinNorm_spec
```
```leanOutput minNormSpec
SciLean.LinearAlgebra.lstsqMinNorm_spec {I : Type} {nI : ℕ} [IndexType I nI] {J : Type} {nJ : ℕ} [IndexType J nJ]
  (A : ℝ^[I, J]) (b : ℝ^[I]) (rcond : ℝ) (cfg : LinearAlgebra.Config ℝ) (r : LinearAlgebra.Result ℝ (ℝ^[J]))
  (hr : LinearAlgebra.lstsqMinNorm A b rcond cfg = r) (hc : r.status = LinearAlgebra.Status.converged)
  (hrcond : rcond ≤ 0) (htol : cfg.tol ≤ 0) :
  (∀ (y : ℝ^[J]), ‖A *ᵥ r.x - b‖ ≤ ‖A *ᵥ y - b‖) ∧ ∀ (y : ℝ^[J]), ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ r.x - b‖ → ‖r.x‖ ≤ ‖y‖
```

# Eigenvalues and Singular Values
%%%
tag := "linear-algebra-eigen"
%%%

## Schur Form
%%%
tag := "linear-algebra-schur"
%%%

{name}`LinearAlgebra.schur` computes the real Schur form $`A = Q T Q^T` by the Francis double-shift
QR algorithm. {name}`LinearAlgebra.Schur.eigenvalues` reads the eigenvalues from the diagonal
blocks of $`T`, as a pair of real and imaginary parts. The companion matrix of
$`(λ - 1)(λ - 2)(λ - 3) = λ^3 - 6 λ^2 + 11 λ - 6`:

```lean
def C : Float64^[3, 3] :=
  ⊞[[0.0, 0.0, 6.0], [1.0, 0.0, -11.0], [0.0, 1.0, 6.0]]
```
```lean (name := schurCompanion)
#eval
  let s := LinearAlgebra.schur C
  (repr s.status, s.iterations, s.eigenvalues)
```
```leanOutput schurCompanion
(SciLean.LinearAlgebra.Status.converged, (6, ([1.000000,2.000000,3.000000], [0.000000,0.000000,0.000000])))
```

A complex pair is a `2 × 2` block of $`T`. A rotation by 90° with the eigenvalue `2` added has the
eigenvalues $`±i` and `2`:

```lean (name := schurRotation)
#eval
  let s := LinearAlgebra.schur
    (⊞[[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]]
      : Float64^[3, 3])
  (repr s.status, s.eigenvalues)
```
```leanOutput schurRotation
(SciLean.LinearAlgebra.Status.converged, ([0.000000,0.000000,2.000000], [1.000000,-1.000000,0.000000]))
```

The eigenvalues are not sorted. Check `status` first: after `.maxIter` the blocks need not have
their final form. With `.converged` and the default tolerance, the values are exactly the roots of
the characteristic polynomial, at ℝ:

```lean (name := schurSpec)
#check LinearAlgebra.schur_eigenvalues
```
```leanOutput schurSpec
SciLean.LinearAlgebra.schur_eigenvalues {I : Type} {nI : ℕ} [IndexType I nI] [Fintype I] [DecidableEq I] (A : ℝ^[I, I])
  (cfg : LinearAlgebra.Config ℝ) (s : LinearAlgebra.Schur ℝ I) (hs : LinearAlgebra.schur A cfg = s) (htol : cfg.tol ≤ 0)
  (hc : s.status = LinearAlgebra.Status.converged) :
  Polynomial.map (algebraMap ℝ ℂ) (Tensor.matrixEquiv A).charpoly =
    ∏ i,
      (Polynomial.X -
        Polynomial.C { re := Tensor.linearEquivFun s.eigenvalues.1 i, im := Tensor.linearEquivFun s.eigenvalues.2 i })
```

There are no eigenvectors: SciLean has neither `eig` nor `eigh`. For a symmetric matrix $`T` is
diagonal, so the columns of $`Q` are the eigenvectors. The 1D Laplacian `tridiag(-1, 2, -1)` of
size 3 has the eigenvalues $`2 - \sqrt 2`, `2`, $`2 + \sqrt 2`:

```lean
def T3 : Float64^[3, 3] :=
  ⊞[[2.0, -1.0, 0.0], [-1.0, 2.0, -1.0], [0.0, -1.0, 2.0]]
```
```lean (name := schurSym)
#eval
  let s := LinearAlgebra.schur T3
  (s.eigenvalues.1, s.q)
```
```leanOutput schurSym
([0.585786,2.000000,3.414214], [-0.500000,0.707107,-0.500000]
[-0.707107,-0.000000,0.707107]
[-0.500000,-0.707107,-0.500000])
```

Column `k` of `s.q` belongs to entry `k` of the eigenvalues. For a general matrix there is no
workaround in the library.

## SVD
%%%
tag := "linear-algebra-svd"
%%%

{name}`LinearAlgebra.svd` computes the thin $`A = U Σ V^T` by one-sided Jacobi, with the singular
values in nonincreasing order. {name}`LinearAlgebra.SVD.truncate` keeps the first `k` terms. On the
rank-one matrix `Rk` of the previous section, the second singular value is zero, and the truncation
to one term is the matrix itself:

```lean (name := svdTruncate)
#eval
  let s := LinearAlgebra.svd Rk
  (s.sigma, LinearAlgebra.SVD.truncate s 1)
```
```leanOutput svdTruncate
([8.366600,0.000000], [1.000000,2.000000]
[2.000000,4.000000]
[3.000000,6.000000])
```

At ℝ, the truncation of a converged decomposition computed with the default tolerance is the best
approximation of rank `k` in the spectral norm ({name}`LinearAlgebra.SVD.truncate_isMin`,
Eckart–Young), and {name}`LinearAlgebra.svd_sigma_eq_singularValues` identifies `sigma` with
Mathlib's singular values.

# Krylov Subspaces
%%%
tag := "linear-algebra-krylov"
%%%

For a large operator, {name}`LinearAlgebra.lanczos` (symmetric) and {name}`LinearAlgebra.arnoldi`
(general) build an orthonormal basis of the Krylov space $`\operatorname{span}\{b, A b, …,
A^{k-1} b\}` and the projected matrix. Its eigenvalues, the Ritz values, estimate eigenvalues of
$`A`. The operator is a function, never a matrix. The example is the negative 1D Dirichlet
Laplacian of `SciLean.FiniteDifferences`, a stencil kernel, with spacing `1`:

```lean
def negLap {n : ℕ} (u : Float64^[n]) : Float64^[n] :=
  -FinDiff.laplacian1D (.dirichlet 0 0) 1 u

def ones (n : ℕ) : Float64^[n] := Tensor.ofFn fun _ => 1

def ramp (n : ℕ) : Float64^[n] :=
  Tensor.ofFn fun i => i.1.toFloat + 1
```

Its eigenvalues on `n` points are $`4 \sin^2(k π / (2 (n + 1)))`, $`k = 1, …, n`
({name}`FinDiff.laplacian1D_eigen`). For `n = 20` the extreme ones are `0.022338` and `3.977662`.

{name}`LinearAlgebra.lanczosCoeffs` keeps only the tridiagonal coefficients, not the basis. After
five steps from $`b = (1, 2, …, 20)`, the extreme Ritz values approach the extreme eigenvalues from
inside, `0.037` against `0.022` and `3.625` against `3.978`. The interior ones are not yet close to
eigenvalues:

```lean (name := lanczos5)
#eval (LinearAlgebra.lanczosCoeffs (R := Float64) negLap
  (ramp 20) 5).ritzValues
```
```leanOutput lanczos5
[0.036711,0.446444,1.430014,2.643550,3.625100]
```

The real scalar is named at the call, `(R := Float64)`: the state type does not determine it.
{name}`LinearAlgebra.LanczosCoeffs.ritzValues` sorts the values.

On `n = 3`, the start vector $`(1, 0, 1)` lies in the span of two eigenvectors. Lanczos stops
after one step with a breakdown, and the Ritz values it has are exact eigenvalues, $`2 ∓ \sqrt 2`.
The third entry is padding, not an eigenvalue:

```lean (name := lanczosBreakdown)
#eval
  let c := LinearAlgebra.lanczosCoeffs (R := Float64)
    (negLap (n := 3)) ⊞[1.0, 0.0, 1.0] 3
  (c.steps, c.ritzSize, c.ritzValues)
```
```leanOutput lanczosBreakdown
(1, (2, [0.585786,3.414214,0.000000]))
```

At ℝ, Ritz values at a breakdown are eigenvalues of the operator
({name}`LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown`).

{name}`LinearAlgebra.arnoldi` takes the scalar `K` of the inner product instead, `(K := Float64)`
for a real state. Its Ritz values are pairs of real and imaginary parts, unsorted.
{name}`LinearAlgebra.arnoldi_relation` states $`A V_k = V_{k+1} \bar H_k` at ℝ, and
{name}`LinearAlgebra.arnoldi_orthonormal` the orthonormality of the basis.

# Iterative Solvers
%%%
tag := "linear-algebra-iterative"
%%%

## Conjugate Gradients
%%%
tag := "linear-algebra-cg"
%%%

SciPy's `cg(A, b)` takes a sparse matrix or a `LinearOperator`. {name}`LinearAlgebra.cg` takes a
function. $`-u'' = 1` on 20 points with zero boundary values has the solution
$`x_i = (i + 1)(20 - i) / 2`:

```lean
def cgRun : LinearAlgebra.Result Float64 (Float64^[20]) :=
  LinearAlgebra.cg (K := Float64) negLap (ones 20) 0
    { rtol := 1e-10, maxIter := 100 }
```
```lean (name := cgEval)
#eval (cgRun.x, cgRun.converged, cgRun.iterations,
  cgRun.matvecs)
```
```leanOutput cgEval
([10.000000,19.000000,27.000000,34.000000,40.000000,45.000000,49.000000,52.000000,54.000000,55.000000,55.000000,54.000000,52.000000,49.000000,45.000000,40.000000,34.000000,27.000000,19.000000,10.000000], (true, (10, 12)))
```

The fields are those of {ref "conventions-results"}[Options and outcomes]; `matvecs` counts the
initial and the final residual too. The right-hand side is symmetric, so the Krylov space has
dimension 10 and CG ends after 10 steps. {name}`LinearAlgebra.KrylovConfig` has no default
`maxIter`, since a general state has no dimension; `KrylovConfig.ofDim n` sets `10 * n`. The default
`rtol` is SciPy's `1e-5`.

The scalar `K` is named at the call because the state type does not fix it. For a complex state it
chooses between the real and the complex inner product
({ref "generic-code-complex"}[Complex states]); see {ref "linear-algebra-complex"}[below].

A sparse matrix is an operator through `*ᵥ` ({ref "indirect-sparse-csr"}[CSR matrices]). NumLean
has no sparse direct solver ({ref "indirect-sparse-missing"}[What is missing]), so CG and GMRES
are the solvers for sparse systems. The CSR form of the same Laplacian, from the dense matrix of
its stencil:

```lean
def lapCsr (n : ℕ) : CsrMatrix Float64 (Fin n) (Fin n) :=
  SparseMatrix.ofDense (-FinDiff.Stencil.toMatrix
    FinDiff.Stencil.secondCentral2 (.dirichlet 0 0) 1 n)
```
```lean (name := cgCsr)
#eval
  let L := lapCsr 20
  let r := LinearAlgebra.cg (K := Float64)
    (fun v => L *ᵥ v) (ones 20) 0
    { rtol := 1e-10, maxIter := 100 }
  (r.converged, r.iterations,
   decide (RNorm.rnorm (r.x - cgRun.x) < 1e-9))
```
```leanOutput cgCsr
(true, 10, true)
```

The last argument of `cg` is a preconditioner `M ≈ A⁻¹`. On the Laplacian plus the diagonal
$`\operatorname{diag}(i^2)`, the Jacobi preconditioner, division by the diagonal, cuts the steps:

```lean
def shifted (n : ℕ) : CsrMatrix Float64 (Fin n) (Fin n) :=
  SparseMatrix.ofDense
    (-FinDiff.Stencil.toMatrix
        FinDiff.Stencil.secondCentral2
        (.dirichlet 0 0) 1 n +
      ⊞ (i j : Fin n) =>
        if i = j then i.1.toFloat ^ 2 else 0)
```
```lean (name := cgJacobi)
#eval
  let S := shifted 40
  let d := S.diagonal
  let cfg : LinearAlgebra.KrylovConfig Float64 :=
    { rtol := 1e-10, maxIter := 400 }
  let plain := LinearAlgebra.cg (K := Float64)
    (fun v => S *ᵥ v) (ones 40) 0 cfg
  let jacobi := LinearAlgebra.cg (K := Float64)
    (fun v => S *ᵥ v) (ones 40) 0 cfg
    (fun r => r.zipWith (fun a b => a / b) d)
  (plain.iterations, jacobi.iterations, jacobi.converged)
```
```leanOutput cgJacobi
(49, 9, true)
```

The state need not be a vector. For the 2D Poisson problem it is the grid `Float64^[n, n]`, and
the operator is the five-point stencil. The right-hand side is made from a chosen solution `u8`, so
the answer is known:

```lean
def negLap2 {n : ℕ} (u : Float64^[n, n]) :
    Float64^[n, n] :=
  -FinDiff.laplacian2D (.dirichlet 0 0) 1 1 u

def u8 : Float64^[8, 8] :=
  ⊞ (i j : Fin 8) =>
    ROps.sin (i.1.toFloat + 1) * ROps.cos j.1.toFloat
```
```lean (name := cgGrid)
#eval
  let r := LinearAlgebra.cg (K := Float64) negLap2
    (negLap2 u8) 0 { rtol := 1e-12, maxIter := 640 }
  (r.converged, r.iterations,
   decide (RNorm.rnorm (r.x - u8) < 1e-10))
```
```leanOutput cgGrid
(true, 30, true)
```

{name}`LinearAlgebra.cgInPlace` and {name}`LinearAlgebra.gmresInPlace` take an operator that writes
into a buffer the solver owns, such as {name}`FinDiff.laplacian2DInPlace`, and allocate nothing per
step. {name}`LinearAlgebra.cgInPlace_eq` says they compute the same as the pure forms.

At ℝ, CG minimizes the energy norm of the error over the Krylov space
({name}`LinearAlgebra.cg_minimizes`), and terminates with the exact solution after at most
$`\dim X` steps when the tolerances are zero ({name}`LinearAlgebra.cg_finite_termination`). The
rate in the condition number:

```lean (name := cgErrorSpec)
#check LinearAlgebra.cg_error_le
```
```leanOutput cgErrorSpec
SciLean.LinearAlgebra.cg_error_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
  (hA : ∀ (u v : X), inner ℝ (A u) v = inner ℝ u (A v)) (μ L : ℝ) (hμ : 0 < μ)
  (hlow : ∀ (x : X), μ * norm₂ ℝ x ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ (x : X), inner ℝ x (A x) ≤ L * norm₂ ℝ x ^ 2)
  (b x0 xstar : X) (hstar : A xstar = b) (cfg : LinearAlgebra.KrylovConfig ℝ) (r : LinearAlgebra.Result ℝ X)
  (hr : LinearAlgebra.cg (⇑A) b x0 cfg = r) :
  LinearAlgebra.energyNorm A (r.x - xstar) ≤
    2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ r.iterations * LinearAlgebra.energyNorm A (x0 - xstar)
```

The state type is at the `Krylov` level of {ref "conventions-specs"}[Reading the specs], and sizes
are in `norm₂`.

## GMRES
%%%
tag := "linear-algebra-gmres"
%%%

{name}`LinearAlgebra.gmres` solves a general system. Nothing covers CG on a nonsymmetric operator.
On the rotation of the plane CG reports `.breakdown`, and GMRES solves it in two steps:

```lean
def rot (v : Float64^[2]) : Float64^[2] := ⊞[-v[1], v[0]]
def cfg50 : LinearAlgebra.KrylovConfig Float64 :=
  { rtol := 1e-10, maxIter := 50 }
```
```lean (name := rotCgGmres)
#eval
  let c := LinearAlgebra.cg (K := Float64) rot
    ⊞[1.0, 0.0] 0 cfg50
  let g := LinearAlgebra.gmres (K := Float64) rot
    ⊞[1.0, 0.0] 0 cfg50
  (repr c.status, g.x, repr g.status, g.iterations)
```
```leanOutput rotCgGmres
(SciLean.LinearAlgebra.Status.breakdown, ([0.000000,-1.000000], (SciLean.LinearAlgebra.Status.converged, 2)))
```

GMRES restarts every `restart` steps, `20` by default, to bound its memory. A small restart can
stagnate without an error. With `restart := 1` the rotation never improves:

```lean (name := gmresStagnate)
#eval
  let g := LinearAlgebra.gmres (K := Float64) rot
    ⊞[1.0, 0.0] 0 cfg50 (restart := 1)
  (g.x, repr g.status, g.iterations, g.residualNorm)
```
```leanOutput gmresStagnate
([0.000000,0.000000], (SciLean.LinearAlgebra.Status.maxIter, (50, 1.000000)))
```

At ℝ, without a preconditioner and without a restart within the run, the iterate minimizes the
residual over the Krylov space, for every status:

```lean (name := gmresSpec)
#check LinearAlgebra.gmres_minimizes
```
```leanOutput gmresSpec
SciLean.LinearAlgebra.gmres_minimizes {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] (A : X →ₗ[ℝ] X) (b x0 : X) (cfg : LinearAlgebra.KrylovConfig ℝ) (restart : ℕ)
  (r : LinearAlgebra.Result ℝ X) (hr : LinearAlgebra.gmres (⇑A) b x0 cfg (fun v => v) restart = r)
  (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
  r.x - x0 ∈ LinearAlgebra.krylov (⇑A) (b - A x0) r.iterations ∧
    ∀ y ∈ LinearAlgebra.krylov (⇑A) (b - A x0) r.iterations, norm₂ ℝ (b - A r.x) ≤ norm₂ ℝ (b - A (x0 + y))
```

## Complex States and `K`
%%%
tag := "linear-algebra-complex"
%%%

`Complex64^[n]` is a vector space over ℂ and, with twice the dimension, over ℝ. `K` picks which.
Multiplication by $`2 + i` is complex-linear. Over ℂ the Krylov space of $`b` contains the
solution after one step. Over ℝ, $`(2 + i) b` is not a real multiple of $`b`, and GMRES needs two:

```lean
def zb : Complex64^[2] :=
  ⊞[⟨1.0, 0.0⟩, ⟨0.0, 1.0⟩]
def mulC (z : Complex64^[2]) : Complex64^[2] :=
  (⟨2.0, 1.0⟩ : Complex64) • z
def cfgC : LinearAlgebra.KrylovConfig Float64 :=
  { rtol := 1e-12, maxIter := 10 }
```
```lean (name := complexK)
#eval
  let overC :=
    LinearAlgebra.gmres (K := Complex64) mulC zb 0 cfgC
  let overR :=
    LinearAlgebra.gmres (K := Float64) mulC zb 0 cfgC
  (overC.x, overC.iterations, overR.iterations)
```
```leanOutput complexK
([(0.400000, -0.200000),(0.200000, 0.400000)], (1, 2))
```

Both are correct. CG needs a Hermitian positive definite operator with `K := Complex64`, and a
real-symmetric one with `K := Float64`. The dense factorizations take only a real scalar
`[RealModelOps R Rs]`, and `Arnoldi.ritzValues` exists only for a real `K`.

# What Is Missing
%%%
tag := "linear-algebra-missing"
%%%

- No eigenvectors (`eig`, `eigh`). For a symmetric matrix, the `q` of `schur`, as above.
- No complex dense factorizations, and no Ritz values for a complex Arnoldi decomposition.
- No `inv`, `expm` or other matrix functions. An inverse is `LU.solve` against the columns of the
  identity.
- No sparse direct solver: CG and GMRES are the sparse solvers.
- No implicitly restarted Lanczos or Arnoldi (ARPACK's `eigsh`, `eigs`), and no reorthogonalization;
  see the next section.
- No banded solver beyond tridiagonal, and no BiCGSTAB or MINRES.

# What Does Not Carry Over to Float
%%%
tag := "linear-algebra-float"
%%%

All theorems above are at ℝ. The rank and pivot tests are exact there and numerical at `Float64`.

A pivot is rejected when it is at most machine precision times the largest entry. A badly scaled,
invertible matrix fails the test:

```lean (name := luScaled)
#eval (LinearAlgebra.LU.factor
  (⊞[[1e-20, 0.0], [0.0, 1.0]] : Float64^[2, 2])).isSome
```
```leanOutput luScaled
false
```

The opposite happens to `lstsq` on the rank-one `Rk`. At ℝ it is `none`; at `Float64` a diagonal
entry of $`R` is rounding noise just above the threshold, and the solution is huge:

```lean (name := lstsqNoise)
#eval LinearAlgebra.lstsq Rk ⊞[1.0, 0.0, 0.0]
```
```leanOutput lstsqNoise
(some [-962910103589896.250000,481455051794948.125000])
```

`lstsqMinNorm` cuts the small singular value and returns the minimum-norm minimizer:

```lean (name := minNormNoise)
#eval (LinearAlgebra.lstsqMinNorm Rk ⊞[1.0, 0.0, 0.0] 0).x
```
```leanOutput minNormNoise
[0.014286,0.028571]
```

A small residual does not mean a small error. The Hilbert matrix of size 6 has condition number
about $`1.5 \cdot 10^7`. With $`b = H \mathbf 1`, the residual of LU's solution is zero to the
printed digits, while its error is of the order of the condition number times machine precision.
Both are printed in units of machine precision:

```lean
def hilbert (n : ℕ) : Float64^[n, n] :=
  ⊞ (i j : Fin n) => 1 / (i.1.toFloat + j.1.toFloat + 1)
```
```lean (name := hilbert)
#eval
  let H := hilbert 6
  let b := H *ᵥ ones 6
  (LinearAlgebra.LU.factor H).map fun f =>
    let x := LinearAlgebra.LU.solve f b
    (RNorm.rnorm (H *ᵥ x - b) / ROps.machinePrec,
     RNorm.rnorm (x - ones 6) / ROps.machinePrec)
```
```leanOutput hilbert
some (0.000000, 3427391.034079)
```

Lanczos without reorthogonalization loses orthogonality once Ritz values converge. At ℝ, Lanczos
on a space of dimension 20 breaks down by step 20; at `Float64` the recurrence continues on
rounding noise, and 40 steps return every eigenvalue twice. The smallest and the largest:

```lean (name := lanczosGhosts)
#eval
  let v := (LinearAlgebra.lanczosCoeffs (R := Float64)
    negLap (ramp 20) 40).ritzValues
  (v[0], v[1], v[2], v[3], v[38], v[39])
```
```leanOutput lanczosGhosts
(0.022338, 0.022338, 0.088854, 0.088854, 3.977662, 3.977662)
```

The operator has each of these eigenvalues once. Keep `k` well below the dimension, or remove
duplicates by hand. `arnoldi` has the same trap: on `n` points use `k ≤ n`.

The solvers' `residualNorm` is recomputed from the returned `x`. The stopping test of CG and of a
GMRES cycle uses the residual of the recurrence, which can differ from it at `Float64`. Check
`residualNorm` when the residual matters.

```lean -show
end LinearAlgebraChapter
```
