import VersoManual
import SciLean.FiniteDifferences
import SciLean.ODE
import SciLean.LinearAlgebra

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Finite Differences and Conservation Laws" =>
%%%
tag := "finite-differences"
%%%

SciPy spreads this area over several places: `scipy.differentiate` for derivatives of functions,
`numpy.gradient` and `scipy.ndimage.laplace` for grid data, `scipy.sparse.diags` for the matrix of
a Laplacian. It has no tools for conservation laws. SciLean has one namespace, `SciLean.FinDiff`,
imported with `SciLean.FiniteDifferences`:

:::table +header
*
  * You have
  * You want
  * Function
*
  * points and a derivative order
  * the weights of the formula
  * {name}`FinDiff.fornberg`, {name}`FinDiff.Stencil.uniform`
*
  * a function `R → R`
  * one derivative with an error estimate
  * {name}`FinDiff.Derivatives.derivative`
*
  * a function `R^[I] → R` or `R^[I] → R^[J]`
  * gradient, Jacobian
  * {name}`FinDiff.Derivatives.gradient`, {name}`FinDiff.Derivatives.jacobian`
*
  * grid data `R^[n]` or `R^[n, m]`
  * a derivative at every node
  * {name}`FinDiff.Stencil.apply`, {name}`FinDiff.Stencil.applyAxis`
*
  * grid data
  * the Laplacian, or $`-u'' = f` solved
  * {name}`FinDiff.laplacian1D`, {name}`FinDiff.laplacian2D`, {name}`FinDiff.poisson1D`
*
  * cell averages
  * interface values (ENO, WENO)
  * {name}`FinDiff.reconstruct`
*
  * $`u_t + f(u)_x = 0`
  * the right-hand side for an ODE solver
  * {name}`FinDiff.rhs`, {name}`FinDiff.sspRK3`
:::

Everything is generic in the scalar, with `[RealModelOps R Rs]` ({ref "generic-code"}[Generic
code]). There is no grid type. Grid data is a tensor `R^[n]` with $`u_i = u(x_0 + i h)`, the
spacing `h` is an explicit argument, and what a stencil reads past the ends is a
{name}`FinDiff.Boundary`. Most functions take the method first, then the boundary, the spacing and
the data. Nothing panics: bad input such as `h = 0` gives `NaN`, only
{name}`FinDiff.Derivatives.derivative` has a status, and the linear solves return an `Option`.

```lean -show
namespace FiniteDifferencesChapter
```

# Stencils
%%%
tag := "finite-differences-stencils"
%%%

A {name}`FinDiff.Stencil` is a difference formula as data: integer offsets, weights for unit
spacing, the order $`m` of the derivative and the order of accuracy. It approximates $`u^{(m)}(x)`
by $`(\sum_j w_j\, u(x + o_j h)) / h^m`. {name}`FinDiff.Stencil.uniform` computes the weights for
given offsets. The one-sided four-point formula for the first derivative is third order:

```lean (name := uniformStencil)
#eval
  let s : FinDiff.Stencil Float64 4 :=
    FinDiff.Stencil.uniform #v[0, 1, 2, 3] 1
  (s.weights, s.order)
```
```leanOutput uniformStencil
([-1.833333,3.000000,-1.500000,0.333333], 3)
```

The weights come from Fornberg's recursion. {name}`FinDiff.fornberg` takes arbitrary distinct
points, not only grid offsets, and the point of evaluation need not be one of them. The first
derivative at `0` from the points `0`, `0.5`, `2`:

```lean (name := fornbergEval)
#eval
  FinDiff.fornberg (⊞[0.0, 0.5, 2.0] : Float64^[3]) 0 1
```
```leanOutput fornbergEval
[-2.500000,2.666667,-0.166667]
```

The usual formulas are named: `forward1`, `backward1`, `forward2`, `backward2`, `central2`,
`central4`, `secondCentral2` and `secondCentral4`. {name}`FinDiff.Stencil.applyAt` applies one to a
function. Halving `h` divides the error of `central2` by 4 and that of `central4` by 16. The errors
for $`\sin'(1)`, scaled by $`10^9`:

```lean
def sinError {k : Nat} (s : FinDiff.Stencil Float64 k)
    (h : Float64) : Float64 :=
  (s.applyAt Float.sin 1 h - Float.cos 1).abs * 1e9
```
```lean (name := stencilOrders)
#eval [0.1, 0.05, 0.025].map fun h =>
  (sinError FinDiff.Stencil.central2 h,
   sinError FinDiff.Stencil.central4 h)
```
```leanOutput stencilOrders
[(900053.698380, 1798.864878), (225097.821708, 112.529482), (56279.731425, 7.034662)]
```

## What Is Proved
%%%
tag := "finite-differences-stencils-spec"
%%%

The guarantees are in `SciLean/FiniteDifferences/StencilsSpec.lean`, at `R := ℝ`
({ref "conventions-specs"}[Reading the specs]). For distinct points, the Fornberg weights satisfy
the moment equations of an $`m`-th derivative, and {name}`FinDiff.fornberg_unique` says they are
the only weights that do:

```lean (name := fornbergMoments)
#check FinDiff.fornberg_moments
```
```leanOutput fornbergMoments
SciLean.FinDiff.fornberg_moments {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (hm : m < k)
  (hnodes : ∀ (i j : Fin k), nodes[i] = nodes[j] → i = j) (q : Fin k) :
  ∑ j, (FinDiff.fornberg nodes x₀ m)[j] * (nodes[j] - x₀) ^ ↑q = if ↑q = m then ↑m.factorial else 0
```

Every named stencil is its textbook formula:

```lean (name := central2Spec)
#check FinDiff.Stencil.central2_applyAt
```
```leanOutput central2Spec
SciLean.FinDiff.Stencil.central2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
  FinDiff.Stencil.central2.applyAt f x h = (f (x + h) - f (x - h)) / (2 * h)
```

The truncation error of a stencil from `uniform` is bounded by the $`k`-th derivative, with an
explicit constant:

```lean (name := uniformError)
#check FinDiff.Stencil.uniform_applyAt_error
```
```leanOutput uniformError
SciLean.FinDiff.Stencil.uniform_applyAt_error {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) (hmk : m < k)
  (hoff : ∀ (i j : Fin k), offsets[i] = offsets[j] → i = j) (f : ℝ → ℝ) (hf : ContDiff ℝ (↑k) f) (x h r M : ℝ)
  (hh : 0 < h) (hr : ∀ (j : Fin k), |↑offsets[j]| ≤ r) (hM : ∀ (y : ℝ), |y - x| ≤ r * h → |iteratedDeriv k f y| ≤ M) :
  |(FinDiff.Stencil.uniform offsets m).applyAt f x h - iteratedDeriv m f x| ≤
    (∑ j, |(FinDiff.Stencil.uniform offsets m).weights[j]| * |↑offsets[j]| ^ k / ↑k.factorial) * h ^ (k - m) * M
```

# Grid Data and Boundaries
%%%
tag := "finite-differences-grids"
%%%

{name}`FinDiff.Stencil.apply` applies a stencil at every node of `u : R^[n]`. Interior nodes get
the plain stencil sum. Near the ends, the {name}`FinDiff.Boundary` decides what the stencil reads:

- `periodic`: the data wraps around. The `n` nodes are one period, without the repeated end point.
- `dirichlet left right`: the values at the ghost nodes `-1` and `n`, just outside the grid.
- `neumann left right`: the derivatives at the end nodes `0` and `n - 1`.
- `oneSided`: no ghost values; the end nodes use a one-sided Fornberg stencil of the same order.

The central difference of $`u_i = i^2`, whose derivative is $`2 i`, under each:

```lean
def squares : Float64^[5] := ⊞[0.0, 1, 4, 9, 16]
```
```lean (name := boundaries)
#eval
  let d (bc : FinDiff.Boundary Float64) :=
    FinDiff.Stencil.central2.apply bc 1.0 squares
  [d .oneSided, d .periodic,
   d (.dirichlet 1 25), d (.neumann 0 8)]
```
```leanOutput boundaries
[[0.000000,2.000000,4.000000,6.000000,8.000000], [-7.500000,2.000000,4.000000,6.000000,-4.500000], [0.000000,2.000000,4.000000,6.000000,8.000000], [0.000000,2.000000,4.000000,6.000000,8.000000]]
```

The ghost values `1` and `25` are $`(-1)^2` and $`5^2`, and `0` and `8` are the true end slopes, so
three of the four are exact. `periodic` is wrong at the ends because the squares are not periodic.

The chapter {ref "index-types-integer"}[Integer Indices] writes a stencil by hand on a tensor
`R^[Idx (-1) (n + 1)]` that stores the ghost cells. The library does not use such tensors: the data
is `R^[n]`, and the boundary supplies the ghost values.

{name}`FinDiff.Stencil.applyAxis` differentiates `u : R^[n, m]` along one axis, all lines at once:

```lean (name := applyAxis)
#eval
  let u : Float64^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
  (FinDiff.Stencil.central2.applyAxis 0 .oneSided 1 u,
   FinDiff.Stencil.central2.applyAxis 1 .oneSided 1 u)
```
```leanOutput applyAxis
([3.000000,3.000000,3.000000]
[3.000000,3.000000,3.000000], [1.000000,1.000000,1.000000]
[1.000000,1.000000,1.000000])
```

At a node whose stencil stays on the grid, the result is the stencil sum, whatever the boundary:

```lean (name := applyInterior)
#check FinDiff.Stencil.apply_interior
```
```leanOutput applyInterior
SciLean.FinDiff.Stencil.apply_interior {k n : ℕ} (s : FinDiff.Stencil ℝ k) (bc : FinDiff.Boundary ℝ) (h : ℝ) (u : ℝ^[n])
  (i : Fin n) (j : Fin k → Fin n) (hj : ∀ (l : Fin k), ↑↑(j l) = ↑↑i + s.offsets[l]) :
  (s.apply bc h u)[i] = (∑ l, s.weights[l] * u[j l]) / h ^ s.derivative
```

# Derivatives of Functions
%%%
tag := "finite-differences-derivatives"
%%%

{name}`FinDiff.Derivatives.derivative` is Richardson extrapolation of a stencil with shrinking
steps. It returns a value, an error estimate and a {name}`FinDiff.Derivatives.Status`. The stencil
argument sets the order of the derivative; `secondCentral2` gives $`\sin''(1) = -\sin 1`:

```lean (name := derivSecond)
#eval
  let r := FinDiff.Derivatives.derivative Float.sin 1
    FinDiff.Stencil.secondCentral2
  (r.value, -Float.sin 1, r.status, r.evals)
```
```leanOutput derivSecond
(-0.841471, -0.841471, SciLean.FinDiff.Derivatives.Status.converged, 5)
```

{name}`FinDiff.Derivatives.gradient` and {name}`FinDiff.Derivatives.jacobian` apply one stencil per
coordinate, without extrapolation and without an error estimate. The chapter Root Finding uses them
as derivative oracles, for Newton's method ({ref "root-finding-newton-fd"}[Finite Differences
Instead]) and for systems ({ref "root-finding-systems-fd"}[The Jacobian by Finite Differences]).
Where NumLeanAD can differentiate the function, prefer it: it has no step to choose.

With extrapolation off (`levels := 0`) and a given step, the value is the plain central quotient,
and its error is the textbook bound:

```lean (name := derivSpec)
#check FinDiff.Derivatives.derivative_central2_error
```
```leanOutput derivSpec
SciLean.FinDiff.Derivatives.derivative_central2_error (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x h M : ℝ)
  (cfg : FinDiff.Derivatives.Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : 0 < h)
  (hM : ∀ (y : ℝ), |y - x| ≤ h → |iteratedDeriv 3 f y| ≤ M) :
  |(FinDiff.Derivatives.derivative f x FinDiff.Stencil.central2 cfg).value - deriv f x| ≤ h ^ 2 * M / 6
```

# Laplacians
%%%
tag := "finite-differences-laplacians"
%%%

{name}`FinDiff.laplacian1D` is the second difference $`(u_{i-1} - 2u_i + u_{i+1}) / h^2`, and
{name}`FinDiff.laplacian2D` the five-point sum of the second differences along both axes. Both have
the sign of $`+\Delta u`:

```lean (name := lap2D)
#eval FinDiff.laplacian2D (.dirichlet 0 0) 1 1
  (⊞[[0.0, 0, 0], [0, 1, 0], [0, 0, 0]] : Float64^[3, 3])
```
```leanOutput lap2D
[0.000000,1.000000,0.000000]
[1.000000,-4.000000,1.000000]
[0.000000,1.000000,0.000000]
```

The operator is also available as a dense matrix ({name}`FinDiff.Stencil.toMatrix`, for small
grids) and as the bands of a tridiagonal matrix ({name}`FinDiff.Stencil.tridiagonal`). Nonzero
boundary values are in neither: the operator is affine, and the matrix is its linear part.

## The Poisson Problem
%%%
tag := "finite-differences-poisson"
%%%

{name}`FinDiff.poisson1D` solves $`-u'' = f` with Dirichlet values by one tridiagonal solve. The
grid holds the `n` interior nodes, so on $`(0, 1)` the spacing is $`h = 1/(n + 1)`. For
$`f = \pi^2 \sin \pi x` the solution is $`\sin \pi x`. The error is measured in the discrete
$`L^1` norm $`h \sum_i |e_i|`, a whole-tensor reduction:

```lean
def piF : Float64 := 3.141592653589793

/-- The discrete L¹ norm `(∑ |xᵢ|) / n`. -/
def l1 {n : Nat} (x : Float64^[n]) : Float64 :=
  x.mapSum ROps.abs / n.toFloat

/-- `sin πx` at the `n` interior nodes of `(0, 1)`. -/
def sinInterior (n : Nat) : Float64^[n] :=
  let h := 1 / (n + 1).toFloat
  ⊞ i => Float.sin (piF * (i.val + 1).toFloat * h)

/-- The error of `poisson1D` for `-u'' = π² sin πx`. -/
def poissonError (n : Nat) : Float64 :=
  let s := sinInterior n
  let h := 1 / (n + 1).toFloat
  match FinDiff.poisson1D h ((piF * piF) • s) with
  | some u => l1 (u - s)
  | none => 0 / 0
```
```lean (name := poissonConv)
#eval [9, 19, 39, 79].map fun n => poissonError n * 1e6
```
```leanOutput poissonConv
[5798.420988, 1376.755244, 335.571182, 82.843648]
```

Each doubling of the grid divides the error by 4.

In 2D there is no direct solver. {name}`FinDiff.laplacian2DInPlace` is the operator for
{name}`LinearAlgebra.cgInPlace`, which needs a positive definite operator and so gets the negation.
The operator writes into the solver's buffer, so no grid is allocated per iteration
({ref "linear-algebra"}[Linear Algebra]). The exact solution of the problem below is the outer
product of two sines:

```lean
/-- `-Δu = 2π² sin πx sin πy` on the unit square, `u = 0`
on the boundary, by CG on `n × n` interior nodes. Returns
the error (scaled by `10⁶`) and the number of iterations. -/
def poisson2D (n : Nat) : Float64 × Nat :=
  let h := 1 / (n + 1).toFloat
  let s := sinInterior n
  let exact : Float64^[n, n] := ⊞ i j => s[i] * s[j]
  let r := LinearAlgebra.cgInPlace (K := Float64)
    (fun u dst => (-1 : Float64) •
      FinDiff.laplacian2DInPlace (.dirichlet 0 0) h h u dst)
    ((2 * piF * piF) • exact) 0
    { LinearAlgebra.KrylovConfig.ofDim (n * n) with
        rtol := 1e-10 }
  let err := (r.x - exact).mapSum ROps.abs / (n * n).toFloat
  (err * 1e6, r.iterations)
```
```lean (name := poisson2DEval)
#eval [poisson2D 15, poisson2D 31]
```
```leanOutput poisson2DEval
[(1474.813179, 1), (346.470805, 1)]
```

The error is again second order. CG needs one iteration because the right-hand side is an
eigenvector of the discrete Laplacian, as `laplacian1D_eigen` below says for each axis. A general
right-hand side needs about $`n` iterations.

## What Is Proved
%%%
tag := "finite-differences-laplacians-spec"
%%%

The guarantees are in `SciLean/FiniteDifferences/OperatorsSpec.lean`. The negative Dirichlet
Laplacian is symmetric positive definite, which is what CG needs:

```lean (name := posDef)
#check FinDiff.laplacian1D_neg_posDef
```
```leanOutput posDef
SciLean.FinDiff.laplacian1D_neg_posDef (n : ℕ) (h : ℝ) (hh : 0 < h) :
  (-Tensor.matrixEquiv (FinDiff.Stencil.secondCentral2.toMatrix (FinDiff.Boundary.dirichlet 0 0) h n)).PosDef
```

Its eigenvalues are the textbook ones, $`(4/h^2) \sin^2(k\pi / (2(n+1)))`:

```lean (name := eigen)
#check FinDiff.laplacian1D_eigen
```
```leanOutput eigen
SciLean.FinDiff.laplacian1D_eigen (n : ℕ) (h : ℝ) (hh : 0 < h) (k : Fin n) :
  ∃ v,
    v ≠ 0 ∧
      (-Tensor.matrixEquiv (FinDiff.Stencil.secondCentral2.toMatrix (FinDiff.Boundary.dirichlet 0 0) h n)).mulVec v =
        (4 / h ^ 2 * Real.sin ((↑↑k + 1) * Real.pi / (2 * (↑n + 1))) ^ 2) • v
```

At an interior node the second difference is second order, with the constant $`1/12`:

```lean (name := lapConsistent)
#check FinDiff.laplacian1D_consistent
```
```leanOutput lapConsistent
SciLean.FinDiff.laplacian1D_consistent {n : ℕ} (bc : FinDiff.Boundary ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (x₀ h M : ℝ)
  (hh : 0 < h) (hM : ∀ (y : ℝ), |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n]) (hu : ∀ (i : Fin n), u[i] = f (x₀ + ↑↑i * h))
  (i : Fin n) (hi₀ : 1 ≤ ↑i) (hi₁ : ↑i + 1 < n) :
  |(FinDiff.laplacian1D bc h u)[i] - iteratedDeriv 2 f (x₀ + ↑↑i * h)| ≤ h ^ 2 * M / 12
```

A result of `poisson1D` solves the discrete problem exactly, and for $`h \neq 0` there always is
one ({name}`FinDiff.poisson1D_isSome`):

```lean (name := poissonSpec)
#check FinDiff.poisson1D_spec
```
```leanOutput poissonSpec
SciLean.FinDiff.poisson1D_spec {n : ℕ} (h : ℝ) (f u : ℝ^[n]) (left right : ℝ)
  (hu : FinDiff.poisson1D h f left right = some u) :
  -FinDiff.laplacian1D (FinDiff.Boundary.dirichlet left right) h u = f
```

Nothing relates the discrete solution to the solution of $`-u'' = f`: the second-order error seen
above is not a theorem.

# ENO and WENO Reconstruction
%%%
tag := "finite-differences-weno"
%%%

Finite-volume schemes store cell averages $`\bar u_i` and need values at the cell interfaces.
{name}`FinDiff.reconstruct` computes, at the right interface $`i + 1/2` of every cell, the value
$`u^-` from the left and the value $`u^+` from the right. The method is a
{name}`FinDiff.Reconstruction`: `eno2`, `eno3`, `weno3`, `weno5` (Jiang–Shu) or `wenoZ5`. There is
no spacing argument; `dirichlet` gives the averages of the ghost cells.

On a jump, WENO5 picks the smooth side. The interface `3`, between the last `0` and the first `1`,
gets `0` from the left and `1` from the right:

```lean (name := wenoStep)
#eval FinDiff.reconstruct .weno5 (.dirichlet 0 1)
  (⊞[0.0, 0, 0, 0, 1, 1, 1, 1] : Float64^[8])
```
```leanOutput wenoStep
([0.000000,0.000000,-0.000000,0.000000,1.000000,1.000000,1.000000,1.000000], [0.000000,0.000000,-0.000000,1.000000,1.000000,1.000000,1.000000,1.000000])
```

The `-0.000000` is a rounding residue of the nonlinear weights: the weight of the substencil across
the jump is small, not zero. On smooth data the method has the order of the reconstruction on all
five cells. A line is reproduced exactly:

```lean (name := wenoLine)
#eval FinDiff.reconstruct .weno5 (.dirichlet (-1) 6)
  (⊞[0.0, 1, 2, 3, 4, 5] : Float64^[6])
```
```leanOutput wenoLine
([0.500000,1.500000,2.500000,3.500000,4.500000,5.500000], [0.500000,1.500000,2.500000,3.500000,4.500000,5.500000])
```

## What Is Proved
%%%
tag := "finite-differences-weno-spec"
%%%

The guarantees are in `SciLean/FiniteDifferences/ReconstructionSpec.lean`. They are stated on a
window of five cell averages `v : Fin 5 → ℝ`; {name}`FinDiff.reconstruct_periodic` says that
`reconstruct` computes {name}`FinDiff.windowValue` on the window around each cell. Every method
reproduces polynomials of degree below its substencil width:

```lean (name := windowPoly)
#check FinDiff.windowValue_poly
```
```leanOutput windowPoly
SciLean.FinDiff.windowValue_poly (method : FinDiff.Reconstruction ℝ)
  (hε :
    ∀ (ε : ℝ) (p : ℕ),
      method = FinDiff.Reconstruction.weno3 ε p ∨
          method = FinDiff.Reconstruction.weno5 ε p ∨ method = FinDiff.Reconstruction.wenoZ5 ε p →
        0 < ε)
  (p : Polynomial ℝ) (hp : p.natDegree < method.ghostCells) (v : Fin 5 → ℝ) (a h : ℝ) (hh : h ≠ 0)
  (hv : FinDiff.IsWindow v (fun y => Polynomial.eval y p) a h) :
  FinDiff.windowValue method v = Polynomial.eval (a + h) p
```

WENO5 is fifth order on smooth data:

```lean (name := weno5Order)
#check FinDiff.windowValue_weno5_order
```
```leanOutput weno5Order
SciLean.FinDiff.windowValue_weno5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f) (a : ℝ) :
  ∃ C h₀,
    0 < h₀ ∧
      ∀ (h : ℝ) (v : Fin 5 → ℝ),
        0 < h →
          h ≤ h₀ →
            FinDiff.IsWindow v f a h →
              |FinDiff.windowValue (FinDiff.Reconstruction.weno5 ε p) v - f (a + h)| ≤ C * h ^ 5
```

The constant `C` and the threshold `h₀` are existential, so the theorem gives no number for a given
grid. The WENO5 value lies between the values of its three substencils
({name}`FinDiff.windowValue_weno5_bounds`). That is the only statement about oscillations: no bound
on the overshoot at a discontinuity is proved.

# Conservation Laws
%%%
tag := "finite-differences-conservation"
%%%

The problem is a scalar conservation law $`u_t + f(u)_x = 0` on an interval. SciLean discretizes it
in space and leaves an ODE for a time integrator, the method of lines:

1. The equation is a {name}`FinDiff.ConservationLaw`: the flux $`f` and the speed $`f'`.
2. {name}`FinDiff.rhs` computes $`u_t = -(F_{i+1/2} - F_{i-1/2}) / h` with a
   {name}`FinDiff.Scheme`: `.weno rec` (finite-difference WENO with global Lax–Friedrichs
   splitting, WENO5 by default) or `.muscl lim flux` (limited slopes and a numerical flux, minmod
   and Rusanov by default).
3. {name}`FinDiff.cflStep` gives the step $`\mathrm{cfl} \cdot h / \max_i |f'(u_i)|`.
4. `ODE.solveFixedFinal` integrates with the tableau {name}`FinDiff.sspRK3` or
   {name}`FinDiff.sspRK2` ({ref "ode"}[ODEs]).

A numerical flux is a {name}`FinDiff.Flux`: `laxFriedrichs α`, `globalLaxFriedrichs` or `rusanov`.
{name}`FinDiff.Flux.eval` evaluates one. For Burgers' flux $`u^2/2` from the left state `1` to the
right state `0`, Rusanov uses the speed `1`, and Lax–Friedrichs with `α = 2` is more diffusive:

```lean
def advection : FinDiff.ConservationLaw Float64 :=
  ⟨fun u => u, fun _ => 1⟩
def burgers : FinDiff.ConservationLaw Float64 :=
  ⟨fun u => u * u / 2, fun u => u⟩
```
```lean (name := fluxEval)
#eval (FinDiff.Flux.rusanov.eval burgers 0 1 0,
       (FinDiff.Flux.laxFriedrichs 2).eval burgers 0 1 0)
```
```leanOutput fluxEval
(0.750000, 1.250000)
```

Nothing checks that `speed` is the derivative of `flux`.

## A Worked Example: Advection
%%%
tag := "finite-differences-advection"
%%%

Linear advection $`u_t + u_x = 0` on the periodic unit interval carries $`\sin 2\pi x` once around
in time `1`, so the exact solution at `t = 1` is the initial data. The solver is one function:

```lean
/-- `f` at the nodes `i / n` of the periodic unit
interval. -/
def sample (n : Nat) (f : Float64 → Float64) :
    Float64^[n] :=
  ⊞ i => f (i.val.toFloat / n.toFloat)

/-- Solves `u_t + f(u)_x = 0` on the periodic unit interval
until `t1`, by `scheme` and SSP-RK3 at the Courant number
`cfl`. -/
def solve {n : Nat} (law : FinDiff.ConservationLaw Float64)
    (scheme : FinDiff.Scheme Float64) (u0 : Float64^[n])
    (t1 cfl : Float64) :
    ODE.FinalResult Float64 (Float64^[n]) :=
  let h := 1 / n.toFloat
  let τ := FinDiff.cflStep law u0 h cfl
  ODE.solveFixedFinal
    (fun _ u => FinDiff.rhs law scheme .periodic h u)
    0 t1 u0 (t1 / τ).ceil.toUInt64.toNat
    (.custom FinDiff.sspRK3 3)
```

The error after one period, and the observed order $`\log_2(e_n / e_{2n})` from `n` to `2n`
nodes:

```lean
def advectionError (scheme : FinDiff.Scheme Float64)
    (cfl : Float64) (n : Nat) : Float64 :=
  let u0 := sample n fun x => Float.sin (2 * piF * x)
  l1 ((solve advection scheme u0 1 cfl).x - u0)

/-- Errors at `n = 50, …, 400` (scaled by `10⁶`), each
with the order observed from `n / 2`. -/
def convergence (scheme : FinDiff.Scheme Float64)
    (cfl : Float64) : List (Float64 × Float64) :=
  let es := [25, 50, 100, 200, 400].map
    (advectionError scheme cfl)
  (es.zip es.tail).map fun (a, b) =>
    (b * 1e6, Float.log2 (a / b))
```

MUSCL with minmod and the Rusanov flux at the Courant number `0.5`:

```lean (name := musclConv)
#eval convergence .muscl 0.5
```
```leanOutput musclConv
[(31790.068634, 1.258609), (9050.495353, 1.812507), (2499.293624, 1.856476), (672.821658, 1.893224)]
```

The order approaches 2. The limiter flattens the slopes at the two extrema of the sine, where the
scheme is locally first order, and that region shrinks with $`h`.

WENO5 at the same Courant number:

```lean (name := wenoConv)
#eval convergence .weno 0.5
```
```leanOutput wenoConv
[(55.924806, 3.837330), (5.624925, 3.313583), (0.660251, 3.090747), (0.081191, 3.023625)]
```

The observed order is 3, not 5. At a fixed Courant number the step is proportional to $`h`, and the
time error of SSP-RK3, $`O(\tau^3)`, dominates the spatial error. A ten times smaller step makes
the time error a thousand times smaller, at ten times the cost, and the fifth order appears:

```lean (name := wenoConvSmall)
#eval convergence .weno 0.05
```
```leanOutput wenoConvSmall
[(14.712941, 5.011335), (0.462476, 4.991564), (0.014918, 4.954273), (0.000526, 4.827187)]
```

## Mass and Total Variation
%%%
tag := "finite-differences-burgers"
%%%

Burgers' equation from $`u_0 = 1/2 + \sin 2\pi x` steepens into a shock at $`t = 1/(2\pi)`; at
`t = 0.3` the shock has formed. The mass $`h \sum_i u_i` is conserved, and the total variation
$`\sum_i |u_{i+1} - u_i|` must not grow. Both are reductions; the differences of neighbours are the
forward stencil with periodic wrap:

```lean
def mass {n : Nat} (u : Float64^[n]) : Float64 :=
  u.sum / n.toFloat

def variation {n : Nat} (u : Float64^[n]) : Float64 :=
  let du := FinDiff.Stencil.forward1.apply .periodic 1 u
  du.mapSum ROps.abs
```
```lean (name := burgersRun)
#eval
  let u0 := sample 200 fun x =>
    0.5 + Float.sin (2 * piF * x)
  let u := (solve burgers .muscl u0 0.3 0.5).x
  (mass u0, (mass u - mass u0) * 1e16,
   variation u0, variation u,
   (u0.minEntry, u0.maxEntry), (u.minEntry, u.maxEntry))
```
```leanOutput burgersRun
(0.500000, 4.440892, 4.000000, 3.828175, (-0.500000, 1.500000), -0.457574, 1.456513)
```

The library's {name}`FinDiff.totalVariation` is the same sum at ℝ, used in the theorems below; it
is not computable, so `variation` is its `Float64` counterpart.

The mass moved by $`4.4 \cdot 10^{-16}`, two units in the last place of `0.5`: it is conserved to
rounding. The variation dropped and the range shrank, as the shock dissipates the extrema.

A square wave advected once around shows the difference between the schemes. MUSCL stays in
$`[0, 1]`; WENO5 overshoots slightly, which no theorem excludes:

```lean (name := squareWave)
#eval
  let u0 := sample 100 fun x =>
    if 0.25 ≤ x ∧ x < 0.5 then 1 else 0
  let range (s : FinDiff.Scheme Float64) :=
    let u := (solve advection s u0 1 0.5).x
    (u.minEntry, u.maxEntry)
  (range .muscl, range .weno)
```
```leanOutput squareWave
((0.000000, 0.989845), -0.000340, 1.000351)
```

## What Is Proved
%%%
tag := "finite-differences-conservation-spec"
%%%

The guarantees are in `SciLean/FiniteDifferences/ConservationLawsSpec.lean`. With periodic
boundaries the fluxes telescope, for every law and every scheme:

```lean (name := periodicSum)
#check FinDiff.rhs_periodic_sum
```
```leanOutput periodicSum
SciLean.FinDiff.rhs_periodic_sum {n : ℕ} (law : FinDiff.ConservationLaw ℝ) (scheme : FinDiff.Scheme ℝ) (h : ℝ)
  (u : ℝ^[n]) : ∑ i, (FinDiff.rhs law scheme FinDiff.Boundary.periodic h u)[i] = 0
```

Every numerical flux is consistent, $`F(u, u) = f(u)` ({name}`FinDiff.Flux.eval_self`). A step of
SSP-RK3 is a convex combination of forward Euler steps, the Shu–Osher form:

```lean (name := ssp3Step)
#check FinDiff.sspRK3_step
```
```leanOutput ssp3Step
SciLean.FinDiff.sspRK3_step {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
  ODE.step (ODE.Method.custom FinDiff.sspRK3 3) f t h x =
    (1 / 3) • x +
      (2 / 3) •
        ODE.step ODE.Method.euler f (t + h / 2) h
          ((3 / 4) • x + (1 / 4) • ODE.step ODE.Method.euler f (t + h) h (ODE.step ODE.Method.euler f t h x))
```

So it keeps every convex bound that forward Euler keeps:

```lean (name := ssp3Tv)
#check FinDiff.sspRK3_step_tv
```
```leanOutput ssp3Tv
SciLean.FinDiff.sspRK3_step_tv {I : Type} {nI : ℕ} [IndexType I nI] (TV : ℝ^[I] → ℝ)
  (hadd : ∀ (x y : ℝ^[I]), TV (x + y) ≤ TV x + TV y) (hsmul : ∀ (c : ℝ) (x : ℝ^[I]), 0 ≤ c → TV (c • x) = c * TV x)
  (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (heuler : ∀ (s : ℝ) (x : ℝ^[I]), TV (ODE.step ODE.Method.euler f s h x) ≤ TV x)
  (x : ℝ^[I]) : TV (ODE.step (ODE.Method.custom FinDiff.sspRK3 3) f t h x) ≤ TV x
```

Forward Euler keeps the total variation for one scheme: the first-order scheme (`.muscl .none`)
with a Lax–Friedrichs flux whose speed bounds $`|f'|` everywhere, at a step with
$`\tau \alpha \le h` (Harten's lemma):

```lean (name := eulerTvd)
#check FinDiff.euler_tvd_laxFriedrichs
```
```leanOutput eulerTvd
SciLean.FinDiff.euler_tvd_laxFriedrichs {n : ℕ} (law : FinDiff.ConservationLaw ℝ)
  (hf : ∀ (x : ℝ), HasDerivAt law.flux (law.speed x) x) (α : ℝ) (hα : ∀ (x : ℝ), |law.speed x| ≤ α) (h τ : ℝ)
  (hh : 0 < h) (hτ : 0 ≤ τ) (hcfl : τ * α ≤ h) (u : ℝ^[n]) :
  FinDiff.totalVariation
      (ODE.step ODE.Method.euler
        (fun x x_1 =>
          FinDiff.rhs law (FinDiff.Scheme.muscl FinDiff.Limiter.none (FinDiff.Flux.laxFriedrichs α))
            FinDiff.Boundary.periodic h x_1)
        0 τ u) ≤
    FinDiff.totalVariation u
```

The two theorems together cover SSP-RK3 on that scheme. Nothing is proved about the stability of
WENO or of the limited MUSCL schemes, about convergence, or about entropy solutions.
{name}`FinDiff.cflStep_speed_le` states the CFL condition of the computed step, which is not a
stability result.

# What Is Missing
%%%
tag := "finite-differences-missing"
%%%

- Conservation laws are scalar and one-dimensional: no systems (Euler, shallow water), no
  characteristic decomposition, no 2D or 3D. {name}`FinDiff.rhs` takes `R^[n]`.
- Grids are uniform. {name}`FinDiff.fornberg` gives weights on any points, but no grid operator
  takes nonuniform nodes.
- {name}`FinDiff.Stencil.applyAxis` and {name}`FinDiff.laplacian2D` stop at `R^[n, m]`. There is no
  3D Laplacian.
- {name}`FinDiff.laplacian2D` takes one boundary for all four sides, so `dirichlet left right` puts
  the same values on both axes. The workaround is the sum that {name}`FinDiff.laplacian2D_eq`
  states, with a boundary per axis, for example periodic in `x` and Dirichlet in `y`:
  `secondCentral2.applyAxis 0 .periodic hx u + secondCentral2.applyAxis 1 (.dirichlet 0 0) hy u`.
- There is no adaptive time step: in the solver above `cflStep` is computed once, from the initial
  data, because `ODE.solveFixedFinal` takes a step count. A law whose speed grows needs the step
  recomputed in a user loop.
- {name}`FinDiff.poisson1D` is Dirichlet only. A Neumann or periodic problem goes through
  {name}`FinDiff.Stencil.tridiagonal` and the tridiagonal solvers of
  {ref "linear-algebra"}[Linear Algebra] by hand.

Compact (Padé) schemes, {name}`FinDiff.Compact.applyPeriodic` and
{name}`FinDiff.Compact.applyClosed`, give a higher order on the same width at the cost of one
tridiagonal solve per derivative. They are not covered here.

# What Does Not Carry Over to Float
%%%
tag := "finite-differences-float"
%%%

Every theorem above is at `R := ℝ`.

*Mass is conserved to rounding, not exactly.* `rhs_periodic_sum` says that the entries of the
right-hand side sum to `0`. At `Float64` the flux differences are rounded, so the sum is not `0`,
and the mass of the Burgers run moved. The drift grows with the number of steps.

*The step of a difference quotient is a trade-off.* The truncation error falls with `h`, the
rounding error grows like $`\epsilon / h`. `central2` on $`\sin` at `1`, errors scaled by
$`10^9`:

```lean (name := roundingStep)
#eval [1e-4, 1e-6, 1e-8, 1e-10].map fun h =>
  (FinDiff.Stencil.central2.applyAt Float.sin 1 h -
    Float.cos 1).abs * 1e9
```
```leanOutput roundingStep
[0.900430, 0.027717, 2.581230, 58.481036]
```

The automatic step of {name}`FinDiff.Derivatives.derivative` balances the two, and its error
estimate does not see all of the rounding error.

*`h = 0` gives `NaN` or an infinity.* Nothing checks the spacing. {name}`FinDiff.poisson1D` returns
`none` when $`h^2` underflows or overflows, which cannot happen at ℝ.

```lean -show
end FiniteDifferencesChapter
```
