import VersoManual
import NumLean
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean SciLean

#doc (Manual) "Interpolation" =>
%%%
tag := "interpolation"
%%%

SciLean builds a function through values given at strictly increasing nodes, then evaluates,
differentiates or integrates it. The functions live in the namespace `SciLean.Interp`, imported
with `SciLean`. This chapter covers the one-dimensional methods (nearest, linear, cubic spline,
polynomial), Chebyshev nodes, and rectangular grids in two dimensions.

SciPy's `PchipInterpolator`, `Akima1DInterpolator`, smoothing splines (`splrep`), scattered data
(`griddata`), radial basis functions and grids in more than two dimensions have no counterpart.

Interpolation differs from the other chapters of this part in one respect: building an interpolant
cannot fail, so there is no `Config`, `Status` or `Result` ({ref "conventions"}[Conventions]). An
interpolant is a structure that holds the data, and every call computes from the data again.

```lean -show
namespace InterpolationChapter
```

# Linear and Nearest
%%%
tag := "interpolation-linear"
%%%

The SciPy problem is `interp1d(x, y)` or `np.interp`: connect the points `(0, 0)`, `(1, 2)`,
`(3, 3)` by straight lines. The call is {name}`Interp.interp1D` with a {name}`Interp.Method`:

```lean
def lin :=
  Interp.interp1D .linear ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
```

The interpolant has a value, a derivative and an integral. The integral is exact up to rounding:

```lean (name := linEval)
#eval (lin.eval 2.0, lin.deriv 2.0, lin.integral 0.0 3.0)
```
```leanOutput linEval
(2.500000, 0.500000, 6.000000)
```

Outside the nodes the first or the last line continues. `np.interp` clamps to the end values
instead:

```lean (name := linExtra)
#eval (lin.eval (-1.0), lin.eval 4.0)
```
```leanOutput linExtra
(-2.000000, 3.500000)
```

At an interior node, and at the first node, the derivative is the slope to the right. At the last
node it is the slope to the left:

```lean (name := linDeriv)
#eval (lin.deriv 0.5, lin.deriv 1.0, lin.deriv 3.0)
```
```leanOutput linDeriv
(2.000000, 0.500000, 0.500000)
```

`nearest` gives the value of the nearest node, the left one on a tie, as
`interp1d(kind='nearest')`:

```lean (name := nearest)
#eval
  let p := Interp.interp1D .nearest
    ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
  (p.eval 0.5, p.eval 0.6, p.eval 2.0, p.eval 5.0)
```
```leanOutput nearest
(0.000000, 2.000000, 2.000000, 3.000000)
```

Values on an evenly spaced grid need only the two ends. {name}`Interp.Interp1D.uniform` computes
the nodes $`x_i = lo + i (hi - lo) / (n - 1)`; here they are `0, 1, 2`:

```lean (name := uniform)
#eval
  let ys : Float^[3] := ⊞[0.0, 1.0, 4.0]
  (Interp.Interp1D.uniform .linear 0.0 2.0 ys).eval 1.5
```
```leanOutput uniform
2.500000
```

The values can be tensors. Each node then holds a `Float^[2]`, and every component is
interpolated with the same nodes:

```lean (name := vecValues)
#eval
  let ys : (Float^[2])^[2] :=
    ⊞[⊞[0.0, 1.0], ⊞[10.0, 21.0]]
  (Interp.interp1D .linear ⊞[0.0, 1.0] ys).eval 0.5
```
```leanOutput vecValues
[5.000000,11.000000]
```

Pairs and complex numbers are not values: the value type must be storable in a real tensor. Pass a
pair as two tables, and a complex value as its real and imaginary parts in a `Float^[2]`.

## What Is Proved
%%%
tag := "interpolation-linear-spec"
%%%

The statements of `SciLean.Interpolation.Spec` are at `R := ℝ`, with values in a tensor `ℝ^[J]`;
`J := Unit` gives scalars. Every statement about nodes assumes `StrictMono (Nodes xs)`, the nodes
seen as a function `Fin n → ℝ`.

Every method passes through the data:

```lean (name := evalNode)
#check Interp.Interp1D.eval_node
```
```leanOutput evalNode
SciLean.Interp.Interp1D.eval_node {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ} (p : Interp.Interp1D ℝ (ℝ^[J]) n)
  (hx : StrictMono (Interp.Nodes p.nodes)) (i : Fin n) : p.eval p.nodes[i] = p.values[i]
```

Between two consecutive nodes, `linear` is the straight line through them:

```lean (name := evalLinear)
#check Interp.Interp1D.eval_linear
```
```leanOutput evalLinear
SciLean.Interp.Interp1D.eval_linear {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ} (xs : ℝ^[n]) (ys : ℝ^[J]^[n])
  (hx : StrictMono (Interp.Nodes xs)) (i j : Fin n) (hij : ↑i + 1 = ↑j) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j])
  (k : J) :
  ((Interp.interp1D Interp.Method.linear xs ys).eval x)[k] =
    Interp.Vals ys i k +
      (x - Interp.Nodes xs i) / (Interp.Nodes xs j - Interp.Nodes xs i) * (Interp.Vals ys j k - Interp.Vals ys i k)
```

For a function with $`‖f''‖ ≤ M` between the first and the last node, the error there is at most
$`h^2 M / 8`, where $`h` is the largest spacing ({name}`Interp.meshSize`). Outside the nodes there
is no bound:

```lean (name := linearError)
#check Interp.Interp1D.linear_error_le
```
```leanOutput linearError
SciLean.Interp.Interp1D.linear_error_le {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ} (xs : ℝ^[n])
  (hx : StrictMono (Interp.Nodes xs)) (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 2 f (Interp.span xs ⋯)) (M : ℝ)
  (hM : ∀ x ∈ Interp.span xs ⋯, ‖iteratedDeriv 2 f x‖ ≤ M) (x : ℝ) (hxx : x ∈ Interp.span xs ⋯) :
  ‖f x - (Interp.interp1D Interp.Method.linear xs (Interp.sample f xs)).eval x‖ ≤ Interp.meshSize xs ^ 2 / 8 * M
```

The bound is nearly attained. `sin` on $`[0, π]` at 11 evenly spaced nodes has $`h = π/10` and $`M = 1`.
The largest error at 1001 points, and the bound:

```lean
def pi : Float := 3.141592653589793

/-- The largest `|f x - g x|` at 1001 evenly spaced
points of `[a, b]`. -/
def maxErr (f g : Float → Float) (a b : Float) : Float :=
  let e : Float^[1001] := ⊞ k =>
    let x := a + (b - a) * k.toNat.toFloat / 1000
    Float.abs (f x - g x)
  e.maxEntry

/-- `f` at the 11 evenly spaced nodes of `[0, b]`. -/
def samples11 (f : Float → Float) (b : Float) :
    Float^[11] :=
  ⊞ i => f (b * i.toNat.toFloat / 10)
```
```lean (name := linSin)
#eval
  let ys := samples11 Float.sin pi
  let p := Interp.Interp1D.uniform .linear 0.0 pi ys
  (maxErr Float.sin p.eval 0 pi, (pi / 10) ^ 2 / 8)
```
```leanOutput linSin
(0.012160, 0.012337)
```

# Cubic Splines
%%%
tag := "interpolation-spline"
%%%

The SciPy problem is `CubicSpline(x, y, bc_type=…)`. The method is `.cubicSpline bc`, with a
{name}`Interp.BoundaryCondition` `bc`:

- `notAKnot`, the default, as in SciPy: the first two pieces are one cubic, and so are the last
  two.
- `natural`: the second derivative is zero at both ends.
- `clamped d0 dn`: the first derivatives at both ends are given.
- `periodic`: the first and second derivatives match between the two ends.

Samples of $`x^3` at `0, 1, 2, 3` separate them. A not-a-knot spline through four points is the
cubic itself, and so is the spline clamped with the true slopes `0` and `27`. The natural spline
forces $`s''(3) = 0`, which $`x^3` does not satisfy:

```lean
def xs : Float^[4] := ⊞[0.0, 1.0, 2.0, 3.0]
def ys : Float^[4] := ⊞[0.0, 1.0, 8.0, 27.0]

def nak := Interp.interp1D .cubicSpline xs ys
def nat := Interp.interp1D (.cubicSpline .natural) xs ys
def cla :=
  Interp.interp1D (.cubicSpline (.clamped 0.0 27.0)) xs ys
```
```lean (name := splineX3)
#eval (nak.eval 1.5, nat.eval 1.5, cla.eval 1.5)
```
```leanOutput splineX3
(3.375000, 3.150000, 3.375000)
```

The derivative at the right end, `27` for $`x^3`, and the integral over `[0, 3]`, $`81/4`:

```lean (name := splineDeriv)
#eval (nak.deriv 3.0, nat.deriv 3.0, cla.deriv 3.0,
       nak.integral 0 3, nat.integral 0 3)
```
```leanOutput splineDeriv
(27.000000, 21.800000, 27.000000, 20.250000, 20.700000)
```

For periodic data the first and the last value must be equal, and nothing checks it. `cos` on
$`[0, 2π]` at 11 nodes, periodic and not-a-knot. The periodic spline has the right slope `0` at
both ends and the smaller error:

```lean (name := periodic)
#eval
  let ys := samples11 Float.cos (2 * pi)
  let per := Interp.Interp1D.uniform
    (.cubicSpline .periodic) 0.0 (2 * pi) ys
  let nak := Interp.Interp1D.uniform
    .cubicSpline 0.0 (2 * pi) ys
  (per.deriv 0, per.deriv (2 * pi),
   maxErr Float.cos per.eval 0 (2 * pi),
   maxErr Float.cos nak.eval 0 (2 * pi))
```
```leanOutput periodic
(0.000000, 0.000000, 0.000426, 0.003485)
```

Evaluation outside the nodes does not wrap around: reduce the point to one period first.

## What Is Proved
%%%
tag := "interpolation-spline-spec"
%%%

For every boundary condition the spline is twice continuously differentiable between the first and
the last node, and a cubic on each piece. The theorem does not state that the boundary condition
holds:

```lean (name := splineSmooth)
#check Interp.Interp1D.cubicSpline_smooth
```
```leanOutput splineSmooth
SciLean.Interp.Interp1D.cubicSpline_smooth {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ}
  (bc : Interp.BoundaryCondition (ℝ^[J])) (xs : ℝ^[n]) (ys : ℝ^[J]^[n]) (hx : StrictMono (Interp.Nodes xs))
  (hn : 2 ≤ n) :
  ContDiffOn ℝ 2 (Interp.interp1D (Interp.Method.cubicSpline bc) xs ys).eval (Interp.span xs ⋯) ∧
    ∀ (i j : Fin n),
      ↑i + 1 = ↑j →
        ∃ c₀ c₁ c₂ c₃,
          ∀ x ∈ Set.Icc xs[i] xs[j],
            (Interp.interp1D (Interp.Method.cubicSpline bc) xs ys).eval x = c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃
```

Clamped with the exact end slopes, the spline of a function with $`‖f^{(4)}‖ ≤ M` is within
$`5/384 · h^4 M` of it (Hall and Meyer, 1976):

```lean (name := clampedError)
#check Interp.Interp1D.cubicSpline_clamped_error_le
```
```leanOutput clampedError
SciLean.Interp.Interp1D.cubicSpline_clamped_error_le {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ} (xs : ℝ^[n])
  (hx : StrictMono (Interp.Nodes xs)) (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 4 f (Interp.span xs ⋯)) (M : ℝ)
  (hM : ∀ x ∈ Interp.span xs ⋯, ‖iteratedDeriv 4 f x‖ ≤ M) (x : ℝ) (hxx : x ∈ Interp.span xs ⋯) :
  ‖f x -
        (Interp.interp1D
              (Interp.Method.cubicSpline
                (Interp.BoundaryCondition.clamped (derivWithin f (Interp.span xs ⋯) xs[⟨0, ⋯⟩])
                  (derivWithin f (Interp.span xs ⋯) xs[⟨n - 1, ⋯⟩])))
              xs (Interp.sample f xs)).eval
          x‖ ≤
    5 / 384 * Interp.meshSize xs ^ 4 * M
```

Its docstring says "Not proved yet". That is out of date: the theorem rests on the standard axioms
only.

```lean (name := clampedAxioms)
#print axioms Interp.Interp1D.cubicSpline_clamped_error_le
```
```leanOutput clampedAxioms
'SciLean.Interp.Interp1D.cubicSpline_clamped_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sin` on $`[0, π]` at 11 nodes, clamped with $`\sin' 0 = 1` and $`\sin' π = -1`, against the
bound, then the natural and the not-a-knot spline. The natural spline equals the clamped one here,
because $`\sin'' = 0` at both ends:

```lean (name := clampedSin)
#eval
  let ys := samples11 Float.sin pi
  let cla := Interp.Interp1D.uniform
    (.cubicSpline (.clamped 1.0 (-1.0))) 0.0 pi ys
  let nat := Interp.Interp1D.uniform
    (.cubicSpline .natural) 0.0 pi ys
  let nak := Interp.Interp1D.uniform .cubicSpline 0.0 pi ys
  (maxErr Float.sin cla.eval 0 pi, 5 / 384 * (pi / 10) ^ 4,
   maxErr Float.sin nat.eval 0 pi,
   maxErr Float.sin nak.eval 0 pi)
```
```leanOutput clampedSin
(0.000026, 0.000127, 0.000026, 0.000088)
```

No error bound is stated for `natural`, `notAKnot` or `periodic`.

# Chebyshev Interpolation
%%%
tag := "interpolation-chebyshev"
%%%

The SciPy problem is `BarycentricInterpolator` at Chebyshev points: one polynomial through samples
of a function that can be sampled anywhere. {name}`Interp.chebyshevNodes` gives the nodes of the
first kind on $`[a, b]`, increasing, and `.lagrange` the polynomial of degree less than `n` through
them, by the barycentric formula:

```lean (name := chebNodes)
#eval Interp.chebyshevNodes 5 0.0 1.0
```
```leanOutput chebNodes
[0.024472,0.206107,0.500000,0.793893,0.975528]
```

`exp` on $`[0, 1]` from 5 samples. The value at `0.5` and the integral, against
$`e^{1/2} = 1.648721` and $`e - 1 = 1.718282`:

```lean
def cx := Interp.chebyshevNodes 5 0.0 1.0
def cheb :=
  Interp.interp1D .lagrange cx (⊞ i => Float.exp cx[i])
```
```lean (name := chebExp)
#eval (cheb.eval 0.5, cheb.integral 0.0 1.0)
```
```leanOutput chebExp
(1.648721, 1.718282)
```

The nodes matter. Runge's function $`1/(1 + 25 x^2)` on $`[-1, 1]` from 30 samples: the
polynomial at evenly spaced nodes, the polynomial at Chebyshev nodes, and the not-a-knot spline at
evenly spaced nodes. The first is off by 334, the second by 0.005. For data that is not analytic
enough for one polynomial, the spline does better still:

```lean
def runge (x : Float) : Float := 1 / (1 + 25 * x * x)

def rx := Interp.chebyshevNodes 30 (-1.0) 1.0
def rungeCheb :=
  Interp.interp1D .lagrange rx (⊞ i => runge rx[i])

def rungeEven : Float^[30] :=
  ⊞ i => runge (-1 + 2 * i.toNat.toFloat / 29)
def rungeEq :=
  Interp.Interp1D.uniform .lagrange (-1.0) 1.0 rungeEven
def rungeSpline :=
  Interp.Interp1D.uniform .cubicSpline (-1.0) 1.0 rungeEven
```
```lean (name := runge)
#eval (maxErr runge rungeEq.eval (-1) 1,
       maxErr runge rungeCheb.eval (-1) 1,
       maxErr runge rungeSpline.eval (-1) 1)
```
```leanOutput runge
(333.939725, 0.005156, 0.001813)
```

## What Is Proved
%%%
tag := "interpolation-chebyshev-spec"
%%%

`.lagrange` computes Mathlib's `Lagrange.interpolate`, at every point, also outside the nodes:

```lean (name := evalLagrange)
#check Interp.Interp1D.eval_lagrange
```
```leanOutput evalLagrange
SciLean.Interp.Interp1D.eval_lagrange {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ} (xs : ℝ^[n]) (ys : ℝ^[J]^[n])
  (hx : StrictMono (Interp.Nodes xs)) (x : ℝ) (j : J) :
  ((Interp.interp1D Interp.Method.lagrange xs ys).eval x)[j] =
    Polynomial.eval x ((Lagrange.interpolate Finset.univ (Interp.Nodes xs)) fun i => ys[i][j])
```

The nodes are the textbook ones:

```lean (name := chebEq)
#check Interp.chebyshevNodes_eq
```
```leanOutput chebEq
SciLean.Interp.chebyshevNodes_eq (n : ℕ) (a b : ℝ) (i : Fin n) :
  (Interp.chebyshevNodes n a b)[i] = (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * ↑↑i + 1) * Real.pi / (2 * ↑n))
```

At `n` Chebyshev nodes, a function with $`‖f^{(n)}‖ ≤ M` on $`[a, b]` is matched within
$`(b - a)^n M / (2^{2n-1} n!)` on $`[a, b]`:

```lean (name := chebError)
#check Interp.Interp1D.lagrange_chebyshev_error_le
```
```leanOutput chebError
SciLean.Interp.Interp1D.lagrange_chebyshev_error_le {J : Type} {nJ : ℕ} [IndexType J nJ] (n : ℕ) (hn : 1 ≤ n) (a b : ℝ)
  (hab : a < b) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ (↑n) f (Set.Icc a b)) (M : ℝ)
  (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv n f x‖ ≤ M) (x : ℝ) (hx : x ∈ Set.Icc a b) :
  ‖f x -
        (Interp.interp1D Interp.Method.lagrange (Interp.chebyshevNodes n a b)
              (Interp.sample f (Interp.chebyshevNodes n a b))).eval
          x‖ ≤
    (b - a) ^ n / (2 ^ (2 * n - 1) * ↑n.factorial) * M
```

For `exp` on $`[0, 1]` with `n = 5`, $`M = e`. The measured error and the bound:

```lean (name := chebBound)
#eval (maxErr Float.exp cheb.eval 0 1,
       Float.exp 1 / (2 ^ 9 * 120))
```
```leanOutput chebBound
(0.000029, 0.000044)
```

# Two Dimensions
%%%
tag := "interpolation-2d"
%%%

The SciPy problem is `RegularGridInterpolator((x, y), values)` on a rectangular grid. The call is a
structure literal of {name}`Interp.Interp2D`, then {name}`Interp.Interp2D.eval`. `values[i, j]`
belongs to the point `(xs[i], ys[j])`. The method is applied in each direction, so `linear` gives
the bilinear interpolant, which reproduces $`xy`:

```lean
def bilinear : Interp.Interp2D Float Float 3 4 :=
  { method := .linear
    xs := ⊞[0.0, 1.0, 2.0]
    ys := ⊞[0.0, 1.0, 2.0, 3.0]
    values := ⊞ (i : Fin 3) (j : Fin 4) =>
      i.toNat.toFloat * j.toNat.toFloat }
```
```lean (name := bilinear)
#eval (bilinear.eval 0.5 1.5, bilinear.eval 1.25 2.5)
```
```leanOutput bilinear
(0.750000, 3.125000)
```

With `.cubicSpline`, the not-a-knot spline through 3 nodes is a parabola and through 4 nodes a
cubic, so $`x^2 y^3` is reproduced on this grid. At `(0.5, 1.5)` it is $`0.25 · 3.375 = 0.84375`:

```lean (name := bicubic)
#eval
  let p : Interp.Interp2D Float Float 3 4 :=
    { bilinear with
      method := .cubicSpline
      values := ⊞ (i : Fin 3) (j : Fin 4) =>
        i.toNat.toFloat ^ 2 * j.toNat.toFloat ^ 3 }
  p.eval 0.5 1.5
```
```leanOutput bicubic
0.843750
```

The specification is the construction itself: interpolate each column at `x`, then the results at
`y`:

```lean (name := eval2D)
#check Interp.Interp2D.eval_eq
```
```leanOutput eval2D
SciLean.Interp.Interp2D.eval_eq {J : Type} {nJ : ℕ} [IndexType J nJ] {n m : ℕ} (p : Interp.Interp2D ℝ (ℝ^[J]) n m)
  (x y : ℝ) :
  p.eval x y =
    (Interp.interp1D p.method p.ys ⊞ j => (Interp.interp1D p.method p.xs ⊞ i => p.values[(i, j)]).eval x).eval y
```

# What Does Not Carry Over to Float
%%%
tag := "interpolation-float"
%%%

The theorems describe exact arithmetic. At `Float` they hold up to rounding, with three
exceptions.

*Unsorted nodes are not detected.* Every theorem assumes strictly increasing nodes, and the program
does not check them. Unsorted nodes give silently wrong values, and a repeated node gives `NaN`:

```lean (name := unsorted)
#eval
  let ys := ⊞[0.0, 1.0, 4.0]
  let sorted := Interp.interp1D .linear ⊞[0.0, 1.0, 2.0] ys
  let unsorted := Interp.interp1D .linear
    ⊞[0.0, 2.0, 1.0] ⊞[0.0, 4.0, 1.0]
  let repeated :=
    Interp.interp1D .linear ⊞[0.0, 1.0, 1.0] ys
  (sorted.eval 1.5, unsorted.eval 1.5, repeated.eval 1.0)
```
```leanOutput unsorted
(2.500000, 3.000000, NaN)
```

The sorted data give `2.5` at `1.5`; the same points in another order give `3`. The check is the
user's:

```lean
def strictlyIncreasing {n : Nat} (xs : Float^[n]) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      i.val + 1 != j.val || xs[i] < xs[j]
```
```lean (name := check)
#eval (strictlyIncreasing ⊞[0.0, 2.0, 1.0],
       strictlyIncreasing ⊞[0.0, 1.0, 2.0])
```
```leanOutput check
(false, true)
```

*The barycentric weights of `.lagrange` can leave the `Float` range.* At `n` Chebyshev nodes on an
interval of length `L` this happens when $`(L/4)^n` passes about $`10^{±308}`, for `L = 1` at
`n = 600`. Away from the nodes the result is then `NaN`, and nothing reports it. At 100 nodes the
polynomial is fine:

```lean (name := overflow)
#eval
  let x100 := Interp.chebyshevNodes 100 0.0 1.0
  let x600 := Interp.chebyshevNodes 600 0.0 1.0
  let p100 := Interp.interp1D .lagrange x100
    (⊞ i => Float.exp x100[i])
  let p600 := Interp.interp1D .lagrange x600
    (⊞ i => Float.exp x600[i])
  (p100.eval 0.5, p600.eval 0.5)
```
```leanOutput overflow
(1.648721, NaN)
```

*Nothing is precomputed.* An interpolant stores only its data, so each call of `eval`, `deriv` or
`integral` pays the full cost: `O(log n)` for `nearest` and `linear`, `O(n)` for `cubicSpline` (a
tridiagonal solve), `O(n²)` for `lagrange`, and `O(n m)` for an `n` by `m` grid even with `linear`.
A spline evaluated at `k` points costs `O(n k)`. There is no form that solves once and evaluates
many times.

```lean -show
end InterpolationChapter
```
