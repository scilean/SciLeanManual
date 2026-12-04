import VersoManual
import SciLean.Optimization
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Introduction" =>
%%%
tag := "introduction"
%%%

This manual covers three Lean 4 libraries for numerical computing:

- *NumLean*: arrays whose shape is part of their type, scalar types, and the kernels that run
  whole-tensor operations as compiled C.
- *NumLeanAD*: derivatives. `∇ f` is the gradient of Mathlib's analysis, and `∇! f` is a program
  that computes it.
- *SciLean*: numerical methods (root finding, quadrature, interpolation, linear algebra,
  optimization, ODEs, finite differences), each with theorems about what it computes.

Their roles are those of NumPy, an AD tool and SciPy. The difference is that a program and the
statements about it live in one language, and the statements are proved.

The manual was written by AI agents, as the banner on every page says. Every code example and every
displayed output is checked by Lean when the manual is built.

```lean -show
namespace IntroChapter
```

# One Program, Two Readings
%%%
tag := "intro-generic"
%%%

A numerical function is written once, generic in the scalar type `R`:

```lean -show
section Binder
```
```lean
variable {R Rs : Type} [RealModelOps R Rs]
```
```lean -show
end Binder
```

`RealModelOps R Rs` says that `R` has the operations of the real numbers and that `Rs` stores
arrays of `R`. At `R := Float64` the function runs. At `R := ℝ` the same function is a
mathematical function, and its theorems are theorems of real analysis. A theorem at ℝ is about the
code that runs, not about a separate model of it.

The two readings differ by rounding. At ℝ the arithmetic is exact. At `Float64` every operation
rounds, and a result can be `NaN`. A theorem at ℝ says what the algorithm computes. It does not say
what one run at `Float64` returns, unless it is a rounding bound.

The binder is explained in {ref "generic-code"}[Generic code], the scalars in
{ref "scalars"}[Scalars], and the statements at ℝ in {ref "reasoning-real"}[Reasoning at ℝ].

# The Three Libraries
%%%
tag := "intro-libraries"
%%%

*NumLean* is the base of the other two. Its type `X^[I]` is a tensor with entries in `X`, indexed by
a finite type `I`: `Float64^[n, m]` is an `n × m` matrix of doubles. Arithmetic, reductions and maps
work on whole tensors. At `Float64` and `Float32` they run as loops of compiled Lean or as kernels
compiled to C, on several threads for large calls. At ℝ each operation has an exact specification,
and the basic operations have rounding bounds at the float types.

*NumLeanAD* depends on NumLean. The symbols `∂`, `∂>`, `<∂` and `∇` are defined at ℝ from Mathlib's
Fréchet derivative. Their `!` forms run NumLeanAD's engine, which rewrites the term rule by rule and
returns a program over `R`'s operations. Each rule is a proved theorem, and Lean's kernel checks
every derivation.

*SciLean* depends on NumLean, not on NumLeanAD. Its functions are generic in the scalar `R` and, where
the method allows, in the state type `X`. Each returns a result with a status, to be checked before
the result is used. A derivative enters a solver as a plain function, so a gradient from NumLeanAD
is passed in like any other. The theorems of an area are in its `Spec` files, at `R := ℝ`.

# An Example
%%%
tag := "intro-example"
%%%

For a symmetric positive definite matrix $`A` and a vector $`b`, the function

$$`f(x) = \tfrac12\, x^{\mathsf T} A x - b^{\mathsf T} x`

has the gradient $`\nabla f(x) = A x - b`, and its minimizer solves $`A x = b`. The function is
generic in `R`. The attribute `@[autodiff x]` generates its derivative rules
({ref "own-functions"}[Your own functions]):

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

@[autodiff x]
def energy {n : Nat} (A : R^[n, n]) (b x : R^[n]) : R :=
  x.dot (A *ᵥ x) / 2 - b.dot x
```

The gradient is computed by `∇!` ({ref "computing-derivatives"}[Computing derivatives]). It is an
ordinary definition, generic in `R`:

```lean
def energyGrad {n : Nat} (A : R^[n, n]) (b x : R^[n]) :
    R^[n] :=
  ∇! (x' := x), energy A b x'

def energyFg {n : Nat} (A : R^[n, n]) (b x : R^[n]) :
    R × R^[n] :=
  (energy A b x, energyGrad A b x)

end Generic
```

The body of `energyGrad` is the program the engine produced. It calls the reverse pass that the
attribute generated:

```lean (name := printGrad)
#print energyGrad
```
```leanOutput printGrad
def IntroChapter.energyGrad : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n, n] → R^[n] → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} A b x =>
  have x := energy.revDerivUpdate A b x;
  have dF := x.2;
  have dx := dF 1 0;
  dx
```

At `Float64` it agrees with the formula $`A x - b`. The tensors and `*ᵥ` are those of
{ref "tensors"}[Tensors] and {ref "arithmetic"}[Arithmetic and reductions]:

```lean
def A : Float64^[2, 2] := ⊞[[2.0, 1], [1, 3]]
def b : Float64^[2] := ⊞[1.0, 2]
def x₁ : Float64^[2] := ⊞[1.0, 1]
```
```lean (name := gradEval)
#eval (energyGrad A b x₁, A *ᵥ x₁ - b)
```
```leanOutput gradEval
([2.000000,2.000000], [2.000000,2.000000])
```

SciLean's {name}`Optim.minimize` takes the value and the gradient as one function
({ref "optimization"}[Optimization]). With the defaults it runs L-BFGS until the norm of the
gradient is at most `1e-8`:

```lean
def result : Optim.Result Float64 (Float64^[2]) :=
  Optim.minimize (energyFg A b) ⊞[0.0, 0.0]
```
```lean (name := resultStatus)
#eval (result.status, result.iterations)
```
```leanOutput resultStatus
(SciLean.Optim.Status.converged, 3)
```
```lean (name := resultX)
#eval (result.x, A *ᵥ result.x - b)
```
```leanOutput resultX
([0.200000,0.600000], [0.000000,0.000000])
```

The exact solution is $`x^* = (0.2, 0.6)`. The same code runs at `Float32`:

```lean (name := result32)
#eval
  let A : Float32^[2, 2] := ⊞[[2.0, 1], [1, 3]]
  let r := Optim.minimize (energyFg A ⊞[1.0, 2]) ⊞[0.0, 0.0]
  r.x
```
```leanOutput result32
[0.200000,0.600000]
```

Two theorems cover the example. The first says that `energyGrad` is the gradient of `energy`. It
is stated at any scalar with the laws of ℝ, where `∇` is the real gradient, and the proof runs the
engine on the right side ({ref "computing-derivatives-theorem"}[A program and its theorem]):

```lean
section Spec
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

theorem energyGrad_spec [ToReal R] [LawfulRealModelOps R]
    {n : Nat} (A : R^[n, n]) (b x : R^[n]) :
    energyGrad A b x = ∇ (x' := x), energy A b x' :=
  letI := rclikeOfOps R
  by unfold energyGrad; conv => rhs; autodiff

end Spec
```

The proof uses only Lean's standard axioms:

```lean (name := axiomsSpec)
#print axioms energyGrad_spec
```
```leanOutput axiomsSpec
'IntroChapter.energyGrad_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The second is SciLean's. At ℝ, a `.converged` result of {name}`Optim.minimize` with the `ftol` and
`xtol` tests off, which is the default, has a gradient of norm at most `gtol`
({ref "conventions-specs"}[Reading the specs]):

```lean (name := minimizeConverged)
#check Optim.minimize_converged
```
```leanOutput minimizeConverged
SciLean.Optim.minimize_converged {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
  [RNorm X ℝ] [LawfulRNormInner ℝ X] (fg : X → ℝ × X) (x0 : X) (method : Optim.Method ℝ) (cfg : Optim.Config ℝ)
  (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) (h : (Optim.minimize fg x0 method cfg).status = Optim.Status.converged) :
  NumLean.norm₂ ℝ (fg (Optim.minimize fg x0 method cfg).x).2 ≤ cfg.gtol
```

With `fg := energyFg A b` at ℝ and `A` symmetric, the two theorems give
$`\|A x - b\| \le 10^{-8}` for the returned `x`. For the run at `Float64` neither theorem says
anything: the status reports what the run saw ({ref "optimization-float"}[What does not carry over
to Float]).

```lean -show
end IntroChapter
```

# Proved, Tested, Trusted
%%%
tag := "intro-trust"
%%%

*Proved.* The theorems of the three libraries are stated at ℝ or at a scalar with the laws of ℝ.
At the commits this manual is built against, the sources of the three libraries contain no `sorry`
and no proof by `native_decide`. NumLean proves rounding bounds for its basic operations at the
float types ({ref "finite-precision"}[Finite precision]). SciLean has rounding bounds only for its
composite quadrature rules; the other solvers have theorems at ℝ only
({ref "conventions-specs-float"}[What does not carry over to Float]).

*Tested.* What happens at `Float64` beyond the proved bounds is tested: statuses, `NaN`s, the
accuracy of a run, the speed. NumLean's tests run its compiled kernels against the interpreter of
their semantics, bit for bit. SciLean's tests compare its results with reference values, most of
them from SciPy. NumLeanAD's tests check its derivatives, and its GradBench tests check the
gradients against the reference outputs of that benchmark suite. In this manual, every `#eval`
output is checked at each build.

*Trusted.* A Lean program that runs is trusted to execute Lean's semantics: the compiler, the C
compiler, and core's agreement of `Float` operations with its model of IEEE arithmetic. The accuracy
of the C library's elementary functions (`exp`, `sin`, …) is assumed, not proved. Beyond that,
NumLean lists what it trusts in `NumLean/TRUSTED.md` of its repository, one paragraph per group,
each with the docstring that states the assumption and the tests that pin it:

- the C generated from a kernel computes the reference semantics of the kernel
  (`Host.Compiled.trustedCall`);
- the pool of threads runs every group of a launch exactly once, so a parallel launch gives the
  sequential result;
- the `USize` loops behind the generic tensor operations compute their logical definitions;
- the byte-level storage `Buffer`, uninitialised memory, and the C `floor`, `ceil`, `round` and `fma`.

The trusted sites are listed by declaration in a generated file (`scripts/trusted_sites.txt`), and a
check fails when the list is out of date. The compiled code is trusted to run programs, not to
prove theorems: with `native_decide`, a wrong compiled result could prove `False`, so the libraries
do not use it.

# What Is Missing
%%%
tag := "intro-missing"
%%%

Each chapter says what the library lacks, with the workaround as code. The largest gaps are these.
NumLean has no broadcasting ({ref "arithmetic-broadcasting"}[No broadcasting]), and its sparse
matrices have no direct solver ({ref "indirect-sparse-missing"}[What is missing]). NumLeanAD has no
rules for some tensor operations (`sum`, `map`, `transpose`), no branches on the variable, and no
second derivatives ({ref "ad-limits"}[Limits]). SciLean has no constraints in optimization, no
implicit ODE methods, no eigenvectors, and finite differences only in 1D and 2D
({ref "optimization-missing"}[Optimization], {ref "linear-algebra-missing"}[Linear algebra],
{ref "finite-differences-missing"}[Finite differences]). SciLean's solvers have no derivative rules,
so a gradient through a solver is written by hand. Most theorems are at ℝ, and the float behaviour
of the solvers is tested, not proved.

# A Map of the Manual
%%%
tag := "intro-map"
%%%

{ref "setup"}[Setup] gives the lakefile, the compiler flags and the native code that `#eval` runs.

*{ref "part-arrays"}[Part I: Arrays]* covers NumLean, which the other parts build on:
{ref "tensors"}[Tensors], {ref "arithmetic"}[Arithmetic and reductions],
{ref "index-types"}[Index types and shapes], {ref "views"}[Updates and views], {ref "loops"}[Loops],
{ref "scalars"}[Scalars], {ref "generic-code"}[Generic code], {ref "reasoning-real"}[Reasoning at ℝ],
{ref "finite-precision"}[Finite precision], {ref "small-tensors"}[Small tensors],
{ref "indirect-sparse"}[Gather, scatter and sparse], {ref "performance"}[Performance] and
{ref "kernel-language"}[The kernel language].

*{ref "part-differentiation"}[Part II: Differentiation]* covers NumLeanAD:
{ref "derivatives"}[Derivatives] (the notation and its meaning),
{ref "computing-derivatives"}[Computing derivatives] (the `!` forms),
{ref "own-functions"}[Your own functions], {ref "ad-structures"}[Structures],
{ref "ad-tensors-loops"}[Tensors, loops and side conditions] and {ref "ad-limits"}[Limits].

*{ref "part-methods"}[Part III: Numerical methods]* covers SciLean in the order of SciPy's tutorial.
{ref "conventions"}[Conventions] explains results, oracles, states and how to read the theorems.
Each area chapter then states the problem, makes the call, checks the status, reads the theorem,
and shows what does not carry over to `Float64`: {ref "root-finding"}[Root finding],
{ref "quadrature"}[Quadrature], {ref "interpolation"}[Interpolation],
{ref "linear-algebra"}[Linear algebra], {ref "optimization"}[Optimization],
{ref "ode"}[Ordinary differential equations] and
{ref "finite-differences"}[Finite differences and conservation laws].

*{ref "part-examples"}[Part IV: Worked examples]* uses the three libraries together:
{ref "harmonic-oscillator"}[Harmonic oscillator], {ref "fitting"}[Fitting a model],
{ref "heat-equation"}[Heat equation by the method of lines],
{ref "parameter-ode"}[A parameter through an ODE] and {ref "ground-state"}[Ground state on a ring].

*{ref "appendices"}[Appendices]*: {ref "notation"}[Notation], {ref "errors"}[Reading error messages]
and {ref "class-map"}[Class map].
