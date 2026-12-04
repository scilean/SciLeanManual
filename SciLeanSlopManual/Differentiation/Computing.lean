import VersoManual
import NumLean
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD

#doc (Manual) "Computing Derivatives" =>
%%%
tag := "computing-derivatives"
%%%

The notation `∂`, `∂>`, `<∂` and `∇` of {ref "derivatives"}[Derivatives] states a derivative.
It does not compute one. Each form has a computing variant, written with `!`, that runs NumLeanAD's
engine and returns the derivative as a program. At a scalar `R` with only its operations, that
program is generic code over `R`, and it runs at `Float64` and `Float32`.

This chapter shows the `!` forms, the conv tactic `autodiff` behind them, gradients and pullbacks
as generic programs checked at `Float64`, the `assuming lawful` step that makes this possible, and
the pattern of a program together with its theorem.

```lean -show
namespace ComputingChapter
```

# The Computing Forms
%%%
tag := "computing-derivatives-forms"
%%%

| Form | Computes |
|---|---|
| `∂! (x := a), f x` | the derivative of `f` at `a` in the direction `1`, by forward mode |
| `∂! (x := a; da), f x` | the directional derivative `∂f a da`, by forward mode |
| `∂>! (x := a; da), f x` | the value and the directional derivative, `(f a, ∂f a da)` |
| `<∂! (x := a), f x` | the value and the pullback, `(f a, fun dy => (∂f a)† dy)` |
| `∇! (x := a), f x` | the gradient of a scalar function, the pullback at `1` |

Each `!` form is the plain form followed by `rewrite_by autodiff`. At ℝ, the plain gradient of
`x ↦ x²` is a term about `revFDeriv`:

```lean
section Real
set_default_scalar ℝ
variable (a : ℝ)
```
```lean (name := gradPlain)
#check ∇ (x := a), x * x
```
```leanOutput gradPlain
(revFDeriv ℝ (fun x => x * x) a).2 1 : ℝ
```

The computing form is arithmetic:

```lean (name := gradBang)
#check ∇! (x := a), x * x
```
```leanOutput gradBang
have dy₁ := a;
have dy₂ := a;
have dx := dy₁ + dy₂;
dx : ℝ
```

The two are the same term, one with its derivative computed:

```lean
example :
    (∇! (x := a), x * x) =
      ((∇ (x := a), x * x) rewrite_by autodiff) :=
  rfl
```

The `have`s are the engine's: the reverse pass names every intermediate cotangent. They are part
of the program and stay in a definition made from it.

`∂>!` gives the value and the tangent, and `<∂!` the value and the pullback:

```lean (name := fwdBang)
#check ∂>! (x := a; 1), x * x
```
```leanOutput fwdBang
have y₁ := a * a;
have y₂ := a + a;
(y₁, y₂) : ℝ × ℝ
```

```lean (name := revBang)
#check <∂! (x := a), x * x
```
```leanOutput revBang
have y₁ := a * a;
(y₁, fun dy =>
  have dy₁ := a * dy;
  have dy₂ := a * dy;
  have dx := dy₁ + dy₂;
  dx) : ℝ × (ℝ → ℝ)
```

With a typed variable and no point, `∂!` is the derivative function. Its direction is `1`, so the
variable must be the scalar:

```lean (name := derivFun)
#check ∂! (x : ℝ), x ^ 2
```
```leanOutput derivFun
fun x =>
  have y₂ := ↑2 * x ^ (2 - 1);
  y₂ : ℝ → ℝ
```

The engine does not simplify `2 - 1`. It rewrites derivatives, not arithmetic.

The body of every form is parsed at the precedence of `*` ({ref "derivatives-body"}[The body]).
A body with `+` or `-` goes in parentheses. This applies to the `!` forms below as well.

# The `autodiff` Conv Tactic
%%%
tag := "computing-derivatives-autodiff"
%%%

`autodiff` is a conv tactic. It brings `for_all_fast` loops to the engine's form, rewrites every
`revFDeriv` and `fwdFDeriv` in the term to the program the engine synthesizes, and tidies the
scalar arithmetic. Side conditions such as `x ≠ 0` are tried with the discharger `scalar_ne_zero`
({ref "ad-tensors-loops"}[Tensors, loops and side conditions]).

`t rewrite_by autodiff` applies it to a term. In a proof, `conv => lhs; autodiff` applies it to
one side of the goal, and the rest is ordinary algebra. The derivative of `x eˣ` is `eˣ (1 + x)`:

```lean
example :
    (∇ (x := a), Real.exp x * x) =
      Real.exp a * (1 + a) := by
  conv => lhs; autodiff
  ring
```

`autodiff` computes `fwdFDeriv` and `revFDeriv`, so it computes `∂>`, `<∂` and `∇`. It does not
compute `∂`, which at a scalar variable is Mathlib's `deriv`:

```lean (name := derivNotComputed)
#check (∂ (x := a), x * x) rewrite_by autodiff
```
```leanOutput derivNotComputed
deriv (fun x => x * x) a : ℝ
```

`∂!` is defined through forward mode, as the tangent of `∂>`, and is computed:

```lean (name := derivBangPoint)
#check ∂! (x := a), x * x
```
```leanOutput derivBangPoint
have y₂ := a + a;
y₂ : ℝ
```

```lean -show
end Real
```

# A Gradient as a Program
%%%
tag := "computing-derivatives-programs"
%%%

The least-squares objective of `A x ≈ b` and its gradient are

$$`f(x) = \tfrac12 \|A x - b\|^2, \qquad \nabla f(x) = A^{\mathsf T} (A x - b).`

A program for the gradient is generic in the scalar and takes only `[RealModelOps R Rs]`
({ref "generic-code"}[Generic code]). The default scalar is the variable `R`:

```lean
section Generic
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

def gradLsq {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R^[m] :=
  ∇! (x' := x), let r := A *ᵥ x' - b; r.dot r / 2
```

`gradLsq` is an ordinary definition. Its body is the program the engine produced, over `R`'s
operations only:

```lean (name := printGradLsq)
#print gradLsq
```
```leanOutput printGradLsq
def ComputingChapter.gradLsq : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n] → R^[m] → R^[m] :=
fun {R Rs} [RealModelOps R Rs] {n m} A b x =>
  have y₁ := A *ᵥ x;
  have y₁ := y₁ - b;
  have dr := 1 / 2;
  have dz := dr • y₁;
  have dy := dr • y₁;
  have dx := dz + dy;
  have dx := dx *ᵥ A;
  dx
```

The residual `r` is computed once. The cotangent of `r.dot r` is `r/2 + r/2`, one term per
operand of the product, and the transpose `Aᵀ` is the vector–matrix product `dx *ᵥ A`. No
transposed matrix is formed. The plain `∇` in the same definition is an error, since `R` is not a
real field ({ref "derivatives-generic"}[Derivatives at a generic scalar]).

The program runs at both float types. The hand derivative `(A x - b) *ᵥ A` gives the same numbers:

```lean
def A : Float64^[3, 2] := ⊞[[1.0, 0], [1, 1], [1, 2]]
def b : Float64^[3] := ⊞[1.0, 2, 4]
def x₀ : Float64^[2] := ⊞[0.5, 1]
```
```lean (name := gradLsqEval)
#eval (gradLsq A b x₀, (A *ᵥ x₀ - b) *ᵥ A)
```
```leanOutput gradLsqEval
([-2.500000,-3.500000], [-2.500000,-3.500000])
```

```lean (name := gradLsq32)
#eval
  let A : Float32^[3, 2] := ⊞[[1.0, 0], [1, 1], [1, 2]]
  gradLsq A ⊞[1.0, 2, 4] ⊞[0.5, 1]
```
```leanOutput gradLsq32
[-2.500000,-3.500000]
```

## Functions the Engine Does Not Know
%%%
tag := "computing-derivatives-unknown"
%%%

The engine differentiates the operations it has rules for: arithmetic, `dot`, `*ᵥ`, `•`, reads
`x[i]`, `⊞ i => …`, `logSumExp`, `exp`, `log`, `sqrt`, the trigonometric functions and
`for_all_fast` loops. It does not unfold a user's definition. The objective as its own function:

```lean
def lsq {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R :=
  let r := A *ᵥ x - b
  r.dot r / 2
```
```lean +error (name := noRuleLsq)
def gradLsq' {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R^[m] :=
  ∇! (x' := x), lsq A b x'
```
```leanOutput noRuleLsq
failed to transform
  revFDeriv R fun x' => lsq A b x'
data_synth: no rule for @lsq among the rules of NumLeanAD.HasRevFDerivUpdate, in
  lsq A b x'
```

`autodiff lsq in x`, or the attribute `@[autodiff x]` on `lsq`, generates the missing rule
({ref "own-functions"}[Your own functions]). The block also reports a second error, which
{ref "computing-derivatives-assuming"}[What assuming lawful does] explains.

Some library operations have no rule either: `mapSum`, `sum`, `map`, `zipWith` and
`RNorm.rnorm` among them. `mapSum` maps a kernel, so the definition takes the kernel binder
as well; the derivative still fails:

```lean +error (name := noRuleMapSum)
def gradSq [TensorKernelOps Rs R] {n : Nat}
    (x : R^[n]) : R^[n] :=
  ∇! (x' := x), x'.mapSum fun t => t * t
```
```leanOutput noRuleMapSum
failed to transform
  revFDeriv R fun x' => Tensor.mapSum (fun t => t * t) x' ⋯
data_synth: no rule for @Tensor.mapSum among the rules of NumLeanAD.HasRevFDerivUpdate, in
  Tensor.mapSum (fun t => t * t) x' ⋯
```

A sum of squares is written with `dot`, which has a rule:

```lean
def gradSumSq {n : Nat} (x : R^[n]) : R^[n] :=
  ∇! (x' := x), x'.dot x'
```

# Forward and Reverse Programs
%%%
tag := "computing-derivatives-jvp-vjp"
%%%

`∂>!` gives the value and the directional derivative in one forward pass. For `f` above, in the
direction `dx`, the directional derivative is `⟨A x - b, A dx⟩`:

```lean
def jvpLsq {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x dx : R^[m]) : R × R :=
  ∂>! (x' := x; dx), let r := A *ᵥ x' - b; r.dot r / 2
```
```lean (name := printJvp)
#print jvpLsq
```
```leanOutput printJvp
def ComputingChapter.jvpLsq : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n] → R^[m] → R^[m] → R × R :=
fun {R Rs} [RealModelOps R Rs] {n m} A b x dx =>
  have y₁ := A *ᵥ x;
  have y₂ := A *ᵥ dx;
  have y₁ := y₁ - b;
  have y₁_1 := y₁.dot y₁;
  have y₂ := y₁.dot y₂ + y₂.dot y₁;
  have y₁ := y₁_1 / 2;
  have y₂ := y₂ / 2;
  (y₁, y₂)
```

In the first unit direction it gives `f(x₀) = 1.375` and the first entry of the gradient:

```lean (name := jvpEval)
#eval jvpLsq A b x₀ ⊞[1.0, 0]
```
```leanOutput jvpEval
(1.375000, -2.500000)
```

`<∂!` gives the value and the pullback. The residual map `x ↦ A x - b` has the pullback
`dy ↦ Aᵀ dy`. Its body has a `-`, so it is in parentheses:

```lean
def vjpRes {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R^[n] × (R^[n] → R^[m]) :=
  <∂! (x' := x), (A *ᵥ x' - b)
```
```lean (name := printVjp)
#print vjpRes
```
```leanOutput printVjp
def ComputingChapter.vjpRes : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n m : ℕ} → R^[n, m] → R^[n] → R^[m] → R^[n] × (R^[n] → R^[m]) :=
fun {R Rs} [RealModelOps R Rs] {n m} A b x =>
  have y₁ := A *ᵥ x;
  have y₁ := y₁ - b;
  (y₁, fun dy =>
    have dx := dy *ᵥ A;
    dx)
```

The gradient of `f` is the pullback of the residual applied to the residual, `Aᵀ r`:

```lean (name := vjpEval)
#eval let (r, pb) := vjpRes A b x₀; (r, pb r)
```
```leanOutput vjpEval
([-0.500000,-0.500000,-1.500000], [-2.500000,-3.500000])
```

A scalar function gets its derivative with `∂!`. The Gaussian `exp (-x²/2)` has the derivative
`-x exp (-x²/2)`:

```lean
def dGauss (x : R) : R :=
  ∂! (x' := x), ROps.exp (-(x' * x') / 2)
```

A central difference with step `h` checks a derivative without NumLeanAD. Written for tensors at
`Float64`:

```lean
def centralDiff {n : Nat} (f : Float64^[n] → Float64)
    (x : Float64^[n]) (h : Float64) : Float64^[n] :=
  ⊞ (i : Fin n) =>
    let e : Float64^[n] :=
      ⊞ (j : Fin n) => if j = i then h else 0
    (f (x + e) - f (x - e)) / (2 * h)
```

At `x = 1` the derived program, the hand derivative and the central difference of the Gaussian
agree:

```lean (name := gaussEval)
#eval
  let g (v : Float64^[1]) : Float64 :=
    ROps.exp (-(v[0] * v[0]) / 2)
  (dGauss (1.0 : Float64),
   -1.0 * ROps.exp (-(1.0 : Float64) / 2),
   (centralDiff g ⊞[1.0] 1e-6)[0])
```
```leanOutput gaussEval
(-0.606531, -0.606531, -0.606531)
```

So do the gradient of the least-squares objective and its central difference:

```lean (name := lsqFd)
#eval
  let f (x : Float64^[2]) : Float64 :=
    let r := A *ᵥ x - b
    r.dot r / 2
  (gradLsq A b x₀, centralDiff f x₀ 1e-6)
```
```leanOutput lsqFd
([-2.500000,-3.500000], [-2.500000,-3.500000])
```

# What `assuming lawful` Does
%%%
tag := "computing-derivatives-assuming"
%%%

A derivative is defined only over a real field, and `R` here has only its operations. The `!`
forms compute anyway. At such a scalar they elaborate as

```
assuming lawful R in (∇ (x' := x), f x') rewrite_by autodiff
```

and `assuming lawful R` is short for

```
assuming [ToReal R] [LawfulRealModelOps R]
  (_ : RCLike R := rclikeOfOps R) in …
```

The term is elaborated under these assumptions, where `R` is a model of ℝ
({ref "reasoning-real"}[Reasoning at ℝ]) and {name}`NumLeanAD.rclikeOfOps` builds the real-field
instance from the laws. `autodiff` then computes the derivative. Last, `assuming` checks that the
result no longer mentions any assumption. A derivative computed to a program over `R`'s operations
passes, and the definition keeps only that program. The long form is the same definition:

```lean
def gradLsqLong {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R^[m] :=
  assuming lawful R in
    (∇ (x' := x), let r := A *ᵥ x' - b; r.dot r / 2)
  rewrite_by autodiff

example {n m : Nat} (A : R^[n, m]) (b : R^[n]) (x : R^[m]) :
    gradLsqLong A b x = gradLsq A b x :=
  rfl
```

Without `rewrite_by autodiff` the derivative stays a `revFDeriv`, which needs the real-field
instance, and `assuming` rejects it:

```lean +error (name := assumingLeft)
def gradLsqNo {n m : Nat} (A : R^[n, m]) (b : R^[n])
    (x : R^[m]) : R^[m] :=
  assuming lawful R in
    (∇ (x' := x), let r := A *ᵥ x' - b; r.dot r / 2)
```
```leanOutput assumingLeft
assuming: the result depends on the assumptions
  (revFDeriv R
        (fun x' =>
          let r := A *ᵥ x' - b;
          r.dot r / 2)
        x).2
    1
the instance subterm
  rclikeOfOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
```

The same error comes second whenever the engine stops, as for `lsq` and `mapSum` above: the
derivative it could not compute is left in the term.

The program is computed under the laws but does not depend on them. At `Float64` the laws are
false (addition is not associative), and the program is still well defined: it is the derivative
of the exact model, evaluated in floating point.

## With `TensorKernelOps`
%%%
tag := "computing-derivatives-kernels"
%%%

Code that maps kernels takes the second binder `[TensorKernelOps Rs R]`
({ref "generic-code-kernels"}[Kernels need a second binder]). `logSumExp` is such an operation.
When the context has `[TensorKernelOps Rs R]`, `assuming lawful R` also assumes
`[LawfulTensorKernelOps Rs R]`, the law that the kernels compute their specification:

```lean
end Generic

section Kernels
variable {R Rs : Type} [RealModelOps R Rs]
  [TensorKernelOps Rs R]
set_default_scalar R

def gradLse {n : Nat} (x : R^[n + 1]) : R^[n + 1] :=
  ∇! (x' := x), x'.logSumExp
```
```lean (name := printLse)
#print gradLse
```
```leanOutput printLse
def ComputingChapter.gradLse : {R Rs : Type} →
  [inst : RealModelOps R Rs] → [TensorKernelOps Rs R] → {n : ℕ} → R^[n + 1] → R^[n + 1] :=
fun {R Rs} [RealModelOps R Rs] [TensorKernelOps Rs R] {n} x =>
  have dx := x.softmax;
  dx
```

The gradient of `logSumExp` is `softmax`. Written out, the assumptions include the kernel law:

```lean
def gradLseLong {n : Nat} (x : R^[n + 1]) : R^[n + 1] :=
  assuming [ToReal R] [LawfulRealModelOps R]
      [LawfulTensorKernelOps Rs R]
      (_ : RCLike R := rclikeOfOps R) in
    (∇ (x' := x), x'.logSumExp)
  rewrite_by autodiff

example {n : Nat} (x : R^[n + 1]) :
    gradLseLong x = gradLse x :=
  rfl
```

Without it, the rule of `logSumExp` does not apply:

```lean +error (name := noKernelLaw)
def gradLseNo {n : Nat} (x : R^[n + 1]) : R^[n + 1] :=
  assuming [ToReal R] [LawfulRealModelOps R]
      (_ : RCLike R := rclikeOfOps R) in
    (∇ (x' := x), x'.logSumExp)
  rewrite_by autodiff
```
```leanOutput noKernelLaw
failed to transform
  revFDeriv R fun x' => x'.logSumExp
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x'.logSumExp
  NumLeanAD.Tensor.logSumExp.arg_x.HasRevFDerivUpdate_rule: the side condition LawfulTensorKernelOps Rs R was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
```

The extra assumption exists because of the binder, and it is expected to go away with it.

At `Float64` the program is `softmax`, and it agrees with central differences of `logSumExp`:

```lean
end Kernels
```
```lean (name := lseEval)
#eval
  let x : Float64^[3] := ⊞[0.5, -1.0, 2.0]
  (gradLse x,
   centralDiff (fun v : Float64^[3] => v.logSumExp) x 1e-6)
```
```leanOutput lseEval
([0.175290,0.039113,0.785597], [0.175290,0.039113,0.785597])
```

# A Program and Its Theorem
%%%
tag := "computing-derivatives-theorem"
%%%

A program defined with a `!` form comes with a statement that it computes the derivative. The
statement uses the plain form, under the lawful classes, where `∇` means the real gradient:

```lean
section Spec
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

theorem gradLsq_spec [ToReal R] [LawfulRealModelOps R]
    {n m : Nat} (A : R^[n, m]) (b : R^[n]) (x : R^[m]) :
    gradLsq A b x =
      ∇ (x' := x), let r := A *ᵥ x' - b; r.dot r / 2 :=
  letI := rclikeOfOps R
  by unfold gradLsq; conv => rhs; autodiff
```

The proof runs the engine on the right side and compares the result with the program. `rfl` does
not prove it: the right side is `revFDeriv`, defined from Mathlib's `fderiv`, and the engine's
rewriting is a theorem, not a definitional unfolding.

The `letI` is needed for this function. Without it, the engine cannot synthesize the instances
of the subtraction and the division at `R`:

```lean +error (name := specNoLetI)
theorem gradLsq_spec' [ToReal R] [LawfulRealModelOps R]
    {n m : Nat} (A : R^[n, m]) (b : R^[n]) (x : R^[m]) :
    gradLsq A b x =
      ∇ (x' := x), let r := A *ᵥ x' - b; r.dot r / 2 :=
  by unfold gradLsq; conv => rhs; autodiff
```
```leanOutput specNoLetI
failed to transform
  revFDeriv R fun x' =>
    have r := A *ᵥ x' - b;
    r.dot r / 2
data_synth: failed to synthesize
  Semiring R
```

The theorem is stated at a generic lawful `R`, not at ℝ, because the tensor rules do not fire at
`ℝ^[n]` ({ref "derivatives-generic"}[Derivatives at a generic scalar]). At `R := ℝ` the program
itself is a real function, and the textbook formula `Aᵀ (A x - b)` is a statement about it:

```lean
end Spec

theorem gradLsq_eq {n m : Nat} (A : ℝ^[n, m])
    (b : ℝ^[n]) (x : ℝ^[m]) :
    gradLsq A b x = (A *ᵥ x - b) *ᵥ A := by
  unfold gradLsq
  norm_num [← add_smul]
```

The first theorem says that the program is the gradient. The second says what the program
computes at ℝ. At `Float64` the program is run, and its error is that of the operations it calls
({ref "finite-precision"}[Finite precision]).

```lean -show
end ComputingChapter
```
