import VersoManual
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean
open NumLeanAD

#doc (Manual) "Your Own Functions" =>
%%%
tag := "own-functions"
%%%

NumLeanAD differentiates a term by rules, one rule per function at the head of a subterm: `+`, `•`,
`dot`, `ROps.exp`, `*ᵥ` and the other operations of NumLean have theirs. A `def` written by the
user has none, and the engine does not unfold it. This chapter shows three ways to give it one:
generate the rule from the body with `autodiff`, mark a helper to be unfolded with `@[ad_inline]`,
or write the rule by hand with `@[data_synth]`. The `data_synth` tactic checks a rule.

The notation `∇!`, `∂>!` and `set_default_scalar` is that of {ref "derivatives"}[Derivatives] and
{ref "computing-derivatives"}[Computing derivatives]. All code is generic in the scalar:

```lean -show
namespace OwnFunctionsChapter
```

```lean
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R
```

# A Function the Engine Does Not Know
%%%
tag := "own-functions-unknown"
%%%

The logistic function and its derivative are

$$`\sigma(x) = \frac{1}{1 + e^{-x}}, \qquad \sigma'(x) = \sigma(x)\,(1 - \sigma(x)).`

As a program:

```lean
def sigmoid (x : R) : R :=
  1 / (1 + ROps.exp (-x))
```

The engine finds no rule for `sigmoid`, so `∇!` fails:

```lean +error (name := noRule)
def sigmoidGradNo (x : R) : R :=
  ∇! (x' := x), sigmoid x'
```
```leanOutput noRule
failed to transform
  revFDeriv R fun x' => sigmoid x'
data_synth: no rule for @sigmoid among the rules of NumLeanAD.HasRevFDerivUpdate, in
  sigmoid x'
```

This is the error of {ref "computing-derivatives-unknown"}[Functions the engine does not know].
`HasRevFDerivUpdate` is the accumulating form of reverse mode, which the engine solves inside a
gradient. The second error of the block is explained in
{ref "computing-derivatives-assuming"}[What assuming lawful does].

# The `autodiff` Command
%%%
tag := "own-functions-command"
%%%

`autodiff foo in x y` makes `foo` a primitive of the engine in the named arguments. It
differentiates the body once, with the same engine, and registers rules that call the result:

```lean
autodiff sigmoid in x
```

Now the gradient goes through:

```lean
def sigmoidGrad (x : R) : R :=
  ∇! (x' := x), sigmoid x'
```
```lean (name := sigmoidGradEval)
#eval (sigmoidGrad (0.0 : Float64),
  sigmoidGrad (2.0 : Float64))
```
```leanOutput sigmoidGradEval
(0.250000, 0.104994)
```

`σ'(0) = 1/4`, and `σ'(2) = σ(2)(1 − σ(2)) ≈ 0.104994`.

The command works in any file where `foo` is visible. The attribute `@[autodiff x y]` on the
definition does the same in one step:

```lean
@[autodiff w]
def logistic {n : Nat} (w x : R^[n]) : R :=
  sigmoid (w.dot x)
```

`logistic` is differentiated in `w` only; `x` is data. Inside its body `sigmoid` is already a
primitive, so the program of `logistic` calls the program of `sigmoid` instead of differentiating
its body again:

```lean (name := logisticPrint)
#print logistic.revDeriv
```
```leanOutput logisticPrint
@[irreducible] def OwnFunctionsChapter.logistic.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R × (R → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} w x =>
  have y₁ := w.dot x;
  have x_1 := sigmoid.revDeriv y₁;
  have w := x_1.1;
  have dF := x_1.2;
  (w, fun dy =>
    have da := dF dy;
    have dy := da • x;
    dy)
```

The named arguments are explicit binders of `foo` whose types are vector spaces over the scalar:
`R`, tensors `R^[…]`, and products of these. One to four may be named; every other binder is held
fixed. A wrong name is reported:

```lean +error (name := implicitArg)
autodiff logistic in n
```
```leanOutput implicitArg
autodiff: the argument `n` of logistic is not an explicit binder
```

```lean -show
def five {n : ℕ} (a b c : R) (x y : R^[n]) : R^[n] :=
  (a + b + c) • x + y
```
```lean +error (name := fiveArgs)
autodiff five in a b c x y
```
```leanOutput fiveArgs
autodiff: 5 named arguments; one to 4 are supported (the arity lemmas of `Autodiff/Lemmas.lean`); group further arguments in a pair
```

A function defined by structural recursion on a natural number (equations for `0` and `n + 1`) is
accepted and differentiated level by level; other recursion is rejected. Loops are written with
`for_all_fast` ({ref "ad-tensors-loops"}[Tensors, loops and side conditions]).

# What Is Generated
%%%
tag := "own-functions-generated"
%%%

For `foo … (x : X) (y : Y) … : W` with `x y` named, `autodiff` adds programs, theorems and rules.

*Programs.* `foo.revDeriv : W × (W → X × Y)` is the value and the pullback (reverse mode), and
`foo.fwdDeriv : X × Y → W × W` the value and the tangent (forward mode). They take exactly the
binders of `foo`, so they run at `Float64`. With one named argument there is also
`foo.revDerivUpdate`, whose pullback adds into a given cotangent instead of returning a new one.
The reverse program of `sigmoid`:

```lean (name := sigmoidPrint)
#print sigmoid.revDeriv
```
```leanOutput sigmoidPrint
@[irreducible] def OwnFunctionsChapter.sigmoid.revDeriv : {R Rs : Type} → [RealModelOps R Rs] → R → R × (R → R) :=
fun {R Rs} [RealModelOps R Rs] x =>
  let x := -x;
  let y := ROps.exp x;
  let y₁ := 1 + y;
  let y₁_1 := 1 / y₁;
  (y₁_1, fun dy =>
    let s := (y₁ ^ 2)⁻¹;
    let dy₁ := -s * dy;
    let dy := dy₁ * y;
    let dx := -dy;
    dx)
```

The forward pass computes the value and keeps `y = e^{-x}` and `y₁ = 1 + e^{-x}`; the pullback is
the chain rule through `1/y₁`, `exp` and `-`. It computes `σ'(x) = e^{-x} / (1 + e^{-x})²`, a
correct form of the derivative, but not `σ(1 − σ)`.

*Theorems.* `foo.arg_xy.HasRevFDeriv_uncurried` states that the program is the derivative of
`foo` in the pair of the named arguments (likewise `HasFwdFDeriv_uncurried`):

```lean (name := sigmoidThm)
#check @sigmoid.arg_x.HasRevFDeriv_uncurried
```
```leanOutput sigmoidThm
@sigmoid.arg_x.HasRevFDeriv_uncurried : ∀ {R Rs : Type} [inst : RealModelOps R Rs] [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [LawfulTensorRingOps Rs R], HasRevFDeriv R (fun p => sigmoid p) fun p => sigmoid.revDeriv p
```

The theorem holds at every exact model of the scalar: `[ToReal R] [LawfulROps R]
[LawfulTensorRingOps Rs R]` are the components of `LawfulRealModelOps R`. The program itself
carries no lawful class. When the context has `[TensorKernelOps Rs R]`, the theorems also take
`LawfulTensorKernelOps Rs R`; that binder is temporary, as {ref "generic-code"}[Generic code]
explains.

*Rules.* `foo.arg_xy.HasRevFDeriv_rule`, `HasRevFDerivUpdate_rule` and `HasFwdFDeriv_rule` are
tagged `@[data_synth]`. Each has one premise per named argument, a derivative of the expression
passed for it, and calls the program:

```lean (name := sigmoidRule)
#check @sigmoid.arg_x.HasRevFDeriv_rule
```
```leanOutput sigmoidRule
@sigmoid.arg_x.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [LawfulTensorRingOps Rs R] {V : Type} [inst_4 : NormedAddCommGroup V]
  [inst_5 : NormedSpace R V] [inst_6 : _root_.AdjointSpace R V] (f : V → R) {f' : V → R × (R → V)},
  HasRevFDeriv R f f' →
    HasRevFDeriv R (fun v => sigmoid (f v)) fun v =>
      let x := f' v;
      let a := x.1;
      let df := x.2;
      let x := sigmoid.revDeriv a;
      let w := x.1;
      let dF := x.2;
      (w, fun dw =>
        let da := dF dw;
        let dv := df da;
        dv)
```

`HasRevFDeriv R f f'` says that `f' v` is the pair of `f v` and the adjoint of the derivative of
`f` at `v`. The rule is the chain rule: at `sigmoid (f v)` it takes the derivative `f'` of the
argument, calls `sigmoid.revDeriv` at its value, and composes the pullbacks. A one-argument
function also gets `foo.arg_x.HasRevFDerivUpdate_simple_rule` for the case where the argument is
the variable itself; it calls `foo.revDerivUpdate`.

The programs are made `@[irreducible]` once their theorems are proved. A program that calls `foo`
is then compared by its call, not by unfolding `foo.revDeriv` and everything it calls.
`(reducible := true)` keeps them unfoldable.

# Unfolding Instead: `@[ad_inline]`
%%%
tag := "own-functions-ad-inline"
%%%

A small helper does not need programs of its own. `@[ad_inline]` tells the engine to unfold it,
as if its body were written at the call:

```lean
@[ad_inline]
def margin {n : Nat} (w x : R^[n]) (y : R) : R :=
  y * w.dot x

def marginGrad {n : Nat} (w x : R^[n]) (y : R) : R^[n] :=
  ∇! (w' := w), sigmoid (margin w' x y)
```
```lean (name := marginPrint)
#print marginGrad
```
```leanOutput marginPrint
def OwnFunctionsChapter.marginGrad : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} w x y =>
  have y₁ := w.dot x;
  have y₁ := y * y₁;
  have x_1 := sigmoid.revDeriv y₁;
  have dF := x_1.2;
  have da := dF 1;
  have dy₁ := y * da;
  have dy := dy₁ • x;
  dy
```

`margin` is gone from the program; `sigmoid` stays a call to its program. An `@[ad_inline]` helper
is differentiated again at every use. A primitive is differentiated once, and its proof is
checked once.

# Side Conditions
%%%
tag := "own-functions-side"
%%%

Some rules hold only under a condition on the data. The rule of `a / b` needs `∀ x, b x ≠ 0`, and
those of `ROps.log` and `ROps.sqrt` need their argument nonzero. `autodiff` tries the hypotheses in
context, facts about numerals, and the tactic `scalar_ne_zero`, which moves the goal to `ℝ`
through `toReal` and calls Mathlib's `positivity`. That is how `sigmoid` went through: its
condition `∀ x, 1 + e^{-x} ≠ 0` was proved by positivity.

`positivity` knows nothing about `dot`. The map `x ↦ x / (1 + ‖x‖²)` fails:

```lean
def damp {n : Nat} (x : R^[n]) : R^[n] :=
  (1 / (1 + x.dot x)) • x
```
```lean +error (name := dampNo)
autodiff damp in x
```
```leanOutput dampNo
failed to transform
  revFDeriv R fun p => (1 / (1 + p.dot p)) • p
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  (1 / (1 + p.dot p)) • p
  NumLeanAD.HSMul.hSMul.arg_a1.HasRevFDerivUpdate_tensor_rule: the body does not match
  NumLeanAD.HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_smallTensor_rule: premise hf on 1 / (1 + p.dot p): NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match; HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: the side condition ∀ (x : R^[n]), 1 + x.dot x ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
  NumLeanAD.HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_tensor_rule: premise hf on 1 / (1 + p.dot p): NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match; HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: the side condition ∀ (x : R^[n]), 1 + x.dot x ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
  HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule: premise hf on 1 / (1 + p.dot p): NumLeanAD.HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule: the body does not match; HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule: the side condition ∀ (x : R^[n]), 1 + x.dot x ≠ 0 was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
```

The fix is a lemma and `(disch := tac)`, a tactic added to the discharger. The lemma takes the
lawful classes in the components the generated theorems use:

```lean
theorem one_add_dot_ne_zero [ToReal R] [LawfulROps R]
    [LawfulTensorRingOps Rs R] {n : Nat} (x : R^[n]) :
    1 + x.dot x ≠ 0 := by
  refine Scalar.ne_zero_of_toReal_pos ?_
  rw [Scalar.toReal_add, Scalar.toReal_one,
    show x.dot x = inner R x x from rfl,
    Tensor.Lemmas.toReal_inner]
  have := real_inner_self_nonneg (x := x.toRn)
  linarith

autodiff damp in x
  (disch := intro x; exact one_add_dot_ne_zero x)
```
```lean (name := dampEval)
#eval (damp.revDeriv (⊞[1.0, 2] : Float64^[2])).2
  ⊞[1.0, 0]
```
```leanOutput dampEval
[0.111111,-0.111111]
```

A condition that fails somewhere on the domain cannot be proved. `1 / ‖x‖²` divides by zero at
`x = 0`. `(assuming := …)` adds a hypothesis to the theorems and rules, where the discharger finds
it, and leaves the program unchanged:

```lean
def invNormSq {n : Nat} (x : R^[n]) : R :=
  1 / x.dot x

autodiff invNormSq in x
  (assuming := (h : ∀ x : R^[n], x.dot x ≠ 0))
```
```lean (name := invNormSqThm)
#check @invNormSq.arg_x.HasRevFDeriv_uncurried
```
```leanOutput invNormSqThm
@invNormSq.arg_x.HasRevFDeriv_uncurried : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [inst_3 : LawfulTensorRingOps Rs R],
  (∀ (x : R^[n]), x.dot x ≠ 0) → HasRevFDeriv R (fun p => invNormSq p) fun p => invNormSq.revDeriv p
```

The hypothesis is false at `x = 0`, so this theorem says nothing. NumLeanAD has no derivative
restricted to a domain such as `x ≠ 0`: the rules state their conditions at every point. A
hypothesis in `(assuming := …)` carries information only when it holds everywhere, as
`1 + ‖x‖² ≠ 0` does. The program runs regardless, and at `0` it returns what the floats give:

```lean (name := invNormSqEval)
#eval ((invNormSq.revDeriv (⊞[1.0, 2] : Float64^[2])).2 1,
  (invNormSq.revDeriv (⊞[0.0, 0] : Float64^[2])).2 1)
```
```leanOutput invNormSqEval
([-0.080000,-0.160000], [NaN,NaN])
```

The options of `autodiff` and `@[autodiff]`, in any order after the names:

:::table +header
*
  * Option
  * Effect
*
  * `(conv := cs)`
  * the `conv` sequence that turns `revFDeriv R foo` into the program; the default unfolds `foo` and its `@[ad_inline]` helpers, then runs the engine
*
  * `(disch := tac)`
  * a tactic for side conditions, tried after the default discharger
*
  * `(assuming := (h : P) …)`
  * hypotheses of the theorems and rules, never of the programs
*
  * `(rules := rev fwd)`
  * the modes to generate; both by default
*
  * `(reducible := true)`
  * the programs stay unfoldable
*
  * `(unsafe := true)`
  * an unproved side condition becomes `sorry`, with Lean's warning; for exploration
*
  * `(subsets := true)`
  * also the programs in every proper subset of the named arguments, for calls where some are constant
:::

# A Rule Written by Hand
%%%
tag := "own-functions-by-hand"
%%%

The generated pullback of `sigmoid` computes `e^{-x} / (1 + e^{-x})²` as `-(y₁²)⁻¹ · y`. At
`x = -800`, `e^{800}` overflows: `y = ∞`, `(y₁²)⁻¹ = 0`, and `0 · ∞` is NaN. The exact derivative
there is about `e^{-800}`, which rounds to `0`:

```lean (name := sigmoidNaN)
#eval ((sigmoid.revDeriv (-800.0 : Float64)).2 1,
  (sigmoid.revDeriv (800.0 : Float64)).2 1)
```
```leanOutput sigmoidNaN
(NaN, 0.000000)
```

`σ(1 − σ)` has no such problem: `σ(-800) = 1/∞ = 0`, and the product is `0`. The engine cannot
find this form, so it is written by hand as a rule. Rules belong to a function, so the example
uses a fresh `sigmoid` in a new namespace, without `autodiff`:

```lean
namespace ByHand

def sigmoid (x : R) : R :=
  1 / (1 + ROps.exp (-x))
```

A rule is a theorem about the exact scalar, so the rest of the section assumes the lawful classes
({ref "reasoning-real"}[Reasoning at ℝ]). The first step is the real value of `sigmoid`:

```lean
section
variable [ToReal R] [LawfulRealModelOps R]

theorem toReal_sigmoid (x : R) :
    toReal (sigmoid x) =
      1 / (1 + Real.exp (-toReal x)) := by
  simp only [sigmoid, LawfulROps.toReal_div,
    LawfulROps.toReal_one_eq,
    LawfulRCOps.toReal_add (K := R), Scalar.toReal_exp,
    LawfulRCOps.toReal_neg (K := R)]
```

The derivative `σ' = σ(1 − σ)` comes from Mathlib's derivative at `ℝ`, transported to `R` by
`Scalar.hasDerivAt_of_toReal`. `rclikeOfOps R` is the scalar as Mathlib's `RCLike`, the setting in
which derivatives are stated:

```lean
theorem hasDerivAt_sigmoid (x : R) :
    letI := rclikeOfOps R
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  let _ := rclikeOfOps R
  have hpos (t : ℝ) : 1 + Real.exp (-t) ≠ 0 := by
    positivity
  have hg : HasDerivAt
      (fun t : ℝ => 1 / (1 + Real.exp (-t)))
      (Real.exp (-toReal x) /
        (1 + Real.exp (-toReal x)) ^ 2)
      (toReal x) := by
    have h := (((Real.hasDerivAt_exp _).comp _
      (hasDerivAt_neg _)).const_add 1).inv (hpos (toReal x))
    convert h using 1
    · funext t; simp [Function.comp, one_div]
    · simp [Function.comp]
  have hfg (y : R) :
      sigmoid y =
        ToReal.ofReal (1 / (1 + Real.exp (-toReal y))) :=
    LawfulROps.toReal_injective (by
      rw [LawfulROps.toReal_ofReal, toReal_sigmoid])
  convert Scalar.hasDerivAt_of_toReal hfg hg using 1
  apply LawfulROps.toReal_injective
  rw [LawfulROps.toReal_ofReal, LawfulROps.toReal_mul,
    LawfulROps.toReal_sub, LawfulROps.toReal_one_eq,
    toReal_sigmoid]
  have := hpos (toReal x)
  field_simp
  ring
```

The rule states the pullback `dy ↦ dy · σ(1 − σ)` and reuses the value `s = σ(x)`. It is a
`simple` rule: its body is `sigmoid` applied to the variable, and the engine supplies the chain
rule when the argument is another expression. A proof of `HasRevFDeriv` has four parts: the value,
the derivative, its `HasFDerivAt`, and the adjoint of the derivative. At a scalar the adjoint of
`dx ↦ dx · c` is `dy ↦ dy · c`, which is `hasAdjoint_mul_right`:

```lean
@[data_synth]
theorem sigmoid.arg_x.HasRevFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => sigmoid x)
      (fun x =>
        let s := sigmoid x
        (s, fun dy => dy * (s * (1 - s)))) := by
  let _ := rclikeOfOps R
  exact ⟨fun x => rfl,
    fun x => (ContinuousLinearMap.id R R).smulRight _,
    fun x => hasFDerivAt_of_hasDerivAt
      (hasDerivAt_sigmoid x),
    fun x => hasAdjoint_mul_right _⟩

end
```

The name follows the library's convention, `<function>.arg_<arguments>.<Relation>_<kind>_rule`;
the engine does not read it. A gradient written after the rule uses it:

```lean
def sigmoidGrad (x : R) : R :=
  ∇! (x' := x), sigmoid x'

def logisticGrad {n : Nat} (w x : R^[n]) : R^[n] :=
  ∇! (w' := w), sigmoid (w'.dot x)
```
```lean (name := byHandPrint)
#print logisticGrad
```
```leanOutput byHandPrint
def OwnFunctionsChapter.ByHand.logisticGrad : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} w x =>
  have y₁ := w.dot x;
  have s := sigmoid y₁;
  have dy := s * (1 - s);
  have dy := dy • x;
  dy
```

The rule was stated for `HasRevFDeriv`; inside the gradient the engine needed
`HasRevFDerivUpdate` and converted. At the floats the overflow is gone:

```lean (name := byHandEval)
#eval (sigmoidGrad (-800.0 : Float64),
  sigmoidGrad (0.0 : Float64),
  sigmoidGrad (800.0 : Float64))
```
```leanOutput byHandEval
(0.000000, 0.250000, 0.000000)
```

Forward mode has its own relation, `HasFwdFDeriv`, and this section wrote no rule for it:

```lean +error (name := byHandFwd)
def sigmoidTangent (x : R) : R × R :=
  ∂>! (x' := x; 1), sigmoid x'
```
```leanOutput byHandFwd
failed to transform
  fwdFDeriv R fun x' => sigmoid x'
data_synth: no rule for @sigmoid among the rules of NumLeanAD.HasFwdFDeriv, in
  sigmoid x'
```

A forward rule is written the same way, as a theorem
`HasFwdFDeriv R (fun x => sigmoid x) (fun x dx => …)` tagged `@[data_synth]`.

# Checking a Rule with `data_synth`
%%%
tag := "own-functions-data-synth"
%%%

`data_synth` is the engine as a tactic. On a goal `HasRevFDeriv R f f'`, `HasRevFDerivUpdate R f f'`
or `HasFwdFDeriv R f f'` it builds a derivative from the rules and proves the goal. With `f'` left
open, it checks that the rules cover `f`:

```lean
section
variable [ToReal R] [LawfulRealModelOps R]

example {n : Nat} :
    letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun w : R^[n] => sigmoid (w.dot w)) f' :=
  ⟨_, by data_synth⟩
```

With `f'` given, the synthesized function must be definitionally equal to it. This checks the
pullback the engine builds from a rule:

```lean
example :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => sigmoid x)
      (fun x =>
        let s := sigmoid x
        (s, fun dy => dy * (s * (1 - s)))) := by
  data_synth
```

Definitional equality is not equality of real functions. The same derivative with the product
reassociated is rejected, and the error shows what the engine built:

```lean +error (name := dataSynthNo)
example :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R => sigmoid x)
      (fun x =>
        let s := sigmoid x
        (s, fun dy => dy * s * (1 - s))) := by
  data_synth
```
```leanOutput dataSynthNo
data_synth: the synthesized function is not definitionally equal to the given one
synthesized:
  fun x =>
    let s := sigmoid x;
    (s, fun dy =>
      let dy := dy * (s * (1 - s));
      dy)
given:
  fun x =>
    let s := sigmoid x;
    (s, fun dy => dy * s * (1 - s))
```

```lean -show
end
```

`data_synth (disch := tac)` adds a tactic for side conditions, as `(disch := …)` does for
`autodiff`. When no rule applies, the error lists each rule tried and why it was rejected, as in
{ref "own-functions-side"}[Side conditions].

```lean -show
end ByHand
end OwnFunctionsChapter
```
