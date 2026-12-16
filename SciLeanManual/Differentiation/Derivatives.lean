import VersoManual
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean
open NumLeanAD

#doc (Manual) "Derivatives" =>
%%%
tag := "derivatives"
%%%

NumLeanAD writes derivatives with four symbols: `∂` (the derivative), `∂>` (forward mode),
`<∂` (reverse mode) and `∇` (the gradient). Each one is a mathematical object, defined at ℝ
from Mathlib's Fréchet derivative. This chapter says what each symbol means, how the four are
related, and when forward or reverse mode is the cheaper one.

Writing a derivative down and computing it are separate steps. This chapter states derivatives
and proves facts about them at ℝ. Turning them into programs that run at `Float64`, with the `!`
forms and `rewrite_by autodiff`, is the subject of
{ref "computing-derivatives"}[Computing derivatives]. A few proofs below call the conv tactic
`autodiff` to compute a derivative; that chapter explains it.

```lean -show
namespace DerivativesChapter
```

# The Default Scalar
%%%
tag := "derivatives-default-scalar"
%%%

A derivative is linear over a field, and the notation does not guess which one. Without a
scalar it stops:

```lean +error (name := noScalar)
#check ∂ (x : ℝ), x * x
```
```leanOutput noScalar
This expression uses notation that needs the default scalar (`∂`, `∂>`, `<∂`, `∇`). Set it with

  set_default_scalar R

where `R` is the scalar of the derivatives (`ℝ`, or a variable `{R : Type} [RealModelOps R Rs]` of a generic program).
```

`set_default_scalar K` sets it for the rest of the section or file:

```lean
set_default_scalar ℝ
```

The examples below use these variables:

```lean
variable (g : ℝ → ℝ) (G : ℝ × ℝ → ℝ)
  (F : ℝ × ℝ → ℝ × ℝ) (a b da : ℝ) (u du dy : ℝ × ℝ)
```

The scalar of a generic program is a variable `R`. Its derivatives need more than
`RealModelOps R Rs`; {ref "derivatives-generic"}[the last section] shows what.

# The Derivative `∂`
%%%
tag := "derivatives-deriv"
%%%

For `g : ℝ → ℝ` the derivative at `a` is the textbook

$$`g'(a) = \lim_{h \to 0} \frac{g(a + h) - g(a)}{h}.`

`∂ g` is Mathlib's {name}`deriv`. The variable can be named as in a `fun`, and `(x := a)`
gives the point:

```lean (name := derivForm1)
#check ∂ g
```
```leanOutput derivForm1
deriv g : ℝ → ℝ
```
```lean (name := derivForm2)
#check ∂ x, g x
```
```leanOutput derivForm2
deriv fun x => g x : ℝ → ℝ
```
```lean (name := derivForm3)
#check ∂ (x := a), g x
```
```leanOutput derivForm3
deriv (fun x => g x) a : ℝ
```

These are Mathlib terms, so Mathlib's lemmas apply. At ℝ the usual rules hold by `simp`:

```lean
example : (∂ (x : ℝ), x ^ 3) = fun x => 3 * x ^ 2 := by
  funext x; simp

example : (∂ (x := a), Real.sin x * x) =
    Real.cos a * a + Real.sin a := by
  simp
```

For a variable of a normed space `X` the derivative is the Fréchet derivative: the continuous
linear map $`G'(u)` with

$$`G(u + h) = G(u) + G'(u)\,h + o(\|h\|).`

`∂ G` is then {name}`fderiv`. A direction `du` after the point, `(v := u; du)`, applies the
linear map to it and gives the directional derivative $`G'(u)\,du`:

```lean (name := fderivForm1)
#check ∂ G
```
```leanOutput fderivForm1
fderiv ℝ G : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
```
```lean (name := fderivForm2)
#check ∂ (v := u), G v
```
```leanOutput fderivForm2
fderiv ℝ (fun v => G v) u : ℝ × ℝ →L[ℝ] ℝ
```
```lean (name := fderivForm3)
#check ∂ (v := u; du), G v
```
```leanOutput fderivForm3
(fderiv ℝ (fun v => G v) u) du : ℝ
```

At a scalar variable the two agree, with direction `1`:

```lean
example : ∂ g a = fderiv ℝ g a 1 := by simp
```

Derivatives nest. The second derivative is `∂` of `∂`:

```lean (name := secondDeriv1)
#check ∂ (∂ g)
```
```leanOutput secondDeriv1
deriv (deriv g) : ℝ → ℝ
```
```lean (name := secondDeriv2)
#check ∂ (x := a), ∂ (y := x), g y
```
```leanOutput secondDeriv2
deriv (fun x => deriv (fun y => g y) x) a : ℝ
```

## The Body
%%%
tag := "derivatives-body"
%%%

The body after the comma is parsed at the precedence of `*`, not of `+`. Without parentheses
the binder covers only the first summand, and the variable is unknown in the rest:

```lean +error (name := bodyPrec)
#check ∂ (x := a), x * x + Real.sin x
```
```leanOutput bodyPrec
Unknown identifier `x`
```

```lean (name := bodyParen)
#check ∂ (x := a), (x * x + Real.sin x)
```
```leanOutput bodyParen
deriv (fun x => x * x + Real.sin x) a : ℝ
```

## Several Variables
%%%
tag := "derivatives-several"
%%%

Several binders make one variable of their product. `(x := a) (y := b)` is the point `(a, b)`
of `ℝ × ℝ`, and the body sees `x` and `y` as its two components:

```lean (name := severalVars)
#check ∂ (x := a) (y := b), (x * y)
```
```leanOutput severalVars
fderiv ℝ
  (fun p =>
    let x := p.1;
    let y := p.2;
    x * y)
  (a, b) : ℝ × ℝ →L[ℝ] ℝ
```

The derivative in several variables is therefore the derivative in the pair, and the gradient
is a pair. A partial derivative is the derivative in one variable with the others fixed,
`∂ (x := a), (x * b)`. The notation needs no separate symbol for it.

# Forward Mode `∂>`
%%%
tag := "derivatives-forward"
%%%

Forward mode returns the value and the directional derivative together:

$$`\overrightarrow{\partial} f(x, dx) = \bigl(f(x),\ f'(x)\,dx\bigr).`

`∂> f x dx` is {name}`NumLeanAD.fwdFDeriv`, and the equation above is its definition:

```lean (name := fwdForm1)
#check ∂> g
```
```leanOutput fwdForm1
fwdFDeriv ℝ g : ℝ → ℝ → ℝ × ℝ
```
```lean (name := fwdForm2)
#check ∂> (x := a; da), g x
```
```leanOutput fwdForm2
fwdFDeriv ℝ (fun x => g x) a da : ℝ × ℝ
```

```lean
example : ∂> g a da = (g a, fderiv ℝ g a da) := rfl
```

For `f : ℝⁿ → ℝᵐ` the second component is the Jacobian $`J = f'(x)` times the vector $`dx`.
Other AD systems call it the *Jacobian–vector product* (JVP). For a linear map $`x \mapsto A x`
it is $`A\,dx`, checked in {ref "derivatives-generic"}[the last section].

Carrying the value along pays off in the chain rule. In the textbook form
$`(g \circ f)'(x) = g'(f(x))\,f'(x)` the inner function appears twice, and a symbolic derivative
of a long composition evaluates it again at every level. Forward mode composes without
repetition: run `∂> f` once, and feed both outputs to `∂> g`:

```lean
example (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g (f a)) :
    ∂> (fun x => g (f x)) a da =
      (let (y, dy) := ∂> f a da
       ∂> g y dy) := by
  simp only [fwdFDeriv]
  rw [fderiv_fun_comp a hg hf]
  rfl
```

A forward-mode program is the original program with a tangent next to every value. Each
operation computes its value and its tangent from the values and tangents of its inputs, in the
original order.

## Dual Numbers
%%%
tag := "derivatives-dual"
%%%

The usual explanation of forward mode is dual numbers $`a + \varepsilon b` with
$`\varepsilon^2 = 0`. Expanding a product and dropping $`\varepsilon^2` gives

$$`(a + \varepsilon b)(c + \varepsilon d) = ac + \varepsilon(ad + bc),`

and for an analytic $`f`, from its Taylor series,

$$`f(a + \varepsilon b) = f(a) + \varepsilon\, f'(a)\, b.`

Evaluating $`f` on dual numbers is therefore $`\overrightarrow{\partial} f`: the real part is the
value, the $`\varepsilon` part the directional derivative. A dual number is a pair, which is why
`∂>` returns pairs. A few lines of Lean show the idea at `Float64`. This is a toy, not part of
NumLeanAD:

```lean
structure Dual where
  re : Float64
  eps : Float64
deriving Repr

instance : Add Dual :=
  ⟨fun a b => ⟨a.re + b.re, a.eps + b.eps⟩⟩
instance : Mul Dual :=
  ⟨fun a b => ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩⟩

def Dual.sin (a : Dual) : Dual :=
  ⟨Float.sin a.re, Float.cos a.re * a.eps⟩

def cubePlusSin (x : Dual) : Dual := x * x * x + x.sin
```

With the tangent `1` at `x = 2` the result is $`(8 + \sin 2,\ 12 + \cos 2)`:

```lean (name := dualEval)
#eval cubePlusSin ⟨2.0, 1.0⟩
```
```leanOutput dualEval
{ re := 8.909297, eps := 11.583853 }
```
```lean (name := dualExact)
#eval (8.0 + Float.sin 2.0, 12.0 + Float.cos 2.0)
```
```leanOutput dualExact
(8.909297, 11.583853)
```

NumLeanAD does not overload operations on a dual type. It transforms the program when it is
elaborated into one that carries every tangent as a separate value: the same arithmetic,
without a wrapper type.

# Reverse Mode `<∂`
%%%
tag := "derivatives-reverse"
%%%

Reverse mode returns the value and the *pullback*, the adjoint of the derivative:

$$`\overleftarrow{\partial} f(x) = \bigl(f(x),\ dy \mapsto f'(x)^{\dagger}\, dy\bigr).`

The adjoint $`L^\dagger` of a linear map $`L : X \to Y` is defined by
$`\langle L^\dagger y, x\rangle = \langle y, L x\rangle`. `<∂ f x` is
{name}`NumLeanAD.revFDeriv`, defined exactly so:

```lean (name := revForm1)
#check <∂ g
```
```leanOutput revForm1
revFDeriv ℝ g : ℝ → ℝ × (ℝ → ℝ)
```
```lean (name := revForm2)
#check <∂ (x := a), g x
```
```leanOutput revForm2
revFDeriv ℝ (fun x => g x) a : ℝ × (ℝ → ℝ)
```

```lean
example :
    <∂ g a = (g a, NumLean.adjoint ℝ (fderiv ℝ g a)) :=
  rfl
```

The defining property of the adjoint, stated for the pullback:

```lean
example : inner ℝ ((<∂ F u).2 dy) du =
    inner ℝ dy (fderiv ℝ F u du) :=
  (fderiv ℝ F u).hasAdjoint_adjoint.adjoint_inner_left du dy
```

For `f : ℝⁿ → ℝᵐ` the pullback is $`dy \mapsto J^{\mathsf T} dy`, the *vector–Jacobian
product* (VJP). For $`x \mapsto A x` it is $`A^{\mathsf T} dy`, which NumLean writes `dy *ᵥ A`
({ref "arithmetic"}[Arithmetic and reductions]); {ref "derivatives-generic"}[the last section]
checks it.

The pullback is a function: `<∂ f x` does not take `dy` together with `x`. The chain rule shows
why. The pullback of a composition applies the pullbacks in reverse order, the outer function
first:

```lean
example (hF : DifferentiableAt ℝ F u)
    (hG : DifferentiableAt ℝ G (F u)) (dz : ℝ) :
    (<∂ (fun x => G (F x)) u).2 dz =
      (<∂ F u).2 ((<∂ G (F u)).2 dz) := by
  simp only [revFDeriv]
  rw [fderiv_fun_comp u hG hF]
  exact congrFun ((fderiv ℝ G (F u)).hasAdjoint_adjoint.comp
    (fderiv ℝ F u).hasAdjoint_adjoint).adjoint dz
```

The value `G (F u)` comes first, and the pullback of `F` needs the output of the pullback of
`G`. A reverse-mode program therefore runs in two sweeps. The forward sweep evaluates the
function and keeps what the derivatives need. The reverse sweep runs the pullbacks from the last
operation back to the first. The kept values are the memory cost of reverse mode.

# The Gradient `∇`
%%%
tag := "derivatives-gradient"
%%%

The gradient of a scalar function $`f : X \to \mathbb{R}` is the vector that represents its
derivative through the inner product:

$$`\langle \nabla f(x), dx \rangle = f'(x)\,dx \quad \text{for all } dx.`

So $`\nabla f(x) = f'(x)^\dagger\,1`, the pullback applied to `1`. That is how `∇` is defined:

```lean (name := gradForm1)
#check ∇ G
```
```leanOutput gradForm1
fun x => (revFDeriv ℝ G x).2 1 : ℝ × ℝ → ℝ × ℝ
```
```lean (name := gradForm2)
#check ∇ (v := u), G v
```
```leanOutput gradForm2
(revFDeriv ℝ (fun v => G v) u).2 1 : ℝ × ℝ
```

The textbook property follows from the adjoint:

```lean
example : inner ℝ (∇ G u) du = fderiv ℝ G u du := by
  have h := (fderiv ℝ G u).hasAdjoint_adjoint
    |>.adjoint_inner_left du 1
  simp at h
  exact h
```

The inner product on `ℝ × ℝ` is the sum of the inner products of the components, and on
`ℝ^[n]` the dot product, so the gradient has the type of the variable. For
$`f(x) = \langle x, x\rangle` on `ℝ^[3]`:

```lean (name := gradTensor)
#check ∇ (x : ℝ^[3]), x.dot x
```
```leanOutput gradTensor
fun x => (revFDeriv ℝ (fun x => x.dot x) x).2 1 : ℝ^[3] → ℝ^[3]
```

# Forward or Reverse
%%%
tag := "derivatives-forward-or-reverse"
%%%

For `f : ℝⁿ → ℝᵐ`, one forward pass gives one JVP $`J\,dx`, and one reverse pass gives one VJP
$`J^{\mathsf T} dy`. Each costs a small constant times one evaluation of `f`. The full Jacobian
takes `n` forward passes (one per column, with $`dx` a basis vector) or `m` reverse passes (one
per row).

: The gradient of a loss, `m = 1`

  Reverse mode. One pass gives all `n` entries of the gradient. This is the case of optimization
  ({ref "optimization"}[Optimization]).

: The derivative in one parameter, `n = 1`

  Forward mode. One pass gives the whole output tangent, and nothing is kept for a reverse
  sweep. This is the case of Newton's method in one variable ({ref "root-finding"}[Root
  finding]).

: A directional derivative

  Forward mode, for the same reason.

The toy dual numbers make the count visible. The gradient of $`h(x, y) = xy + \sin x` at
$`(2, 3)` takes two forward passes, one per seed:

```lean
def h (x y : Dual) : Dual := x * y + x.sin
```
```lean (name := dualGrad)
#eval ((h ⟨2.0, 1⟩ ⟨3.0, 0⟩).eps, (h ⟨2.0, 0⟩ ⟨3.0, 1⟩).eps)
```
```leanOutput dualGrad
(2.583853, 2.000000)
```

The pair is $`(y + \cos x,\ x) = (3 + \cos 2,\ 2)`. A function of a million parameters needs a
million such passes. Reverse mode gives the whole gradient from one, and `∇` with two variables
is that gradient:

```lean
example : (∇ (x := a) (y := b), (x * y + Real.sin x)) =
    (b + Real.cos a, a) := by
  conv => lhs; autodiff
```

Reverse mode pays in memory: the forward sweep keeps the intermediate values that the pullbacks
read, so its memory grows with the length of the computation. Forward mode keeps only the current
tangents.

# Derivatives at a Generic Scalar
%%%
tag := "derivatives-generic"
%%%

`fderiv`, `fwdFDeriv` and `revFDeriv` need the scalar to be a real field (`RCLike`). `ℝ` is one.
`Float64` is not, and neither is a variable `R` with only `[RealModelOps R Rs]`. A derivative at
such a scalar is not defined, and the notation says so:

```lean +error (name := genericError)
section
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

noncomputable def gradNormSq {n : Nat} (x : R^[n]) :
    R^[n] :=
  ∇ (x' := x), x'.dot x'
end
```
```leanOutput genericError
∇: a derivative needs the scalar `R` to be a real field, and here it has only its operations (no `RCLike R`, no `[ToReal R] [LawfulRealModelOps R]` to build one from). To compute a program, use the `!` form (∇! …), which computes the derivative under the lawful assumptions and checks that the program does not depend on them; to state a fact about the derivative, add `[ToReal R] [LawfulRealModelOps R]` to the context.
```

With `[ToReal R] [LawfulRealModelOps R]` in context, `R` is a model of ℝ
({ref "reasoning-real"}[Reasoning at ℝ]), and the notation builds the real-field instance from
the two classes. A derivative is then a statement about the generic code:

```lean
section
variable {R Rs : Type} [RealModelOps R Rs]
  [ToReal R] [LawfulRealModelOps R]
set_default_scalar R

variable {n m : Nat} (A : R^[m, n]) (x dx : R^[n])
  (dy : R^[m])
```

```lean (name := genericOk)
#check ∇ (x' := x), x'.dot x'
```
```leanOutput genericOk
(revFDeriv R (fun x' => x'.dot x') x).2 1 : R^[n]
```

Here are the JVP and the VJP of $`x \mapsto A x` promised above, $`A\,dx` and
$`A^{\mathsf T} dy`, and the gradient $`2x` of $`\langle x, x\rangle`:

```lean
example :
    (∂> (x' := x; dx), A *ᵥ x') = (A *ᵥ x, A *ᵥ dx) := by
  conv => lhs; autodiff

example : (<∂ (x' := x), A *ᵥ x').2 dy = dy *ᵥ A := by
  conv => lhs; autodiff

example : (∇ (x' := x), x'.dot x') = x + x := by
  conv => lhs; autodiff
end
```

The same statements at `set_default_scalar ℝ`, with `A : ℝ^[m, n]`, are not proved: `autodiff`
finds no rule for `A *ᵥ x'` at ℝ. State facts about tensor derivatives at a generic `R` with the
lawful classes, as here; every lemma about the generic code then holds at ℝ too.

This is the split NumLeanAD is built on. A program is generic in `R` and runs at `Float64`. Its
derivative is stated with `∂`, `∂>`, `<∂` or `∇` under the lawful classes, where it means the
real derivative. The program that computes it comes from the `!` forms, which work at a scalar
with only its operations: {ref "computing-derivatives"}[Computing derivatives].

```lean -show
end DerivativesChapter
```
