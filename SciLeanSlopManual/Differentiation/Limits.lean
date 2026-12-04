import VersoManual
import NumLean
import NumLeanAD

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD

#doc (Manual) "Limits" =>
%%%
tag := "ad-limits"
%%%

NumLeanAD differentiates a term rule by rule. Where no rule applies, the `!` form stops with an
error that names the subterm. This chapter lists the constructs it does not take, each with its
error and a workaround, the cost of the kernel check, and the parts of the library that are
experimental.

Every failing `!` form reports a second error after the first: `assuming` rejects the derivative
that was left in the term ({ref "computing-derivatives-assuming"}[What assuming lawful does]). The
first example shows it; the others show the first error only.

```lean -show
namespace LimitsChapter
```

```lean
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R
```

# Branches and `match`
%%%
tag := "ad-limits-branches"
%%%

The engine has no rule for a `match`, even on a constant:

```lean +error (name := matchConst)
def dPow (n : Nat) (x : R) : R :=
  ∇! (x' := x), match n with | 0 => x' | _ => x' * x'
```
```leanOutput matchConst
failed to transform
  revFDeriv R fun x' =>
    match n with
    | 0 => x'
    | x => x' * x'
data_synth: no rule for dPow.match_1 among the rules of NumLeanAD.HasRevFDerivUpdate, in
  match n with
  | 0 => x'
  | x => x' * x'
```
```leanOutput matchConst
assuming: the result depends on the assumptions
  (revFDeriv R
        (fun x' =>
          match n with
          | 0 => x'
          | x => x' * x')
        x).2
    1
the instance subterm
  rclikeOfOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
```

An `if` whose condition does not depend on the variable has a rule, and the program keeps the branch:

```lean
def dPow' (n : Nat) (x : R) : R :=
  ∇! (x' := x), if n = 0 then x' else x' * x'
```

A condition on the variable itself has no rule. The derivative of `|x|` written as a branch fails:

```lean +error (name := branchValue)
def dAbs (x : R) : R :=
  ∇! (x' := x), if x' < 0 then -x' else x'
```
```leanOutput branchValue
failed to transform
  revFDeriv R fun x' => if x' < 0 then -x' else x'
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  if x' < 0 then -x' else x'
  NumLeanAD.ite.arg_te.HasRevFDerivUpdate_rule: the body does not match
```

The workaround is to take the decision on the input, outside the derivative, and differentiate with
the branch fixed. The condition is then a constant of the derivative:

```lean
def dAbs' (x : R) : R :=
  let neg := x < 0
  ∇! (x' := x), if neg then -x' else x'
```
```lean (name := printAbs)
#print dAbs'
```
```leanOutput printAbs
def LimitsChapter.dAbs' : {R Rs : Type} → [RealModelOps R Rs] → R → R :=
fun {R Rs} [RealModelOps R Rs] x =>
  let neg := x < 0;
  have dx :=
    if neg then
      have dx := 0 - 1;
      dx
    else 1;
  dx
```

This is the derivative of the branch the input selects. At the kink it is one of the one-sided
derivatives.

# `let`s of Values That Are Not Vectors
%%%
tag := "ad-limits-lets"
%%%

A `let` in the body is differentiated when its value is a scalar, a tensor or a product of those.
A `let` of another type that depends on the variable, such as a list, an array or a `Bool`, stops
the engine at the first function applied to it:

```lean +error (name := letList)
def dList (x : R) : R :=
  ∇! (x' := x), let ys := [x' * x', x']; ys.foldl (· * ·) 1
```
```leanOutput letList
failed to transform
  revFDeriv R fun x' =>
    have ys := [x' * x', x'];
    List.foldl (fun x1 x2 => x1 * x2) 1 ys
data_synth: no rule for @List.foldl among the rules of NumLeanAD.HasRevFDerivUpdate, in
  List.foldl (fun x1 x2 => x1 * x2) 1 [x' * x', x']
```

A product holds a fixed number of values, and a tensor any number:

```lean
def dPair (x : R) : R :=
  ∇! (x' := x), let ys := (x' * x', x'); ys.1 * ys.2
```

A `let` that does not depend on the variable, such as `let k := n / 2`, is a constant and is fine.

# Functions the Engine Cannot See Into
%%%
tag := "ad-limits-opaque"
%%%

The engine does not unfold a user's `def`. A call to one stops it with `no rule for @f`
({ref "computing-derivatives-unknown"}[Functions the engine does not know]). The attribute
`@[autodiff x]`, or the command `autodiff f in x`, generates the rule
({ref "own-functions"}[Your own functions]). The examples below use the attribute.

`autodiff` takes one to four named arguments:

```lean +error (name := fiveArgs)
@[autodiff a b c d e]
def prod5 (a b c d e : R) : R := a * b * c * d * e
```
```leanOutput fiveArgs
autodiff: 5 named arguments; one to 4 are supported (the arity lemmas of `Autodiff/Lemmas.lean`); group further arguments in a pair
```

With two of them grouped in a pair, the function is accepted:

```lean
@[autodiff ab c d e]
def prod5' (ab : R × R) (c d e : R) : R :=
  ab.1 * ab.2 * c * d * e
```

A primitive applied directly to the result of a primitive fails inside `autodiff`, here `sq (sq x)`:

```lean
@[autodiff x]
def sq (x : R) : R := x * x
```
```lean +error (name := nested)
@[autodiff x]
def quart (x : R) : R := sq (sq x)
```
```leanOutput nested
failed to transform
  revFDerivUpdate R fun p => sq (sq p)
(kernel) type checker does not support loose bound variables, replace them with free variables before invoking it
```

Naming the inner call with a `let` avoids it:

```lean
@[autodiff x]
def quart' (x : R) : R := let y := sq x; sq y
```

# Tensor Operations Without Rules
%%%
tag := "ad-limits-tensors"
%%%

The rules cover `+`, `-`, `•`, `dot`, `*ᵥ`, reads `x[i]`, `⊞ i => …`, `replicate`, `set`,
`logSumExp` and `for_all_fast` loops ({ref "ad-tensors-loops"}[Tensors, loops and side conditions]).
These operations have no rule:

- `sum`, `mapSum`, `map`, `zipWith`: write a sum as a `dot` with `replicate 1`, a map as
  `⊞ i => f x[i]`.
- `RNorm.rnorm`: write `ROps.sqrt (x.dot x)`, with its side condition `x.dot x ≠ 0`.
- `maxEntry`: no workaround.
- `transpose`: index over the pair, as below.
- `reshape`: the rule exists, but its side condition (`n * n = n * n` for `h(n * n)`) is not
  discharged at a symbolic size.
- `for_all` loops, and `for_all_fast` loops with three or more mutable variables
  ({ref "loops"}[Loops]): use `for_all_fast` and pack the variables into a product.

The error names the operation:

```lean +error (name := noTranspose)
def dTr {n : Nat} (A : R^[n, n]) : R^[n, n] :=
  ∇! (A' := A), A'.transpose.dot A'
```
```leanOutput noTranspose
failed to transform
  revFDeriv R fun A' => A'.transpose.dot A'
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  A'.transpose.dot A'
  NumLeanAD.Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule: premise hf on A'.transpose: no rule for @Tensor.transpose
```

The transpose written as `⊞` over the pair index is differentiated. The curried form `⊞ i j => …`
is not:

```lean
def dTr' {n : Nat} (A : R^[n, n]) : R^[n, n] :=
  ∇! (A' := A),
    (⊞ ((i, j) : Fin n × Fin n) => A'[(j, i)]).dot A'
```

# The Kernel Check
%%%
tag := "ad-limits-kernel"
%%%

A `!` form keeps only the computed program. The equation between the derivative and the program goes
to Lean's kernel as an auxiliary theorem, and `autodiff` proves its rules the same way. So every
derived program is checked, and the check is part of the elaboration time. For the functions of this
part it takes a few tens of milliseconds, little next to the rule search.

It grows with nesting. Primitives that call primitives in a loop over a concrete range make the
kernel evaluate the inner programs, and the time multiplies with each level. A structural recursion
on a natural number, which `autodiff` differentiates by induction, avoids this.

# Experimental Parts
%%%
tag := "ad-limits-experimental"
%%%

NumLeanAD contains these parts. They are experimental and not covered in this manual:

- monadic AD: forward and reverse mode of monadic functions, with differentiable references
  (`FwdFDerivMonad`, `RevFDerivMonad`);
- vectorized forward mode: a batch of tangents in one pass, also over sparse batches
  ({name}`NumLeanAD.HasVecFwdFDeriv`, `autodiff … (rules := vfwd)`);
- reverse mode with an explicit tape ({name}`NumLeanAD.HasRevFDerivTape`,
  `autodiff … (rules := tape)`);
- AD of the kernels of NumLean's kernel language ({ref "kernel-language"}[The kernel language]),
  in the separate library `NumLeanADKernel`.

```lean -show
end LimitsChapter
```
