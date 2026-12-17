import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLean.KernelLang NumLean.Tensor

#doc (Manual) "The Kernel Language" =>
%%%
tag := "kernel-language"
%%%

NumLean's tensor operations at `Float32` and `Float64` are written in a small language of its own,
the kernel language (`NumLean/Kernel/`). A kernel is the program of one work item of a launch over
a grid. It is a Lean value of a typed IR with a reference semantics in every scalar model, so the
same kernel is interpreted, compiled to C, and reasoned about at `ℝ`.

This chapter is a taste: an element kernel, a kernel function, a launch, and the way to compiled
code. The library's operations ({ref "arithmetic"}[Arithmetic and Reductions],
{ref "performance"}[Performance]) are the usual way to run kernels. Writing one is for what they do
not cover.

```lean -show
namespace KernelLanguageChapter
```

# Element Kernels
%%%
tag := "kernel-language-elem"
%%%

`kernel% (params) [buffers] => body` is a per-element kernel, a term of type
{name}`NumLean.KernelLang.ElemKernel`. The parameters are scalars (`real`, `int`, `bool`), the
buffers are the inputs, and `gid` is the position of the work item. The body ends in `return`, the
output element of that work item. This is $`y_i \leftarrow a x_i + y_i`:

```lean
def axpy : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid]
```

A body has `let`, `let mut`, assignments, `for i in [lo:hi] do`, `if … then … else`, and the
functions `sqrt exp log sin cos tanh abs min max`:

```lean
def relu : ElemKernel .real := kernel% [x] =>
  let mut v := x[gid]
  if v < 0.0 then
    v := 0.0
  return v
```

# Launching on Tensors
%%%
tag := "kernel-language-launch"
%%%

{name}`NumLean.KernelLang.ElemKernel.run` launches a kernel with one work item per index of an
index type and returns the tensor of their elements. The parameters are a tuple ending in `()`; the
buffers are a tuple of tensors, coerced with `↑`, also ending in `()`:

```lean
def axpyRun {n : Nat} (a : Float64) (x y : Float64^[n]) :
    Float64^[n] :=
  axpy.run (a, ()) (↑x, ↑y, ()) (Fin n)

def reluRun {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  relu.run () (↑x, ()) (Fin n)

def x : Float64^[4] := ⊞[1.0, 2.0, 3.0, 4.0]
def y : Float64^[4] := ⊞[10.0, 20.0, 30.0, 40.0]
```
```lean (name := runAxpy)
#eval axpyRun 2.0 x y
```
```leanOutput runAxpy
[12.000000,24.000000,36.000000,48.000000]
```
```lean (name := runRelu)
#eval reluRun ⊞[-1.5, 2.0, -3.0, 4.0]
```
```leanOutput runRelu
[0.000000,2.000000,0.000000,4.000000]
```

A launch means the reference semantics of its kernel, in any scalar model with a `KernelOps`
instance, `ℝ` included. {name}`NumLean.KernelLang.ElemKernel.Lemmas.getElem_run` reduces an entry of
the result to the work item that computed it. With it, the textbook statement of `axpy` is a short
proof:

```lean
theorem axpy_getElem {R Rs : Type} [ROps R]
    {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [KernelOps R]
    {n : Nat} (a : R) (x y : R^[n]) (i : Fin n) :
    (axpy.run (a, ()) (↑x, ↑y, ()) (Fin n))[i]
      = a * x[i] + y[i] := by
  refine (ElemKernel.Lemmas.getElem_run axpy _ _
    (Fin n) i).trans ?_
  simp only [axpy, ElemKernel.evalAt, Body.eval,
    Expr.eval, Env.get, RBin.eval, Expr.loadN, Bufs.get,
    Ins.views]
  rw [BufView.Lemmas.read_natCast _ _ i.isLt,
    BufView.Lemmas.read_natCast _ _ i.isLt,
    AnyBuf.Lemmas.view_ofTensor_get,
    AnyBuf.Lemmas.view_ofTensor_get]
  rfl
```

# Kernel Functions
%%%
tag := "kernel-language-fn"
%%%

`kernel_fn` declares a function that kernels call. It has three fields:

- `spec`, a Lean term on the values of the model: a `real[d]` argument is a
  `SmallTensor R h(d)` ({ref "small-tensors"}[Small Tensors]);
- `impl`, the body in kernel notation;
- `correct`, the proof that running `impl` stores `spec` of the arguments, in every model.

Binders in braces are static: Lean values fixed when a kernel is built. The squared norm
$`\|v\|^2 = v \cdot v` of a vector:

```lean
kernel_fn sqNorm {d : Nat} (v : real[d]) : real where
  spec := SmallTensor.dot v v
  impl := return dot(v, v)
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    simp only [Stmt.eval, Expr.eval, Vars.vals,
      Expr.Lemmas.vdot_eq_dot]
```
```lean (name := sqNormCheck)
#check sqNorm
```
```leanOutput sqNormCheck
KernelLanguageChapter.sqNorm {d : ℕ} : KFun [Ty.vec d] Ty.real
```

A kernel calls it by name. A buffer of vectors is declared `[p : real[3]]` and launched on a tensor
of small tensors ({ref "small-tensors-many"}[Many Small Tensors]). The lengths of two points:

```lean
def lengths : ElemKernel .real := kernel% [p : real[3]] =>
  return sqrt(sqNorm(p[gid]))

def P : Float64^[2, 3] := ⊞[[3.0, 4, 0], [6, 8, 0]]

def pts : Float64^⟦3⟧^[2] := P.curry.toSmallTensors
```
```lean (name := runLengths)
#eval (lengths.run () (↑pts, ()) (Fin 2) : Float64^[2])
```
```leanOutput runLengths
[5.000000,10.000000]
```

A proof about a kernel that calls `sqNorm` uses its `spec`, through `KFun.correct`, never its
`impl`. `NumLean/Kernel/Lib/LinAlg.lean` has the library's functions (`matmul`, `matvec`, `outer`,
`det`, `inv`) written this way.

# Compiled Code
%%%
tag := "kernel-language-compiled"
%%%

A launch is run by the backend of the scalar, the class {name}`NumLean.KernelLang.KernelOps`. Code
generic in `R` finds it in the model ({ref "generic-code-kernels"}[Kernels in generic code]). At
`Float64` and `Float32` the backend is the CPU, and it runs compiled code. At the first launch of a
kernel in a process, NumLean's JIT prints the kernel as C, compiles it and loads it. The code is
kept on disk, so later processes only load it
({ref "performance-jit"}[Performance] has the compiler, the cache and the settings).

Nothing is declared for this. The launch above is the same at any size:

```lean
def ramp (n : Nat) : Float64^[n] := ⊞ i => i.val.toFloat
```
```lean (name := runLarge)
#eval (axpyRun 2.0 (ramp 100000) (ramp 100000)).sum
```
```leanOutput runLarge
14999850000.000000
```

A program that must not call a C compiler when it runs compiles the kernel with the module.
`kernel_precompile` names a kernel and the scalars:

```lean
kernel_precompile axpy at Float32, Float64
```

`@[jit_precompile Float32, Float64]` on a declaration does the same for every kernel that the
declaration launches. Neither changes a declaration or a result.

## Without Compiled Code

The interpreter of the IR (`Kernel.evalTensor`) defines what a launch means. It also runs the launch
when there is no compiled code: with the JIT turned off (`NUMLEAN_JIT=off`) or no C compiler, or for
a kernel that calls a primitive defined outside NumLean. The interpreter is sound and slow, so it
runs silently only up to `semanticsSmall` ($`2^{16}`) work items. A larger launch stops the program
with a message on standard error, unless the environment variable `NUMLEAN_ALLOW_SEMANTICS=1` is set
(`NumLean/Kernel/Run/Semantics.lean`). Under `#eval` the stop ends the `lean` process with exit code
1, so the module does not build. At this pin the message does not reach the output of `lake lean`.

```lean -show
end KernelLanguageChapter
```

# Further Reading
%%%
tag := "kernel-language-reading"
%%%

- The grammar: `NumLean/Kernel/Notation/Syntax.lean`. Its documentation also covers the
  work-group form (`kernel% … -> [outputs] … items …`, shared arrays, `syncgroup`), vectors,
  matrices, relations and staged loops.
- Programs with stores, relations and grids: `Tests/Kernel/Notation/Programs.lean`.
- Matrix–vector and matrix products, reductions, slices and updates as kernels, with theorems:
  `Tests/Kernel/Lib/Examples/`.
- User kernel functions (`horner`, `rayleigh`) and a user primitive: `Tests/Kernel/Lib/Functions.lean`.

NumLeanAD differentiates work-group programs of the kernel language, in forward and reverse mode,
in its library `NumLeanADKernel`; this is experimental.
