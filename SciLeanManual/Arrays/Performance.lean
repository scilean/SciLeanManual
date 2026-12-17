import VersoManual
import NumLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean

#doc (Manual) "Performance" =>
%%%
tag := "performance"
%%%

At `Float64` and `Float32`, NumLean runs a tensor operation either as one of its own loops, compiled
Lean, or as a kernel compiled to C. A large call of a compiled kernel may run on several threads.
What a program controls is which operations it calls, where it calls them, and how many tensors it
copies on the way. This chapter covers the dispatch of the whole-tensor operations, the kernels
of `map` and its relatives, the JIT that compiles them, the threads, the tuning table, and copies. The rule that follows from
them is to write kernels, not flat element loops.

None of this changes what a program computes beyond the last bits of a float result. Every branch
satisfies the rounding laws of {ref "finite-precision"}[Finite precision], and at `ℝ` there is
only one branch.

```lean -show
namespace PerformanceChapter
```

# Whole-Tensor Operations
%%%
tag := "performance-dispatch"
%%%

The tensor algebra of `Float64` (`+`, `•`, `Axpy.axpy`, `sum`, `dot`, `*ᵥ`, …) is the instance
{name}`NumLean.KernelLang.Host.tensorRingOpsAuto64`. It is a dispatch:

```lean (name := synthRing)
#synth TensorRingOps (Buffer Float64) Float64
```
```leanOutput synthRing
KernelLang.Host.tensorRingOpsAuto64
```

A call has a fixed cost when it launches a compiled kernel. So each call chooses by its size,
and by the class of its layouts (contiguous, strided, …), between NumLean's loop and the compiled
kernel. Small calls run the loop, large ones the kernel. The two round differently, since the
kernels fuse multiply–adds and sum in chunks, and both satisfy the same rounding bounds. At `ℝ`
there is no choice: the instance is NumLean's loop.

```lean (name := synthReal)
#synth TensorRingOps (Array ℝ) ℝ
```
```leanOutput synthReal
instTensorRingOpsReal
```

The sizes at which the dispatch switches are a tuning table, covered
{ref "performance-tuning"}[below]. A user does nothing to pick a branch: calling the whole-tensor
operation is enough.

# Compiled Maps
%%%
tag := "performance-maps"
%%%

`x.map f` has a default argument ({ref "arithmetic-map"}[Arithmetic]). The tactic `compile_map` reads
the lambda `f` and translates it to a kernel of the {ref "kernel-language"}[kernel language], with a
proof that the kernel computes `f`. The kernel is declared next to the declaration as
`<decl>.ofFnK_1`, `<decl>.ofFnK_2`, …:

```lean
def softplus {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  x.map fun v => ROps.log (1 + ROps.exp v)
```
```lean (name := softplusKernel)
open KernelLang in
#print softplus.ofFnK_1
```
```leanOutput softplusKernel
def PerformanceChapter.softplus.ofFnK_1 : ElemKernel Ty.real :=
{ sig := { params := [], bufs := [Ty.real] },
  body :=
    Body.ret
      (Expr.runa RUn.log (Expr.rbin RBin.add (Expr.litNat 1) (Expr.runa RUn.exp (Expr.load Var.here Expr.gid)))) }
```

The body is the lambda as written: `1 + exp v`, then `log`. Nothing is reassociated or simplified.

At run time `map` chooses by the number of entries. Below a floor it runs a Lean loop over the
storage, from the floor on it launches the kernel once. A launch has a fixed cost, which a short
tensor does not repay. The floors are constants of NumLean, for `map` and `zipWith`, for `mapSum`,
and for `mapMax` (so also for `maxEntry` and `minEntry`):

```lean (name := loopFloors)
#eval
  let floor := KernelLang.Host.Jit.loopFloor
  (floor .entries, floor .sum, floor .max)
```
```leanOutput loopFloors
(400, 400, 128)
```

The kernel evaluates the same expression in the same order as the loop, so the choice changes no bit.

Each call site is its own kernel. Two maps in a row are two kernels and two passes over the storage:

```lean
def squarePlusOne {n : Nat} (x : Float64^[n]) :
    Float64^[n] :=
  (x.map fun v => v * v).map fun v => v + 1
```
```lean (name := twoKernels)
open KernelLang in
#check (@squarePlusOne.ofFnK_1, @squarePlusOne.ofFnK_2)
```
```leanOutput twoKernels
(squarePlusOne.ofFnK_1, squarePlusOne.ofFnK_2) : ElemKernel Ty.real × ElemKernel Ty.real
```

One lambda with the whole body is one kernel and one pass. `compile_map` unfolds the functions that
the body calls, so the body need not be written out:

```lean
def addOne (v : Float64) : Float64 := v + 1

def squarePlusOne₁ {n : Nat} (x : Float64^[n]) :
    Float64^[n] :=
  x.map fun v => addOne (v * v)
```

## A Kernel of the Index

A tensor built by `⊞ i => …` is a Lean loop, with an index computation per entry and no kernel
({ref "loops-vs-map"}[Loops]). {name}`Tensor.ofFnK` builds the same tensor by one launch. Its function
takes the index and reads any captured tensor. The differences of neighbouring entries:

```lean
def diff {n : Nat} (x : Float64^[n + 1]) : Float64^[n] :=
  Tensor.ofFnK fun i : Fin n => x[i.succ] - x[i.castSucc]
```
```lean (name := diffEval)
#eval diff ⊞[1.0, 4, 9, 16]
```
```leanOutput diffEval
[3.000000,5.000000,7.000000]
```

An entry is the function at its index, at every scalar:

```lean
example {n : Nat} (f : Fin n → ℝ)
    (c : KernelLang.OfFnKernel ℝ f) (i : Fin n) :
    (Tensor.ofFnK f c)[i] = f i :=
  Tensor.Lemmas.getElem_ofFnK ..
```

`Tensor.ofFnK` has no loop to fall back on: it is a launch at every size. For a few entries `⊞` is
the faster form.

# The JIT
%%%
tag := "performance-jit"
%%%

A kernel does not depend on the scalar, and neither does the way to its code. At `Float64` and
`Float32` it is compiled at its first launch, in 0.1 to 0.3 s per kernel. The compiler
is the one named by the environment variable `NUMLEAN_CC`, else the `clang` of the Lean toolchain,
else `cc`. The code is kept in `$XDG_CACHE_HOME/numlean/jit`, or `~/.cache/numlean/jit`, and later
processes load it from there. The cache is used only in a directory that no other user can write to;
otherwise every process compiles its kernels again.

NumLean's own operations (`+`, `Axpy.axpy`, `*ᵥ`, `maxEntry`, `softmax`, …) are compiled with the
library and need no compiler at run time.

The environment variable `NUMLEAN_JIT` has three values:

* `on`, the default: kernels are compiled when they are needed, and nothing is printed;
* `warn`: the same, with a line on standard error for every kernel compiled or loaded and for every
  failure;
* `off`: nothing is compiled or loaded at run time. A map runs its Lean loop at every size, with
  the same result. A launch without a loop (`Tensor.ofFnK`, `ElemKernel.run`) runs the interpreter,
  which stops the program above 65536 work items
  ({ref "kernel-language-compiled"}[The kernel language]).

Without a C compiler the JIT behaves as with `off`.

## Compiling with the Module

`@[jit_precompile Float64]` on a declaration compiles the kernels that it launches with its module.
The first launch then costs nothing extra, and `NUMLEAN_JIT=off` runs the compiled code too. Code
generic in the scalar lists the scalars:

```lean
@[jit_precompile Float32, Float64]
def scale {R Rs : Type} [RealModelOps R Rs] {n : Nat}
    (c : R) (x : R^[n]) : R^[n] :=
  x.map fun v => c * v
```

The attribute changes neither the declaration nor its result.

## Generic Code

Generic code launches the same kernels as code at a concrete scalar
({ref "generic-code-why"}[Generic code]). The difference is below the floor. A generic function that
is not specialized runs its Lean loop through the dictionary of the model. On the development
machine that takes about 100 ns per entry, where the specialized loop takes about 1 ns. A small
generic function called on short tensors is therefore marked `@[inline]` or `@[specialize]`.

## Under `#eval`

`#eval` runs compiled kernels too, also those of the file it is in. The JIT compiles them while the
file is elaborated:

```lean
def squareAll {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  x.map fun v => v * v

def ramp (n : Nat) : Float64^[n] := ⊞ i => i.val.toFloat
```
```lean (name := evalLarge)
#eval (squareAll (ramp 1000000)).sum
```
```leanOutput evalLarge
333332833333378048.000000
```

The exact sum is `333332833333500000`. The last digits are lost to rounding.

# Threads
%%%
tag := "performance-threads"
%%%

Every launch of a compiled kernel may run on NumLean's pool of threads: the tiles of the matrix
product, the rows of the matrix–vector product, the element-wise updates (`Axpy.axpy`, `•`, the
copies, scatters and gathers through layouts, the rank-one update), and the launches of `map`,
`zipWith`, `Tensor.ofFnK` and kernels of your own. The reductions `sum`, `dot`, `mapSum` and `mapMax`
are one work item or one group, so they run on the calling thread. So does every `for_all_fast` loop
({ref "loops-fast"}[Loops]).

The threads change the speed, never a bit of the result. The groups of a parallel kernel are
independent, and each group runs exactly once, on one thread, with the same code in the same
order, whatever the number of threads.

How many threads a launch may use is decided per launch, from its arithmetic and the schedule of the
tuning table. At `Float64` the default is one thread per 32768 entries of an `Axpy.axpy`, up to the
performance cores. A map with more arithmetic per entry uses threads from fewer entries on. The
process caps it with the environment variable `NUMLEAN_THREADS`, read once at start:

* unset: the performance cores the process may run on (its affinity mask, `taskset`, and the CPU
  quota of its cgroup count; hyper-threads do not);
* `1`: no thread is ever created, and every call runs on the calling thread;
* `N` from 1 to 4096: at most `N` threads on one call, and never more than the allowed CPUs;
* anything else stops the program with a message.

The pool can be asked from a program. {name}`NumLean.KernelLang.Host.Par.threads` is the cap of
this process, and {name}`NumLean.KernelLang.Host.Par.describe` is the machine as the pool sees it
(CPUs, cores, L3 domains, cgroup quota):

```lean (name := parThreads)
open KernelLang.Host in
#check (Par.threads, Par.describe)
```
```leanOutput parThreads
(Par.threads, Par.describe) : BaseIO UInt32 × BaseIO String
```

Calls from several Lean tasks share the pool: a call takes the threads that are free and runs on
its own thread otherwise, and a call made from inside a parallel call runs on its own thread. A
tensor that another task also holds is never written in place; its first update copies it.

# Tuning Tables
%%%
tag := "performance-tuning"
%%%

The sizes at which the dispatch switches and the thread schedules are one table per scalar. The table is fixed when NumLean is built, like a compiler
flag: it is a constant of the library, the same in every module and every run. The default table
was measured on the development machine. Its floors, in entries, for `axpy` and `dot` at `Float64`:

```lean (name := defaultFloors)
#eval
  let t := KernelLang.Host.Tuning.Tables.default.f64
  (t.floor .axpy, t.floor .dot)
```
```leanOutput defaultFloors
(128, 384)
```

To tune for another CPU, run the tuner in the NumLean repository, pinned to one performance core,
and build with the setting `native`. The setting is read by Lake in every `lake build`, also when
NumLean is built as a dependency of your package:

```
taskset -c 3 lake exe numleanTune host    # writes ~/.cache/numlean/host/<cpu>/tuning-v2.txt
NUMLEAN_TUNING_HOST=native lake build     # or NUMLEAN_TUNING_HOST=/path/to/tuning-v2.txt
```

`NUMLEAN_TUNING` is the fallback name of the setting; unset or `default` gives the default tables.
A new setting rebuilds the table and every module that imports it. Nothing is read when a program
runs.

One build computes the same bits in every run. Two builds with different tables may differ in the
last bits of a real float result, because they choose different branches; both stay within the
rounding bounds. A table cannot make a result wrong, only slower. At the complex scalars the
branches agree exactly, so the table changes no bit.

# Avoiding Copies
%%%
tag := "performance-copies"
%%%

An update writes in place when the tensor is not shared, and copies the whole buffer first when it
is ({ref "views-in-place"}[Updates and views]). In a loop, one shared operand means one copy per
pass. Here `0.5 • x` copies `x` in every pass, because `x` is used again in the next one:

```lean
def fresh (k : Float64) : Float64^[4] :=
  ⊞ i => k + i.val.toFloat

def stepsSMul (k : Float64) : Float64^[4] := Id.run do
  let x := fresh k
  let mut y := fresh (2 * k)
  for _ in [0:3] do
    y := y + (0.5 : Float64) • dbgTraceIfShared "x" x
  return y
```
```lean (name := stepsSMul)
#eval stepsSMul 1.0
```
```leanOutput stepsSMul
shared RC x
shared RC x
shared RC x
```
```leanOutput stepsSMul
[3.500000,6.000000,8.500000,11.000000]
```

`Axpy.axpy a x y` names the operand it updates. It reads `x`, writes `y` in place, and allocates
nothing in the loop:

```lean
def stepsAxpy (k : Float64) : Float64^[4] := Id.run do
  let x := fresh k
  let mut y := fresh (2 * k)
  for _ in [0:3] do
    y := Axpy.axpy 0.5 x (dbgTraceIfShared "y" y)
  return y
```
```lean (name := stepsAxpy)
#eval stepsAxpy 1.0
```
```leanOutput stepsAxpy
[3.500000,6.000000,8.500000,11.000000]
```

The other rules of {ref "views"}[Updates and views] in short:

* `reshape` and `curry` reuse the storage; `transpose` copies. A product with a transposed operand
  is {name}`Tensor.conjTransposeMatMul` or {name}`Tensor.matMulConjTranspose`, which read the
  operand through its layout.
* A slice `A[1:, :]&` is a view, not a copy. The products read views, and an update can write
  through one ({ref "views-writing"}[Writing through views]).
* A top-level `def` is always shared: the first update of it copies.

# Kernels, Not Element Loops
%%%
tag := "performance-kernels"
%%%

The rule for every NumLean-based library: whole-tensor work is a whole-tensor operation, and a
loop over entries is for recurrences and index arithmetic ({ref "loops-vs-map"}[Loops]). An
operation reaches the compiled kernels, the threads and the tuned dispatch. A `for_all_fast` loop
over entries reaches none of them: it is sequential compiled Lean, one scalar per pass. A faster
backend reaches every caller of an operation and no hand-written loop.

The same holds one level up. Many small calls each pay the fixed cost of a call, and none is
large enough for the kernels or the threads. Batch them into one call. `k` matrix–vector products
with the same matrix are one matrix–matrix product, with the vectors as the columns of `V`. At `ℝ`
it is the textbook product:

```lean
example {n m k : Nat} (A : ℝ^[n, m]) (V : ℝ^[m, k])
    (i : Fin n) (j : Fin k) :
    (A *ᵥ V)[i, j] = ∑ l : Fin m, A[i, l] * V[l, j] := by
  simp
```

```lean
def A : Float64^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
def V : Float64^[3, 4] :=
  ⊞[[1.0, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]
```

One call:

```lean (name := batched)
#eval A *ᵥ V
```
```leanOutput batched
[1.000000,2.000000,3.000000,6.000000]
[4.000000,5.000000,6.000000,15.000000]
```

The same products one column at a time are four calls of the matrix–vector product, each too
small for a kernel. The numbers agree, stored as a tensor of columns:

```lean (name := perColumn)
#eval (⊞ (j : Fin 4) => A *ᵥ (V[:, j]&).toView :
  Float64^[2]^[4])
```
```leanOutput perColumn
[[1.000000,4.000000],[2.000000,5.000000],[3.000000,6.000000],[6.000000,15.000000]]
```

A stack of different matrices is one {name}`Tensor.batchMatMul`, and one matrix against a stack
is {name}`Tensor.batchMatMulSharedLeft` ({ref "arithmetic-products"}[Arithmetic]). Data is kept
in multi-index tensors `R^[n, m]`, never a flat `R^[n * m]` indexed by hand: `reshape` between the
two is free, and only the multi-index form reaches the products.

## Measuring

Measure a compiled program, not `#eval`. `#eval` interprets the functions of the file it is in, so
it times the interpreter wherever a kernel is not running. The first launch of a kernel may include
its compilation ({ref "performance-jit"}[above]), so run the function once before the clock starts. A
timing harness is ordinary `IO` code, run from the `main` of
an executable. `IO.lazyPure` makes the pure computation run between the two clock reads:

```lean
def timeSquares (n : Nat) : IO Unit := do
  let x := ramp n
  let _ ← IO.lazyPure fun _ => (squareAll x).sum
  let t₀ ← IO.monoNanosNow
  let s ← IO.lazyPure fun _ => (squareAll x).sum
  let t₁ ← IO.monoNanosNow
  IO.println s!"sum {s}: {(t₁ - t₀) / 1000} µs"
```

Run it once with `NUMLEAN_THREADS=1` and once without, on an idle machine. The numbers depend on
the machine, the build's table and the load, so this manual prints none.

## Other Devices

NumLeanOpenCL, a separate package, runs the same tensor operations as OpenCL kernels on a GPU or
another OpenCL device; code written as whole-tensor operations is what it can take over.

```lean -show
end PerformanceChapter
```
