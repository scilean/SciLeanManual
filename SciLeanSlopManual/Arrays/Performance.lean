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
copies on the way. This chapter covers the dispatch of the whole-tensor operations, the compiled
code of `map` and `zipWith`, the threads, the tuning table, and copies. The rule that follows from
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

`x.map f` has two default arguments ({ref "arithmetic-map"}[Arithmetic]). The tactic `compile_map`
reads the lambda `f` and finds its tree, a {name}`NumLean.MapExpr`, with a proof that the tree
computes `f`. Then `map_code` finds compiled code for that tree. At `Float64` and `Float32`,
inside a declaration, `map_code` compiles the kernel of the tree to C and declares it next to the
declaration as `<decl>.map_1`, `<decl>.map_2`, …:

```lean
def softplus {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  x.map fun v => ROps.log (1 + ROps.exp v)
```
```lean (name := softplusKernel)
#print softplus.map_1
```
```leanOutput softplusKernel
@[reducible] def PerformanceChapter.softplus.map_1 : ℕ → KernelLang.Kernel :=
((MapExpr.lit 1).add (MapExpr.var 0).exp).log.mapFam
```

The tree is the lambda as written: `1 + exp v`, then `log`. Nothing is reassociated or simplified.

Each call site compiles its own kernel. Two maps in a row are two kernels and two passes over the
storage:

```lean
def squarePlusOne {n : Nat} (x : Float64^[n]) :
    Float64^[n] :=
  (x.map fun v => v * v).map fun v => v + 1
```
```lean (name := twoKernels)
#check (@squarePlusOne.map_1, @squarePlusOne.map_2)
```
```leanOutput twoKernels
(squarePlusOne.map_1, squarePlusOne.map_2) : (ℕ → KernelLang.Kernel) × (ℕ → KernelLang.Kernel)
```

One lambda with the whole body is one kernel and one pass. `compile_map` does not inline calls
to other functions, so the body is written out:

```lean
def squarePlusOne₁ {n : Nat} (x : Float64^[n]) :
    Float64^[n] :=
  x.map fun v => v * v + 1
```

Compiling a call site costs about half a second of elaboration. At run time the compiled kernel is
used from a size on (the key `map` of the tuning table; `zip` for `zipWith`), NumLean's loop below
it. The compiled kernel evaluates the same expression in the same order, so for maps the choice
changes no bit.

## Where No Kernel Is Compiled

`map_code` compiles only where the scalar is `Float64` or `Float32` and the code is inside a
declaration. Elsewhere the map runs NumLean's loop over the storage, specialized to `f`:

* *Generic code.* A map in a function generic in `R` has no kernel, and neither has a function
  that calls it at `Float64`. {ref "generic-code-why"}[Generic code] shows this and why. A map that
  must run as a compiled kernel is written in a function at the concrete scalar.
* *`mapSum` and `mapMax`.* The map-reductions take the tree but have no `map_code` argument. They
  run NumLean's loop. The exceptions are `maxEntry` and `minEntry` (and so `softmax` and
  `logSumExp`), whose two fixed trees the library compiled once.
* *`⊞ i => …`.* A tensor built from a function of the index is no map: no tree, no kernel, an
  index computation per entry ({ref "loops-vs-map"}[Loops]).

These run NumLean's compiled loops, on the calling thread.

## Under `#eval`

The C of a kernel compiled at a call site exists only in the C of the module that declares it.
`#eval` in that same module interprets the module, so it has no access to that C. Below the floor
of the table the call runs NumLean's loop and works:

```lean
def squareAll {n : Nat} (x : Float64^[n]) : Float64^[n] :=
  x.map fun v => v * v

def ramp (n : Nat) : Float64^[n] := ⊞ i => i.val.toFloat
```
```lean (name := evalSmall)
#eval (squareAll (ramp 10)).sum
```
```leanOutput evalSmall
285.000000
```

Above the floor the call needs the compiled kernel, and the evaluation stops:

```lean +error (name := evalLarge)
#eval (squareAll (ramp 1000000)).sum
```
```leanOutput evalLarge
Could not find native implementation of external declaration 'PerformanceChapter.squareAll.map_1.m1.cert64' (symbols 'lp_SciLeanSlopManual_PerformanceChapter_squareAll_map__1_m1_cert64___boxed' or 'lp_SciLeanSlopManual_PerformanceChapter_squareAll_map__1_m1_cert64').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
```

A map written directly in `#eval` is compiled as well, as `_eval.map_1`, and stops the same way:

```lean +error (name := evalInline)
#eval ((ramp 100000).map fun v => v * v).sum
```
```leanOutput evalInline
Could not find native implementation of external declaration '_eval.map_1.m1.cert64' (symbols 'lp_SciLeanSlopManual___eval_map__1_m1_cert64___boxed' or 'lp_SciLeanSlopManual___eval_map__1_m1_cert64').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
```

The map-reductions and the library's operations have no such limit. The same sum of squares as a
`mapSum` runs at any size:

```lean (name := evalMapSum)
#eval (ramp 100000).mapSum fun v => v * v
```
```leanOutput evalMapSum
333328333350000.000000
```

A program built with `lake build` (an executable) has the C and runs the kernel. So does `#eval`
in a module that imports the declaring module, when that module belongs to a library built with
`precompileLibrary := true`, as NumLean is ({ref "setup"}[Setup]). The library's own kernels
(`+`, `Axpy.axpy`, `*ᵥ`, …) are always available under `#eval`.

# Threads
%%%
tag := "performance-threads"
%%%

Some compiled kernels run their work on NumLean's pool of threads: the tiles of the matrix
product, the rows of the matrix–vector product, the element-wise updates (`Axpy.axpy`, `•`, the
copies, scatters and gathers through layouts, the rank-one update), and the maps and zips that
`map_code` compiles at a call site. The reductions `sum`, `dot` and `mapSum` run on the calling
thread. So does every `for_all_fast` loop ({ref "loops-fast"}[Loops]).

The threads change the speed, never a bit of the result. The groups of a parallel kernel are
independent, and each group runs exactly once, on one thread, with the same code in the same
order, whatever the number of threads.

How many threads a call may use is decided per call, from its size and the schedule of the tuning
table. For element-wise kernels at `Float64` the default schedule is one thread per 32768 entries,
up to the performance cores. The process caps it with the environment variable `NUMLEAN_THREADS`,
read once at start:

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

The sizes at which the dispatch switches, the floors of the compiled maps, and the thread
schedules are one table per scalar. The table is fixed when NumLean is built, like a compiler
flag: it is a constant of the library, the same in every module and every run. The default table
was measured on the development machine. Its floors, in entries, for `map`, `axpy` and `dot` at
`Float64`:

```lean (name := defaultFloors)
#eval
  let t := KernelLang.Host.Tuning.Tables.default.f64
  (t.floor .map, t.floor .axpy, t.floor .dot)
```
```leanOutput defaultFloors
(4096, 128, 384)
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

Measure a compiled program, not `#eval`. `#eval` interprets the functions of the file it is in,
and a compiled map above its floor does not run there at all
({ref "performance-maps"}[above]). A timing harness is ordinary `IO` code, run from the `main` of
an executable. `IO.lazyPure` makes the pure computation run between the two clock reads:

```lean
def timeSquares (n : Nat) : IO Unit := do
  let x := ramp n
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
