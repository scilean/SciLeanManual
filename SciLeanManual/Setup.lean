import VersoManual
import NumLean
import NumLeanAD
import SciLean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open NumLean NumLeanAD SciLean

#doc (Manual) "Setup" =>
%%%
tag := "setup"
%%%

A project that uses NumLean, NumLeanAD and SciLean is an ordinary Lake package with three
`require`s. It needs the toolchain of the three libraries, Mathlib's build cache, two C compiler
flags, and `lake lean` rather than `lake env lean` for checking a file from the command line. This
chapter sets up such a package.

The easiest way to start is to fork the [example project](https://github.com/scilean/SciLeanExample).
It has the setup of this chapter, and one small program for each library. It also requires
NumLeanOpenCL, which needs an OpenCL device; its `README.md` says how to leave a library out.

# The Lakefile
%%%
tag := "setup-lakefile"
%%%

The `lakefile.lean` of a package `MyProject` that uses all three libraries:

```
import Lake
open Lake DSL

package MyProject where
  -- Required by every NumLean downstream.
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

-- The release tag; all three libraries are released together, with the same version.
require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "v4.37.0-rc2"

require SciLean from git
  "git@github.com:scilean/SciLean.git" @ "v4.37.0-rc2"

-- NumLeanAD lives in the GitHub repository `scilean/LeanAD`.
require NumLeanAD from git
  "git@github.com:scilean/LeanAD.git" @ "v4.37.0-rc2"

@[default_target]
lean_lib MyProject where
```

These are the pins of this manual. Its `lakefile.lean` has the same three `require`s, and one more
for Verso.

The three libraries must use the same NumLean. At a release tag they do: the tagged commit of
SciLean and of NumLeanAD requires NumLean at the same tag. Mathlib is not required directly: it
comes in through NumLean, at the tag `v4.37.0-rc2`. To move to a newer release, change the tag in
each `require` and in `lean-toolchain`, then run `lake update`.

A package written as `lakefile.toml` sets the flags with one line (the file `lakefile_alt.toml` of
the example project is a complete one):

```
moreLeancArgs = ["-mfma", "-ffp-contract=off"]
```

# Toolchain and Mathlib
%%%
tag := "setup-toolchain"
%%%

The file `lean-toolchain` names the Lean of all three libraries and of Mathlib `v4.37.0-rc2`:

```
leanprover/lean4:v4.37.0-rc2
```

Mathlib is never built from source. Its compiled files come from its cache:

```
lake update
lake exe cache get
lake build
```

`lake update` resolves the pins and writes `lake-manifest.json`. Mathlib's update hook then runs
`lake exe cache get` itself, unless the `lake` on the path is of another Lean version than
`lean-toolchain` names; it says so in that case. Run `lake exe cache get` again after every change
of the manifest. If `lake build` starts compiling files `Mathlib/…`, the cache is missing: stop it
and get the cache.

The first `lake build` is still long. NumLean is a precompiled library (see
{ref "setup-native"}[below]), and its shared library needs the shared libraries of its
dependencies. Lake builds them from the C files of the cache. For Mathlib this is about 40 minutes
of CPU time and 0.5 GB on disk (NumLean's `README.md`). Later builds reuse them.

# The C Flags
%%%
tag := "setup-flags"
%%%

NumLean specializes its generic code in the package that calls it, so a downstream package
compiles NumLean code with its own C flags. Every package that requires NumLean, directly or
through SciLean or NumLeanAD, sets

```
moreLeancArgs := #["-mfma", "-ffp-contract=off"]
```

The two flags go together:

* `-mfma` lets clang compile `Float.fma` and `Float32.fma` to one `vfmadd` instruction. Without it
  the x86-64 baseline has no FMA3, and `fma` is a call into libm: correct, but slower.
* `-ffp-contract=off` forbids clang to fuse any other `a * b + c` of Lean code into an FMA. A fused
  `a * b + c` is rounded once instead of twice. The rounding theorems of
  {ref "finite-precision"}[Finite precision] model exactly the FMAs the code writes, and the
  error-free transformations rely on every other operation being rounded on its own. A
  contracting compiler makes the code differ from what they describe.

GCC contracts by default (`-ffp-contract=fast`), and `-ffast-math` breaks more. The C of every
compiled kernel checks its flags: under `-ffast-math` or `-ffinite-math-only` it does not compile,
and with contraction or flushed subnormals the program stops at the first call of the kernel with
a message. Binaries need an x86-64 CPU with FMA3 (Haswell or newer).

The flags also go on single `lean_lib` and `lean_exe` targets, if the package sets them there
instead.

# Native Code and Threads
%%%
tag := "setup-native"
%%%

NumLean's lakefile builds the library with `precompileLibrary := true`. Lake compiles it into one
shared library, `libNumLean_NumLean.so`, and loads it for every module that imports NumLean from
outside it. `#eval` in such a module then runs the same compiled kernels a program runs. Loading
it adds about 2.5 s to the start of every importing file.

NumLean has two C files of its own: the thread pool of its compiled kernels (`c/numlean_par.c`) and
the loader of the kernels that are compiled at run time (`c/numlean_jit.c`). Lake compiles them with
the system C compiler `cc` and links them into NumLean's shared library and into every executable
that imports NumLean. An executable of a downstream package needs nothing more in its lakefile:

```
lean_exe mytool where
  root := `Main
```

A program that maps a function of its own over a tensor of a few hundred entries compiles that kernel
at its first call, with the `clang` of the Lean toolchain, and keeps it on disk.
{ref "performance-jit"}[The JIT] has the settings, and the way to compile such kernels at build time.

Large calls of compiled kernels run on the pool. The environment variable `NUMLEAN_THREADS` caps
the threads of one call: unset, all performance cores the process may use; `1`, no thread is ever
created. It is read once per process, and it changes the speed only, never a bit of a result.
{ref "performance-threads"}[Performance] has the details.

# Checking a File from the Command Line
%%%
tag := "setup-lake-lean"
%%%

`lake lean File.lean` builds the imports of the file, then runs Lean on it with the shared
libraries of the workspace loaded. `lake env lean File.lean` only sets the search paths. It
loads no shared library, so `#eval` cannot run NumLean's native code. On the first file of the
next section, `lake env lean` fails at every `#eval`:

```
First.lean:10:0: error: Could not find native implementation of external declaration
  'NumLean.FastLiterals.floatOfScientificFast' (symbols
  'lp_NumLean_NumLean_FastLiterals_floatOfScientificFast___boxed' or
  'lp_NumLean_NumLean_FastLiterals_floatOfScientificFast').
```

`lake lean` on the same file prints the three results. `lake build` of a module loads the shared
libraries too, which is how this manual evaluates its examples.

# A First File
%%%
tag := "setup-first-file"
%%%

```lean -show
namespace SetupChapter
```

A file that imports the three libraries and runs one thing from each:

```
import NumLean
import NumLeanAD
import SciLean

open NumLean NumLeanAD SciLean
```

NumLean: a vector of `Float64` and its squared norm, `1 + 4 + 9`.

```lean (name := firstDot)
def x : Float64^[3] := ⊞[1.0, 2, 3]

#eval x.dot x
```
```leanOutput firstDot
14.000000
```

NumLeanAD: the gradient of `v ↦ ‖v‖² / 2` is `v`. The default scalar tells the derivative notation
which scalar to differentiate over ({ref "derivatives"}[Derivatives]).

```lean (name := firstGrad)
section
set_default_scalar Float64

def grad (v : Float64^[3]) : Float64^[3] :=
  ∇! (w := v), w.dot w / 2

#eval grad x
end
```
```leanOutput firstGrad
[1.000000,2.000000,3.000000]
```

SciLean: the adaptive quadrature `∫₀^π sin t dt = 2` ({ref "quadrature"}[Quadrature]).

```lean (name := firstQuad)
#eval (Quad.integrate ROps.sin (0 : Float64) ROps.pi).value
```
```leanOutput firstQuad
2.000000
```

Saved as `First.lean` in the package, the file prints the same three values with
`lake lean First.lean`.

```lean -show
end SetupChapter
```
