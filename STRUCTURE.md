# Proposed manual structure (draft 2026-12-04, for review)

One Verso manual for NumLean, NumLeanAD and SciLean, written against their `main`
(NumLean main `8ce137ad` and SciLean/NumLeanAD bumped to it). Every example is a checked `lean` block with
its `leanOutput`.

## AI warning

Every page carries a banner "this manual is purely AI-generated" (Tomáš, 2026-12-04): `extraContents` +
`extraHead` in `ManualMain.lean`. The title page says it too.

## Style (modelled on Tomáš's NumPy quickstart in SciLeanDocs)

- Short declarative sentences. Every claim is followed by a checked example and the output Lean printed.
- Errors are shown with the real compiler output (`+error`), and setup blocks are hidden (`-show`).
- Each chapter is organized around a familiar task or textbook statement. Where a feature is missing, the chapter says so and gives the user-level workaround as code.
- A spec is stated first, in textbook form at ℝ. The program and its Float behaviour come after.
- No exercises, "Try it" boxes, reader-path menus or hedging.
- Only human-facing files are cited: tier 1 in NumLean, `Topic`/`TopicSpec`/`Basic`/`Spec` in SciLean.
  `Internal/` is never cited.

## Front matter

1. **Introduction.** What the three libraries are and how they fit together: a program generic in the scalar
   `R`, run at `Float64` and reasoned about at `ℝ`. What is proved, what is tested, and what is trusted
   (NumLean `TRUSTED.md`). Sources: the SciLeanIntro post
   (Tomáš: take inspiration from it; also for the ground-state capstone), NumLeanIntro and VisionForSciLean.
2. **Setup.** Lakefile, the `-mfma -ffp-contract=off` flags, native code (`precompileLibrary`, the thread
   pool), `NUMLEAN_THREADS`, `lake lean` vs `lake env lean`.

## Part I: Arrays (NumLean)

Written from scratch; the SciLeanDocs quickstart is a style model only (outdated, Tomáš 2026-12-04). Part I
covers what Parts II–IV use: `R^[n]` and `R^[n, n]` states, product and complex states, in-place updates,
norms and inner products, generic `R`, and statements at ℝ.

3. **Tensors.** `X^[I]` = `Tensor X I`, `Float^[n]`, `Float^[n, m]`, `⊞ i => …` and `⊞[…]` literals,
   `0`/`replicate`, reading `x[i, j]` (bounds), shape, printing, element types (no implicit promotion).
4. **Arithmetic and reductions.** `+`, `•`, `map`/`zipWith`, `sum`/`mapSum`, `dot`, `maxEntry`,
   `rnorm`/`norm₂`, `*ᵥ` (matrix–vector, matrix–matrix), `outer`, `logSumExp`/`softmax`. Functions
   generic in dimensions. No broadcasting, said plainly.
5. **Index types and shapes.** `Fin n`, products, hierarchical `X^[[I,J],K]`, `IndexType`, `Idx`/`Idx64`, raw
   integer indices with `idx_bounds`, `reshape`/`transpose`/`curry`/`reindex`, `NDArray` (runtime rank).
   Showcase (Tomáš): the choice of index type gives a triangular matrix that stores only its triangle
   (`Index/Triangular`).
6. **Updates and views.** Value semantics, in-place updates when unshared (`x.set`, `xs[i] := v`), slices
   `A[2:5, :]&`, writing through views, `CopyInto`. Needed for the `*InPlace` solvers and the heat equation.
7. **Loops.** `for_all`, `for_all_fast`, `Fold`, ranges; when a loop and when a map.
8. **Scalars.** Float64/32, Complex64/32, `DoubleDouble`, ℝ/ℂ; `ROps`/`RCOps`/`FieldOps`,
   `RealModelOps`/`ComplexModelOps`.
9. **Generic code.** The `{R Rs} [RealModelOps R Rs]` binder, the operation classes on states (`Axpy`,
   `Inner`, `RNorm`, …), product states `R^[n] × R^[m]` and complex states as vectors. One function
   run at Float64 and Float32. This is what SciLean's solver signatures and NumLeanAD's generic `!` forms assume.
10. **Reasoning at ℝ.** `ToReal`, `LawfulRealModelOps`, `toRn`/`toRealMatrix`, `open scoped NumLean.Bridge`;
    a program and its exact theorem (idea from the `reflect` example of NumLeanIntro). Prepares the
    reading of SciLean's `TopicSpec` theorems.
11. **Finite precision.** Rounding bounds (`unitRoundoff`, `gamma`, the gemv bounds), which float facts
    may be stated (those true for every IEEE evaluation order), `ErrorFree`/`DoubleDouble`, `machinePrec`.
    Source: NumLean `ai/notes/manual_finite_precision.md`.
12. **Small tensors.** `SmallTensor` and when to use it (det, cross product, register-resident data).
13. **Gather, scatter and sparse.** `Indirect`, `Lookup`, `Ragged`, sparse formats (COO, CSR/CSC).
14. **Performance.** What makes a map fast (one launch above a floor, the JIT, `@[jit_precompile]`),
    threads, tuning tables, the "kernels, not flat loops" rule. NumLeanOpenCL gets a pointer only.
15. **The kernel language (brief).** One short chapter, a taste only: an element kernel with `kernel%`, a
    `kernel_fn` with `spec`/`impl`/`correct`, launching it on tensors, and how it reaches compiled C on the host
    (the JIT, `kernel_precompile`). Points to the grammar (`NumLean/Kernel/Notation/Syntax.lean`) and the examples
    (`Tests/Kernel/Notation/Programs.lean`, `Tests/Kernel/Lib/Examples/`). NumLeanAD's AD of kernels
    (`NumLeanADKernel`) gets one sentence.

## Part II: Differentiation (NumLeanAD)

16. **Derivatives.** `set_default_scalar`, `∂`, `∂>` (JVP), `<∂` (VJP), `∇`, forward vs reverse mode, and
    dual numbers. This is the book's Symbolic Differentiation and Automatic Differentiation chapters,
    retargeted.
17. **Computing derivatives.** The `!` forms, `rewrite_by autodiff`, and the program/theorem pattern
    (`def g := ∇! …` / `theorem : g = ∇ …`). Generic `R` with `assuming lawful`.
18. **Your own functions.** The `autodiff foo in x y` command and the `@[autodiff]` attribute, what gets
    generated (`foo.revDeriv` and the rule), hand-written `@[data_synth]` rules, and the `data_synth` tactic.
19. **Structures.** `derive_ad_structure` (the Vector3 and particle tests).
20. **Tensors, loops and side conditions.** The Tensor rules, `for_all_fast` loops, `x ≠ 0` and domain
    side conditions (`disch`, `assuming`).
21. **Limits.** Unsupported constructs (`match`, non-vector `let`s, the 4-argument limit), the error
    messages, and kernel-check cost. Monadic, vectorized, tape and kernel AD are listed as experimental.

## Part III: Numerical methods (SciLean)

22. **Conventions.** `Config`/`Status`/`Result` and checking `status` before using a result. Oracles are
    plain closures (`fdf`, `fg`, `fjac`). State classes (`Axpy`, `Inner`, `RNorm`), and why `rnorm`
    instead of `‖·‖`. How specs read: status-conditional, textbook-equality and error-bound theorems at ℝ.
    Source: `SciLean/Basic.lean`.
23. **Root finding.** Bracketing, secant, Newton, and systems. The derivative comes from NumLeanAD (`∂>!`),
    with finite differences as the alternative.
24. **Quadrature.** Fixed rules, certified Gauss–Legendre, adaptive `integrate`, and infinite intervals.
25. **Interpolation.** 1D methods, spline boundary conditions, Chebyshev, 2D.
26. **Linear algebra.** LU/Cholesky/tridiagonal, QR and least squares, Schur/SVD, Arnoldi/Lanczos, CG/GMRES.
27. **Optimization.** `minimize` (L-BFGS, GD, line searches), Newton, Nelder–Mead, 1D. Gradients from
    NumLeanAD's `∇!`.
28. **ODEs.** `solve`/`solveFixed`/`solveUntil`, tableaus, dense output, events, in-place forms. States
    beyond `R^[n]` (product and complex states, from `UsageGeneral`).
29. **Finite differences and conservation laws.** Stencils, derivatives, Laplacians, WENO, flux schemes,
    SSP-RK.

Each chapter follows the same pattern:
- the problem, stated mathematically (no SciPy comparisons; Tomáš 2026-12-04)
- the call
- the result and status
- what the `TopicSpec` theorem guarantees, shown with `#check`
- what does not carry over to Float

Sources: `SciLeanExamples/Usage.lean` and the area docstrings.

## Part IV: Worked examples (all three libraries)

30. **Harmonic oscillator.** Hamilton's equations from `∇ H` (NumLeanAD) into `ODE.solve` (SciLean), and
    energy drift per method (the book's example, redone).
31. **Fitting a model.** Least squares or Rosenbrock with an AD gradient into `minimize`, compared with a
    finite-difference oracle.
32. **Heat equation by the method of lines.** Built from the `Usage` tour, in place.
33. **Parameter through an ODE.** The stiffness of an oscillator for a target frequency, needing a gradient
    through a time stepper. *Risky:* SciLean's solvers have no AD rules, so this needs a user-written
    stepper or forward sensitivities. Writing it will turn up a real gap.
34. **Ground state on a ring.** Spec (infimum of the energy), generic program, and the approximation
    theorems. This is the capstone, from `SciLeanExamples/Schrodinger*`.

## Appendices

- Notation table: tensor, slicing and derivative notation.
- Reading error messages: shape, instance, bounds, and AD "no rule for …" errors.
- Class map: `ROps` / `LawfulROps` / `LawfulRoundingROps` / `RealModelOps` / `ToReal`.

## Not in the manual

Translation tables (NumPy → NumLean, SciPy/Julia → SciLean) and the SciLeanDocs quickstart itself: dropped
(Tomáš, 2026-12-04). Book material that rests on old SciLean: `fun_trans` internals, `approx`/`approx_limit`, `solve x, …`,
`DataArray`. Also left out: the old NumLeanManual's prose and exercises, and contributor material
(`ai/notes`, layout rules). A CNN example is left out until NumLean has a convolution.

## Process

- One chapter per commit, and every chapter builds (`lake build`). A missing feature or friction found
  while writing becomes a node in that library's roadmap, with `wantedBy` set to this manual. Workarounds
  stay in the chapter text.
- Pins move together: one NumLean commit for the workspace, the same one SciLean and NumLeanAD pin.
