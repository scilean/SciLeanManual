# SciLeanManual: rules for agents writing chapters

**This manual is purely AI-generated, and every page must say so.** The banner comes from `ManualMain.lean`
(`extraContents`/`extraHead`), and the title page says it too. Never remove or weaken either.

`STRUCTURE.md` holds the plan, one paragraph per chapter. Write the chapter you are given and touch no other
chapter, part file, root file or plan.

## Names

The AD library is **NumLeanAD** (Lake package and modules `NumLeanAD`). Its GitHub repository happens to be
called `LeanAD`; never call the library LeanAD in the text.

## Sources

- Read the libraries **at the pinned commits**, in `.lake/packages/NumLean`, `.lake/packages/SciLean` and
  `.lake/packages/NumLeanAD`. Do not use the checkouts under `~/scilean` or `~/Documents`: they
  may be at other commits.
- Cite only human-facing files. In NumLean that is tier 1, `X.lean`, not `XLemmas.lean` and not
  `Internal/`. In SciLean that is `Basic`/`Spec`/`<Topic>`/`<Topic>Spec`, not `Internal/`. NumLeanAD: notation,
  `autodiff`, `derive_ad_structure`, `data_synth`, rules.
- Good material:
  - NumLean: `README.md`, `NumLean/README.md`, `NumLean/Algebra/README.md`, `ai/notes/manual_finite_precision.md`,
    and the tier-1 docstrings.
  - SciLean: `SciLean/Basic.lean`, `SciLeanExamples/Usage.lean`, `UsageGeneral.lean`, `Schrodinger*.lean`.
  - NumLeanAD: `Tests/NumLeanADNumLeanTests/NotationTest.lean`, `AutodiffTest.lean`, `Vector3Test.lean`,
    `ParticleTest.lean`, `Benchmarks/NumLeanADGradBench/`. Its README is stale; `AGENTS.md` is accurate.
  - Tests in all three show working code.
- Style model, not text source: `~/scilean/SciLeanDocs/SciLeanManual/NumLean/Quickstart.lean` (Tomáš's own
  writing). Its API is outdated, so never copy its code without checking it builds here.
- Inspiration for the introduction and the ground-state chapter: `~/scilean/SciLeanDocs/SciLeanBlog/Posts/SciLeanIntro.lean`.

## Style

- Short declarative sentences, one idea per paragraph. Each claim is followed by a checked example and the
  output Lean produced.
- No exercises, no "Try it" boxes, no reader-path menus, no hedging, no marketing.
- Show errors with the real compiler output (`+error`). Hide setup blocks (`-show`).
- When a feature is missing, say so plainly and give the user-level workaround as code.
- State a spec first, in textbook form at ℝ. The program and its Float behaviour come after.
- **Do not compare with SciPy, NumPy or other libraries** (Tomáš, 2026-12-04: "the text mentions SciPy too much").
  State the problem mathematically and describe the library on its own terms: no "as in SciPy", no SciPy columns in
  tables, no `np.`/`scipy.` names. Only the Introduction may name them, once.
- The reader knows Lean and numerics. Explain the library, not Lean basics or textbook numerics.
- Lean style:
  - named binders before `:`; shared binders in `variable`
  - multi-index tensors `R^[n, m]` with `x[i, j]`, never a flat `R^[n * m]` indexed by hand
  - whole-tensor operations and kernels, not flat element loops, where the library offers them
  - readable statements: let-named constants, norms rather than index sums
- Length:
  - about 150–400 lines of Verso source per chapter, not counting checked output blocks (with them, Part I
    chapters came out at 490–630 lines; do not go far beyond that)
  - brief chapters (the kernel language, limits) about 60–150 lines
  - appendices as long as the tables need

## The generic scalar binder

Code generic in the scalar is written `{R Rs : Type} [RealModelOps R Rs]`, also when it maps kernels (`map`,
`zipWith`, `mapSum`, `maxEntry`, …): since NumLean's kernel launch (December 2026) the model carries the backend
in its field `toKernelOps : KernelOps R`. `TensorKernelOps`, `LawfulTensorKernelOps` and the `cmap` family no longer
exist. Complex code generic in `K` adds `[PairStorage R K Rs Ks] [ComplexPairMapArith R K]` to map kernels.
The chapter "Generic Code" (tag `generic-code`) explains this once. Other chapters use the binder and link there. Norms are written `‖x‖₂` and
`‖x‖₂²` (NumLean's notation for `RNorm.rnorm`, `RNorm.rnormSq`), never `RNorm.rnorm x` in code.

## Verso

- Chapter files are `#doc (Manual) "Title" =>`, with a `%%% tag := "…" %%%` block (keep the stub's tag) and `#`
  sections inside.
- Add the `import`s the chapter needs (`NumLean`, `SciLean`, `NumLeanAD`, or narrower modules) and
  `open Verso.Genre Manual` plus `open Verso.Genre.Manual.InlineLean`.
- Code blocks:
  - A ```` ```lean name ```` block with `#eval` or `#check`, followed by a ```` ```leanOutput name ```` block,
    fails the build when the output differs. The error shows the actual output; paste it.
  - `+error` marks a block that must fail; `-show` hides a block.
  - Blocks of one file share one Lean scope, in file order.
  - Use a `namespace` per chapter when defining names, to avoid clashes.
- **No Markdown pipe tables** (`| a | b |`): Verso renders them as raw text. Use the directive
  `:::table +header` with `*` rows and `  *` cells (example: `SciLeanManual/Arrays/Scalars.lean`).
- Inline code: `{lean}`term``, and `{name}`Decl`` for library names (both checked).
- Cross-references: `{ref "tag"}[text]`. See how `.lake/packages/verso-manual/Manual/` uses them.
  Link only to tags that exist **in committed files** (`git grep 'tag := "…"'`): a chapter's own tag from its stub
  always exists; section tags of a chapter that is still being written do not, and break the site build.
- `lake build` evaluates with NumLean's native code loaded.
- Quick checks of a scratch file: `flock .lake/manual-build.lock timeout 600 lake lean <file>` (loads NumLean's
  native code; plain `lake env lean` cannot `#eval` tensors). Keep scratch files in your scratchpad, not the repo.
  The scratchpad is shared by all parallel agents: use your own subdirectory named after your chapter tag, and
  append gap lines to `GAPS.md` directly, never via an intermediate file.
- Read the finished chapters before yours (`SciLeanManual/Arrays/*.lean`) and link to them with `{ref "tag"}`
  instead of re-explaining. Check `GAPS.md` before adding a line, so you do not log the same gap twice.

- NumLeanAD: outside the chapter "Your Own Functions", use the attribute `@[autodiff x]`, never the command
  `autodiff f in x`: the command creates root-level `_proof_N` names that clash between chapter modules and break
  the whole-manual build.

## Building and committing

- Build only your chapter, under the shared lock, with a time limit:
  `flock .lake/manual-build.lock timeout 1800 nice lake build SciLeanManual.<Part>.<Chapter>`
  The first build of a chapter that imports SciLean or NumLeanAD takes a few minutes; later ones are faster.
- Never wait for a build with `until ! pgrep -f "<pattern>"`: the pattern is in the waiting shell's own command line,
  so `pgrep` always matches itself and the loop never ends (one agent lost 2 hours this way). `flock` already waits.
- Never run `lake clean`, `lake update` or `lake exe cache get`, and never edit `.lake/packages`.
  Never build Mathlib: if a build starts compiling `Mathlib/…`, stop it and report.
- Commit only your chapter file, under the same lock (never `GAPS.md`: the manager commits it):
  `flock .lake/manual-build.lock git commit -m "Chapter: <Title>" -- <files>`
  End the message with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.
- The chapter must build without errors before you commit. Fix your own warnings.
- **After every commit, run `scripts/site.sh`.** It builds the committed manual (HEAD, in the worktree `.lake/site`)
  and regenerates the HTML under the lock, so Tomáš can read chapters as they land. Other agents' unfinished
  chapters do not affect it. Do not run `lake build` for the whole manual separately.

## Gaps

When something users would need is missing, awkward or wrong in a library, append one line to `GAPS.md` with
`echo '…' >> GAPS.md` (append only: never rewrite or reorder the file, other agents append in parallel):
`- [<Library>] <what>. Hit in <chapter>. Workaround: <…|none>.`
Do not edit the libraries.
