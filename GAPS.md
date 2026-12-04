# Gaps found while writing the manual

One line per gap: `- [<Library>] <what>. Hit in <chapter>. Workaround: <…|none>.` The manager moves them into the
libraries' roadmaps.

- [NumLean] No whole-tensor conversion between element types (`Float32^[I]` ↔ `Float64^[I]`, integers → floats); `Tensor.map` is `K → K` only. Hit in Tensors. Workaround: `⊞ i => x[i].toFloat`.
- [NumLean] Printing a float tensor uses core `Float.toString` (six fixed decimals, no exponent): `1e-20` prints as `0.000000`, `1e20` as 21 digits; long tensors are not abbreviated. Hit in Tensors. Workaround: none.
- [NumLean] An unannotated literal `⊞[1.0, 2]` is typed and printed `Float^[2]`, an annotated one `Float64^[2]`, so both names of the same type show up in output. Hit in Tensors. Workaround: annotate with `Float64^[n]`.
- [NumLean] No broadcasting and no `axis` argument for reductions: `A + x` (matrix plus row), `x + c`, and sums/maxima along one axis are not available. Hit in Arithmetic and Reductions. Workaround: `⊞ i j => A[i, j] + x[j]`, `x.map (· + c)`, row sums `A *ᵥ 1`, column sums `1 *ᵥ A`.
- [NumLean] No entry-wise (Hadamard) product or quotient operator on tensors: `x * y` has no instance. Hit in Arithmetic and Reductions. Workaround: `x.zipWith (fun a b => a * b) y`.
- [NumLean] `maxEntry`, `minEntry` and `mapMax` take only nonempty vectors `K^[n + 1]`; a matrix or a `Float64^[n]` cannot be passed. Hit in Arithmetic and Reductions. Workaround: `(A.reshape h(6)).maxEntry`; take `Float64^[n + 1]` in generic code.
- [NumLean] `compile_map` (the default argument of `map`/`zipWith`/`mapSum`) rejects branches and calls to user functions, even `@[inline]` ones, with "could not synthesize default value for parameter 'hk'". Hit in Arithmetic and Reductions. Workaround: write the body inline with `ROps.min`/`ROps.max`, or `⊞ i => f x[i]` (no kernel).
