# Gaps found while writing the manual

One line per gap: `- [<Library>] <what>. Hit in <chapter>. Workaround: <…|none>.` The manager moves them into the
libraries' roadmaps.

- [NumLean] No whole-tensor conversion between element types (`Float32^[I]` ↔ `Float64^[I]`, integers → floats); `Tensor.map` is `K → K` only. Hit in Tensors. Workaround: `⊞ i => x[i].toFloat`.
- [NumLean] Printing a float tensor uses core `Float.toString` (six fixed decimals, no exponent): `1e-20` prints as `0.000000`, `1e20` as 21 digits; long tensors are not abbreviated. Hit in Tensors. Workaround: none.
- [NumLean] An unannotated literal `⊞[1.0, 2]` is typed and printed `Float^[2]`, an annotated one `Float64^[2]`, so both names of the same type show up in output. Hit in Tensors. Workaround: annotate with `Float64^[n]`.
- [NumLean] Tensors over index types without `TensorIndexType` (`TriangularIndex`, `Bool`, sums) have no `ToString`/`shape`: `#eval U` fails for a triangular `U`. Hit in Index Types and Shapes. Workaround: print `U.toArray`, or expand to a dense `⊞ i j => if h : i ≤ j then U[(⟨i, j, h⟩ : UpperTriangularIndex n)] else 0`.
- [NumLean] No operations on packed triangular tensors (`TriangularIndex`): no triangular solve, no triangular matrix–vector product, no packed Cholesky. Hit in Index Types and Shapes. Workaround: a hand-written back-substitution loop with `U[(i, j)]` reads.
- [NumLean] `NDArray.withTensor xs h(2, 3) k` passes `Tensor X (indexTypeOfShape h(2, 3))`, which `A[1, 2]` cannot index (no `GetElem`: the type does not reduce to `Fin 2 × Fin 3` during instance search). Hit in Index Types and Shapes. Workaround: `xs.toTensor? (I := Fin 2 × Fin 3)`.
- [NumLean] A `reshape` with mismatched sizes reports "could not synthesize default value for parameter 'matching_size' using tactics" and `⊢ False` (or `⊢ n = n / 2 * 2`), without naming the two shapes. Hit in Index Types and Shapes. Workaround: none.
- [NumLean] No broadcasting and no `axis` argument for reductions: `A + x` (matrix plus row), `x + c`, and sums/maxima along one axis are not available. Hit in Arithmetic and Reductions. Workaround: `⊞ i j => A[i, j] + x[j]`, `x.map (· + c)`, row sums `A *ᵥ 1`, column sums `1 *ᵥ A`.
- [NumLean] No entry-wise (Hadamard) product or quotient operator on tensors: `x * y` has no instance. Hit in Arithmetic and Reductions. Workaround: `x.zipWith (fun a b => a * b) y`.
- [NumLean] `maxEntry`, `minEntry` and `mapMax` take only nonempty vectors `K^[n + 1]`; a matrix or a `Float64^[n]` cannot be passed. Hit in Arithmetic and Reductions. Workaround: `(A.reshape h(6)).maxEntry`; take `Float64^[n + 1]` in generic code.
- [NumLean] `compile_map` (the default argument of `map`/`zipWith`/`mapSum`) rejects branches and calls to user functions, even `@[inline]` ones, with "could not synthesize default value for parameter 'hk'". Hit in Arithmetic and Reductions. Workaround: write the body inline with `ROps.min`/`ROps.max`, or `⊞ i => f x[i]` (no kernel).
- [NumLean] No prefix sum (`cumsum`/scan) on tensors. Hit in Loops. Workaround: a `for_all_fast` loop with a running sum and `y[i] := s`.
- [NumLeanAD] A `for_all_fast` loop with three or more mutable variables is not differentiated (`no rule for ForAllIn'.forAllIn'`; only the two-variable `MProd` state is brought to `forAllInAcc`). Hit in Loops. Workaround: pack the extra variables into one product-typed variable (`let mut pq : R × R`).
- [NumLeanAD] A `for_all` loop (`Fold.fold`) has no derivative rule (`no rule for NumLean.Fold.fold`), though it is lawful. Hit in Loops. Workaround: write the loop as `for_all_fast`.
- [NumLean] A slice `x[lo:hi]&` at a symbolic dimension without `lo ≤ hi` and `hi ≤ n` in the context fails with "`simp` made no progress", not with the missing bound. Hit in Updates and Views. Workaround: add the hypotheses `lo ≤ hi`, `hi ≤ n` (for `x[1:-1]&`: `2 ≤ n`).
- [NumLean] `A[i, j] := v` in `do` does not parse as an update ("Invalid pattern"); only the pair form `A[(i, j)] := v` works, although `A[i, j]` reads. Hit in Updates and Views. Workaround: `A[(i, j)] := v`.
- [NumLean] No compound update `x[i] += v` (also `-=`, `*=`) in `do`. Hit in Updates and Views. Workaround: `x[i] := x[i] + v`.
- [NumLean] The coercion `InjectiveView → View` does not fire for arguments: `View.dot s t`, `InjectiveView.set dst u` (tensor `u`) and `s *ᵥ y` (no `VMul` instance for `InjectiveView`) fail on a slice `s = A[…]&`. Hit in Updates and Views. Workaround: `.toView` on slices, `u.asView` on tensors.
- [NumLean] `#check A[1, :]&` prints the expanded `A.mkView (…).toInjective ⋯` term; the slice notation has no delaborator. Hit in Updates and Views. Workaround: none.
