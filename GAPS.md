# Gaps found while writing the manual

One line per gap: `- [<Library>] <what>. Hit in <chapter>. Workaround: <…|none>.` The manager moves them into the
libraries' roadmaps.

- [NumLean] No whole-tensor conversion between element types (`Float32^[I]` ↔ `Float64^[I]`, integers → floats); `Tensor.map` is `K → K` only. Hit in Tensors. Workaround: `⊞ i => x[i].toFloat`.
- [NumLean] Printing a float tensor uses core `Float.toString` (six fixed decimals, no exponent): `1e-20` prints as `0.000000`, `1e20` as 21 digits; long tensors are not abbreviated. Hit in Tensors. Workaround: none.
- [NumLean] An unannotated literal `⊞[1.0, 2]` is typed and printed `Float^[2]`, an annotated one `Float64^[2]`, so both names of the same type show up in output. Hit in Tensors. Workaround: annotate with `Float64^[n]`.
