# SciLeanManual

**This repository is the source code of the [SciLean manual](https://scilean.github.io/manual/)** on the SciLean website.

**A purely AI-generated manual** for NumLean, NumLeanAD and SciLean, written in Verso.
No human wrote or reviewed its text; every page of the HTML says so. Every code example is checked by
Lean when the manual is built.

## Build

```sh
lake exe cache get
lake build
lake exe generate-manual        # HTML in _out/html-multi
python3 -m http.server 8000 --directory _out/html-multi
```

`generate-manual` runs `ManualMain.lean` in the interpreter (a compiled generator would link all of
Mathlib's native code).

The planned chapters are in `STRUCTURE.md`. Pins: the release tag of the three libraries,
`v4.37.0-rc2` (`lakefile.lean`).
