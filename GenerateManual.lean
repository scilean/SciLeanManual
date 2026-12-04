/-- Runs `ManualMain.lean` in the interpreter. The manual imports NumLean, so a compiled generator
would have to compile and link the native code of all of Mathlib. -/
def main (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["lean", "ManualMain.lean", "--", "--run", "ManualMain.lean"] ++ args.toArray
  }
  child.wait
