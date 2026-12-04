import Lake
open Lake DSL

package SciLeanSlopManual where
  version := v!"0.1.0"
  -- Required by every NumLean downstream (section 'Using NumLean from another Lake project' of
  -- NumLean's `README.md`).
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require «verso-manual» from git
  "https://github.com/leanprover/reference-manual.git" @ "v4.36.0"

-- One NumLean for the whole workspace, the same commit SciLean and NumLeanAD pin: main 8ce137ad (2026-12-02).
require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "8ce137ad7362b2def1214511b5a1c4da899e9496"

-- SciLean main (NumLean bump, 2026-12-04).
require SciLean from git
  "git@github.com:scilean/SciLean.git" @ "e6c2fb00aa75d50efc8fb20c59937b95a22b7ef3"

-- NumLeanAD (GitHub repository `scilean/LeanAD`) main (OpenCL retired, NumLean bump, 2026-12-04).
require NumLeanAD from git
  "git@github.com:scilean/LeanAD.git" @ "6f83f85d98ccb2db58f5d4e10c8d8131027fb1dd"

@[default_target]
lean_lib SciLeanSlopManual where

@[default_target]
lean_exe «generate-manual» where
  root := `GenerateManual
