import Lake
open Lake DSL

package SciLeanManual where
  version := v!"0.1.0"
  -- Required by every NumLean downstream (NumLean's `docs/README.md`).
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require «verso-manual» from git
  "https://github.com/leanprover/reference-manual.git" @ "v4.37.0-rc2"

-- The release tag of the three libraries; each of them requires NumLean at the same tag.
require NumLean from git
  "https://github.com/scilean/NumLean.git" @ "v4.37.0-rc2"

require SciLean from git
  "https://github.com/scilean/SciLean.git" @ "v4.37.0-rc2"

-- NumLeanAD lives in the GitHub repository `scilean/LeanAD`.
require NumLeanAD from git
  "https://github.com/scilean/NumLeanAD.git" @ "v4.37.0-rc2"

@[default_target]
lean_lib SciLeanManual where

@[default_target]
lean_exe «generate-manual» where
  root := `GenerateManual
