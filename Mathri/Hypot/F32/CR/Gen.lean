/-
`mathri_hypotf_cr`, the binary32 `hypot` correctly rounded with no axiom
(`Mathri.Hypot.F32.hypotfCR_spec`): the program with FMA (`Mathri.Hypot.F32.CR.Fast`) and the one
without (`Mathri.Hypot.F32.CR.Fn`), which compute the same function. Binary32 `x² + y²` has no hard
cases a binary64 square root cannot settle, so no table-maker's-dilemma axiom is needed.
-/
module

public import Mathri.Hypot.F32.CR.Fast

@[expose] public section

namespace Mathri.Hypot.F32.CR.Gen

open Mathri.Hypot.F32

/-- Correctly rounded. -/
def certified : CertifiedHypotfCR where
  fn := hfFastFn
  theorem_ := "Mathri.Hypot.F32.hfFastFn_spec"
  sound := hfFastFn_spec

/-- The FMA-free variant. -/
def crNoFma : CertifiedHypotfCR where
  fn := crFn
  theorem_ := "Mathri.Hypot.F32.hypotfCR_spec"
  sound := crFn_run ▸ hypotfCR_spec

end Mathri.Hypot.F32.CR.Gen
