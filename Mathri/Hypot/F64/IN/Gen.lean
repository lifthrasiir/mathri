/-
`mathri_hypot_in`, the enclosure of the binary64 `hypot` with no axiom
(docs/hypot.md). With FMA, the kernel of `mathri_hypot_cr` and the neighbour test
(`Mathri.Hypot.F64.nInFn_spec`), before the program with a table (`Mathri.Hypot.F64.inFastFn_spec`),
called cold, or out of the range the part of it without a fast path (`Mathri.Hypot.F64.inFn_spec`); without, that program alone (`inNoFma`).
-/
module

public import Mathri.Hypot.F64.IN.Fast
public import Mathri.Hypot.F64.IN.Quick

@[expose] public section

namespace Mathri.Hypot.F64.IN.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- The enclosure. -/
def certified : CertifiedHypotIn where
  fn := nInFn (inFn false "mathri_hypot_in_core") (inFastFn false "mathri_hypot_in_tab") (inSlowName false)
    "hypot_in_tab" "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.IN.Gen.certified"
  sound := nInFn_spec (inFn_spec false _) (inFastFn_spec false _) _ _ _

/-- The FMA-free variant: the errors of the squares by Dekker's square. -/
def inNoFma : CertifiedHypotIn where
  fn := inFastFn true "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.inFastFn_spec"
  sound := inFastFn_spec true _

end Mathri.Hypot.F64.IN.Gen
