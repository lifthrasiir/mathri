/-
`mathri_hypot_in`, the enclosure of the binary64 `hypot` with no axiom
(docs/hypot.md). With FMA, the kernel of `mathri_hypot_cr` and the neighbour test
(`Mathri.Hypot.F64.nInFn_spec`); where that fails, the ends at once for `|y|` far below `|x|`
(`Mathri.Hypot.F64.farInFn_spec`), else, called cold, the program with a table
(`Mathri.Hypot.F64.inFastFn_spec`), or out of the range the part of it without a fast path
(`Mathri.Hypot.F64.inFn_spec`). Without FMA, the program with a table alone (`inNoFma`).
-/
module

public import Mathri.Hypot.F64.IN.Fast
public import Mathri.Hypot.F64.IN.Quick

@[expose] public section

namespace Mathri.Hypot.F64.IN.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- The enclosure. -/
def certified : CertifiedHypotIn where
  fn := nInFn (farInFn (inFn false "mathri_hypot_in_core") (inSlowName false) "mathri_hypot_in_far")
    (farInFn (inFastFn false "mathri_hypot_in_tab") "hypot_in_tab" "mathri_hypot_in_near")
    "hypot_in_far" "hypot_in_near" "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.IN.Gen.certified"
  sound := nInFn_spec (farInFn_spec (inFn_spec false _) _ _) (farInFn_spec (inFastFn_spec false _) _ _) _ _ _

/-- The FMA-free variant: the errors of the squares by Dekker's square. -/
def inNoFma : CertifiedHypotIn where
  fn := inFastFn true "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.inFastFn_spec"
  sound := inFastFn_spec true _

end Mathri.Hypot.F64.IN.Gen
