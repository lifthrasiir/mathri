/-
`mathri_hypot_cr`, the binary64 `hypot` correctly rounded with no axiom
(`Mathri.Hypot.F64.hypotCR_spec`): the program `Mathri.Hypot.F64.CR.Fn`, with FMA, and without
(`crNoFma`). The midpoint test settles every hard case exactly, so no table-maker's-dilemma axiom
is needed.
-/
module

public import Mathri.Hypot.F64.CR.Fast

@[expose] public section

namespace Mathri.Hypot.F64.CR.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- Correctly rounded. -/
def certified : CertifiedHypotCR where
  fn := crFastFn false "mathri_hypot_cr"
  theorem_ := "Mathri.Hypot.F64.crFastFn_spec"
  sound := crFastFn_spec false _

/-- The FMA-free variant: the errors of the squares by Dekker's square. -/
def crNoFma : CertifiedHypotCR where
  fn := crFastFn true "mathri_hypot_cr"
  theorem_ := "Mathri.Hypot.F64.crFastFn_spec"
  sound := crFastFn_spec true _

end Mathri.Hypot.F64.CR.Gen
