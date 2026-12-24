/-
`mathri_hypot_cr_tab`: the correctly rounded binary64 `hypot` with the slope from a table and the
arguments ordered first (`Mathri.Hypot.F64.CR.Fast`, with FMA), for tests and measurements.
-/
module

public import Mathri.Hypot.F64.CR.Fast

@[expose] public section

namespace Mathri.Hypot.F64.CR.GenTab

open Mathri.Hypot Mathri.Hypot.F64

/-- The certified function. -/
def certified : CertifiedHypotCR where
  fn := crFastFn false "mathri_hypot_cr_tab"
  theorem_ := "Mathri.Hypot.F64.crFastFn_spec"
  sound := crFastFn_spec false _

end Mathri.Hypot.F64.CR.GenTab
