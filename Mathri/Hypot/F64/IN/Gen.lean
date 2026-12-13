/-
`mathri_hypot_in`, the enclosure of the binary64 `hypot` with no axiom
(`Mathri.Hypot.F64.hypotIn_spec`): the program `Mathri.Hypot.F64.IN.Fn`, with FMA, and without
(`inNoFma`).
-/
module

public import Mathri.Hypot.F64.IN.Fn

@[expose] public section

namespace Mathri.Hypot.F64.IN.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- The enclosure. -/
def certified : CertifiedHypotIn where
  fn := inFn false "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.hypotIn_spec"
  sound := inFn_spec false _

/-- The FMA-free variant: the errors of the squares by Dekker's square. -/
def inNoFma : CertifiedHypotIn where
  fn := inFn true "mathri_hypot_in"
  theorem_ := "Mathri.Hypot.F64.hypotIn_spec"
  sound := inFn_spec true _

end Mathri.Hypot.F64.IN.Gen
