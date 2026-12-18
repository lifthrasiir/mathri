/-
`mathri_hypot_p0`, the faithful binary64 `hypot` with no axiom (`Mathri.Hypot.F64.hypotP0_spec`):
`√(r + e)` on `2^-400 < Y ≤ X < 2^400`, with `hypot_cr` as cold fallback.
-/
module

public import Mathri.Hypot.F64.P0.Fn

@[expose] public section

namespace Mathri.Hypot.F64.P0.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- Faithful, with FMA. -/
def certified : CertifiedHypot where
  fn := p0Fn false "mathri_hypot_p0"
  p := 0
  theorem_ := "Mathri.Hypot.F64.hypotP0_spec"
  sound := p0Fn_spec false _

/-- Faithful, without FMA. -/
def p0NoFma : CertifiedHypot where
  fn := p0Fn true "mathri_hypot_p0"
  p := 0
  theorem_ := "Mathri.Hypot.F64.hypotP0_spec"
  sound := p0Fn_spec true _

end Mathri.Hypot.F64.P0.Gen
