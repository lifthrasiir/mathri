/-
`mathri_hypot_p0` (docs/hypot.md), the faithful binary64 `hypot` with no axiom. With FMA, `√r` and one
correction (`Mathri.Hypot.F64.p0QFn_spec`); without, `√(r + e)` on `2^-400 < Y ≤ X < 2^400`
(`Mathri.Hypot.F64.hypotP0_spec`). The program of `hypot_cr` without its fast path is the cold fallback.
-/
module

public import Mathri.Hypot.F64.P0.Fn
public import Mathri.Hypot.F64.P0.Quick

@[expose] public section

namespace Mathri.Hypot.F64.P0.Gen

open Mathri.Hypot Mathri.Hypot.F64

/-- Faithful, with FMA. -/
def certified : CertifiedHypot where
  fn := p0QFn "mathri_hypot_p0"
  p := 0
  theorem_ := "Mathri.Hypot.F64.p0QFn_spec"
  sound := p0QFn_spec _

/-- Faithful, without FMA. -/
def p0NoFma : CertifiedHypot where
  fn := p0Fn true "mathri_hypot_p0"
  p := 0
  theorem_ := "Mathri.Hypot.F64.hypotP0_spec"
  sound := p0Fn_spec true _

end Mathri.Hypot.F64.P0.Gen
