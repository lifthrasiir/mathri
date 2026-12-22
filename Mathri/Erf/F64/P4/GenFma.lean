/-
The binary64 `erf_p4` (FMA, `Mathri.Erf.e64QFn`) on the words of `Mathri.Erf.F64.P4.Data`:
`mathri_erf_p4`, within `2^4` ulp of `erf x` in every rounding mode with no axiom, and, as
`Mathri.AltMode64`, `mathri_erf_p4_any` (the same program) on every finite input outside
round-to-nearest.
-/
module

public import Mathri.Erf.F64.P4.Spec

@[expose] public section

namespace Mathri.Erf.F64.P4.GenFma

open Mathri.Erf Mathri.F64 Mathri.Erf.F64.P4.Data

/-- `mathri_erf_p4`: the cells' polynomials of degree 8, the pair ends as `s + l`. -/
def p4 : CertifiedErf where
  fn := e64QFn false words "mathri_erf_p4"
  p := 4
  theorem_ := "Mathri.Erf.F64.P4.GenFma.p4"
  sound := e64Q_spec false _

/-- `mathri_erf_p4` outside round-to-nearest: `mathri_erf_p4_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p4,
    e64QFn false words "mathri_erf_p4_any", 0x7ff0000000000000#64,
    fun m hm => erfQ_alt64_spec false _ _ m hm, "Mathri.Erf.F64.P4.GenFma.alt"⟩

end Mathri.Erf.F64.P4.GenFma
