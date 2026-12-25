/-
`mathri_erf_p0` without FMA: the faithful binary64 `erf` on the rows of `mathri_erf_cr`'s first stage
(`Mathri.Erf.erfRowP0Fn`). No axiom. Outside round-to-nearest `mathri_erf_p0_any` runs, the program of
`Mathri.Erf.F64.P0.Gen` (`alt`).
-/
module

public import Mathri.Erf.F64.P0.Gen
public import Mathri.Erf.F64.Alt
public import Mathri.Erf.F64.P0.Row.Fn
public import Mathri.Erf.F64.Row.Cert

@[expose] public section

namespace Mathri.Erf.F64.P0.Row.NoFma

open Mathri.Erf Mathri.F64 Mathri.Erf.F64.Row

/-- `mathri_erf_p0` without FMA. -/
def p0 : CertifiedErf where
  fn := erfRowP0Fn false Data.T "mathri_erf_p0"
  p := 0
  theorem_ := "Mathri.Erf.F64.P0.Row.NoFma.p0"
  sound := erfRowP0Fn_spec false Cert.ok _

/-- `mathri_erf_p0` outside round-to-nearest: `mathri_erf_p0_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p0,
    e64Fn true Mathri.Erf.F64.Data.words "mathri_erf_p0_any", 0x7ff0000000000000#64,
    fun m hm => alt64_of p0.sound (erf_alt64_spec "" _ m hm), "Mathri.Erf.F64.P0.Row.NoFma.alt"⟩

end Mathri.Erf.F64.P0.Row.NoFma
