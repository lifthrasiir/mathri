/-
`mathri_erf_p0` with FMA: the faithful binary64 `erf` on the rows of `mathri_erf_cr`'s first stage
(`Mathri.Erf.erfRowP0Fn`), with the program of `Mathri.Erf.F64.P0.GenFma` elsewhere. No axiom. Outside
round-to-nearest that program's `mathri_erf_p0_any` runs (`alt`).
-/
module

public import Mathri.Erf.F64.P0.GenFma
public import Mathri.Erf.F64.Alt
public import Mathri.Erf.F64.P0.Row.Fn
public import Mathri.Erf.F64.Row.Cert

@[expose] public section

namespace Mathri.Erf.F64.P0.Row.Gen

open Mathri.Erf Mathri.F64 Mathri.Erf.F64.Row

/-- `mathri_erf_p0` with FMA. -/
def p0 : CertifiedErf where
  fn := erfRowP0Fn Data.T GenFma.p0.fn "erf_p0_full" "mathri_erf_p0"
  p := 0
  theorem_ := "Mathri.Erf.F64.P0.Row.Gen.p0"
  sound := erfRowP0Fn_spec Cert.ok GenFma.p0.sound _ _

/-- `mathri_erf_p0` outside round-to-nearest: `mathri_erf_p0_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p0,
    e64FnF true Mathri.Erf.F64.Data.words "mathri_erf_p0_any", 0x7ff0000000000000#64,
    fun m hm => alt64_of p0.sound (erfF_alt64_spec "" _ m hm), "Mathri.Erf.F64.P0.Row.Gen.alt"⟩

end Mathri.Erf.F64.P0.Row.Gen
