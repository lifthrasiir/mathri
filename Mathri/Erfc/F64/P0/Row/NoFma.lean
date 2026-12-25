/-
`mathri_erfc_p0` without FMA: the faithful binary64 `erfc` on the rows of `mathri_erfc_cr`'s first stage
(`Mathri.Erfc.erfcRowP0Fn`). No axiom. Outside round-to-nearest `mathri_erfc_p0_any` runs below `|x| = 26`,
the program of `Mathri.Erfc.F64.P0.Gen` (`alt`).
-/
module

public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Erfc.F64.Alt
public import Mathri.Erfc.F64.P0.Row.Fn
public import Mathri.Erfc.F64.Row.Cert

@[expose] public section

namespace Mathri.Erfc.F64.P0.Row.NoFma

open Mathri.Erfc Mathri.F64 Mathri.Erfc.F64.Row

/-- `mathri_erfc_p0` without FMA. -/
def p0 : CertifiedErfc where
  fn := erfcRowP0Fn false Data.T "mathri_erfc_p0"
  p := 0
  theorem_ := "Mathri.Erfc.F64.P0.Row.NoFma.p0"
  sound := erfcRowP0Fn_spec false Cert.ok _

/-- `mathri_erfc_p0` outside round-to-nearest: `mathri_erfc_p0_any` below `|x| = 26`. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p0,
    c64Fn true Erf.F64.Data.words Mathri.Erfc.F64.Data.words "mathri_erfc_p0_any", BitVec.ofNat 64 wAlt,
    fun m hm => alt64_of p0.sound (erfc_alt64_spec "" _ m hm), "Mathri.Erfc.F64.P0.Row.NoFma.alt"⟩

end Mathri.Erfc.F64.P0.Row.NoFma
