/-
`mathri_erf_p4` with FMA: the cells of `mathri_erff_cr` on a binary64 argument (`Mathri.Erf.est64Fn`), with
the program of `Mathri.Erf.F64.P4.GenFma` elsewhere. No axiom. Outside round-to-nearest that program's
`mathri_erf_p4_any` runs (`alt`).
-/
module

public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F64.P4.GenFma
public import Mathri.Erf.F64.Alt
public import Mathri.Erf.F64.P4.Row.Fn
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F64.P4.Row.Gen

open Mathri.Erf Mathri.F64

/-- `mathri_erf_p4` with FMA. -/
def p4 : CertifiedErf where
  fn := Mathri.Erf.est64Fn ⟨4, 62, 125, Mathri.Erf.F32.CR.Estrin.Data.T⟩ GenFma.p4.fn "erf_p4_full" "mathri_erf_p4"
  p := 4
  theorem_ := "Mathri.Erf.F64.P4.Row.Gen.p4"
  sound := est64ErfFn_spec Mathri.Erf.F32.CR.Estrin.Gen.ok GenFma.p4.sound _ _

/-- `mathri_erf_p4` outside round-to-nearest: `mathri_erf_p4_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p4,
    e64QFn false Mathri.Erf.F64.P4.Data.words "mathri_erf_p4_any", 0x7ff0000000000000#64,
    fun m hm => alt64_of p4.sound (erfQ_alt64_spec false "" _ m hm), "Mathri.Erf.F64.P4.Row.Gen.alt"⟩

end Mathri.Erf.F64.P4.Row.Gen
