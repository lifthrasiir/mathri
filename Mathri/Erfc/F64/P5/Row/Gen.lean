/-
`mathri_erfc_p5` with FMA: the cells of `mathri_erfcf_cr` on a binary64 argument (`Mathri.Erf.est64Fn`), with
the program of `Mathri.Erfc.F64.P5.GenFma` elsewhere. No axiom. Outside round-to-nearest that program's
`mathri_erfc_p5_any` runs below `|x| = 26` (`alt`).
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F64.P5.GenFma
public import Mathri.Erfc.F64.Alt
public import Mathri.Erfc.F64.P5.Row.Fn
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.P5.Row.Gen

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_p5` with FMA. -/
def p5 : CertifiedErfc where
  fn := Mathri.Erf.est64Fn ⟨5, 125, 221, Mathri.Erfc.F32.CR.Estrin.Data.T⟩ GenFma.p5.fn "erfc_p5_full" "mathri_erfc_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F64.P5.Row.Gen.p5"
  sound := est64ErfcFn_spec Mathri.Erfc.F32.CR.Estrin.Gen.ok GenFma.p5.sound _ _

/-- `mathri_erfc_p5` outside round-to-nearest: `mathri_erfc_p5_any` below `|x| = 26`. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p5,
    c64QFn false true Erf.F64.P4.Data.words Mathri.Erfc.F64.Data.words "mathri_erfc_p5_any", BitVec.ofNat 64 wAlt,
    fun m hm => alt64_of p5.sound (erfcQ_alt64_spec false "" _ m hm), "Mathri.Erfc.F64.P5.Row.Gen.alt"⟩

end Mathri.Erfc.F64.P5.Row.Gen
