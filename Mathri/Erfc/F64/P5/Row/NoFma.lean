/-
`mathri_erfc_p5` without FMA: the cells of `mathri_erfcf_cr` on a binary64 argument (`Mathri.Erfc.erfcP5Fn`), each step
of the scheme a product and a sum. No axiom. Outside round-to-nearest `mathri_erfc_p5_any` runs below `|x| = 26`, the
program of `Mathri.Erfc.F64.P5.Gen` (`alt`).
-/
module

public import Mathri.Erfc.F32.CR.Estrin.NoFma
public import Mathri.Erfc.F64.P5.Gen
public import Mathri.Erfc.F64.Alt
public import Mathri.Erfc.F64.P5.Row.Fn
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.P5.Row.NoFma

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_p5` without FMA. -/
def p5 : CertifiedErfc where
  fn := erfcP5Fn false Mathri.Erfc.F32.CR.Estrin.Data.T "mathri_erfc_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F64.P5.Row.NoFma.p5"
  sound := erfcP5Fn_spec Mathri.Erfc.F32.CR.Estrin.NoFma.ok _

/-- `mathri_erfc_p5` outside round-to-nearest: `mathri_erfc_p5_any` below `|x| = 26`. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p5,
    c64QFn true true Erf.F64.P4.Data.words Mathri.Erfc.F64.Data.words "mathri_erfc_p5_any", BitVec.ofNat 64 wAlt,
    fun m hm => alt64_of p5.sound (erfcQ_alt64_spec true "" _ m hm), "Mathri.Erfc.F64.P5.Row.NoFma.alt"⟩

end Mathri.Erfc.F64.P5.Row.NoFma
