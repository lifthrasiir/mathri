/-
`mathri_erfc_p5` with FMA: the cells of `mathri_erfcf_cr` on a binary64 argument (`Mathri.Erfc.erfcP5Fn`). No
axiom. Outside round-to-nearest `mathri_erfc_p5_any` runs on finite inputs.
The middle range uses the original directed kernel inside `Mathri.Erfc.ntFn`.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.TailSpec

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
  fn := erfcP5Fn true Mathri.Erfc.F32.CR.Estrin.Data.T "mathri_erfc_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F64.P5.Row.Gen.p5"
  sound := erfcP5Fn_spec Mathri.Erfc.F32.CR.Estrin.Gen.ok _

/-- `mathri_erfc_p5` outside round-to-nearest: `mathri_erfc_p5_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p5,
    ntFn (c64QFn false true Erf.F64.P4.Data.words Mathri.Erfc.F64.Data.words "") "mathri_erfc_p5_any",
    0x7ff0000000000000#64, fun m hm => nt_alt64_spec p5.sound (by decide) _ hm
      (alt64_of p5.sound (erfcQ_alt64_spec false "" _ m hm)), "Mathri.Erfc.F64.P5.Row.Gen.alt"⟩

end Mathri.Erfc.F64.P5.Row.Gen
