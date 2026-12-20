/-
The binary64 `erfc_p0` (`Mathri.Erfc.c64Fn`) on the words of `Mathri.Erf.F64.Data` and
`Mathri.Erfc.F64.Data`: `mathri_erfc_p0`, faithful with no axiom and no FMA (the same program in
both ladders), and, as `Mathri.AltMode64`, `mathri_erfc_p0_any` below `|x| = 26` outside
round-to-nearest.
-/
module

public import Mathri.Erfc.F64.P0.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.P0.Gen

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_p0`: `H + L` last, in round-to-nearest. -/
def p0 : CertifiedErfc where
  fn := c64Fn false Erf.F64.Data.words F64.Data.words "mathri_erfc_p0"
  p := 0
  theorem_ := "Mathri.Erfc.F64.P0.Gen.p0"
  sound := c64_rn_spec _

/-- `mathri_erfc_p0` outside round-to-nearest: `mathri_erfc_p0_any` (`fixDD` last) below
`|x| = 26`. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p0,
    c64Fn true Erf.F64.Data.words F64.Data.words "mathri_erfc_p0_any", BitVec.ofNat 64 wAlt,
    fun m hm => erfc_alt64_spec _ _ m hm, "Mathri.Erfc.F64.P0.Gen.alt"⟩

end Mathri.Erfc.F64.P0.Gen
