/-
The binary64 `erf_p0` (`Mathri.Erf.e64Fn`) on the words of `Mathri.Erf.F64.Data`:
`mathri_erf_p0`, faithful with no axiom and no FMA (the same program in both ladders), and, as
`Mathri.AltMode64`, `mathri_erf_p0_any` on every finite input outside round-to-nearest.
-/
module

public import Mathri.Erf.F64.P0.Spec

@[expose] public section

namespace Mathri.Erf.F64.P0.Gen

open Mathri.Erf Mathri.F64 Mathri.Erf.F64.Data

/-- `mathri_erf_p0`: `s + l` last, in round-to-nearest. -/
def p0 : CertifiedErf where
  fn := e64Fn false words "mathri_erf_p0"
  p := 0
  theorem_ := "Mathri.Erf.F64.P0.Gen.p0"
  sound := e64_rn_spec _

/-- `mathri_erf_p0` outside round-to-nearest: `mathri_erf_p0_any` (`fixDD` last) on every finite
input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p0,
    e64Fn true words "mathri_erf_p0_any", 0x7ff0000000000000#64,
    fun m hm => erf_alt64_spec _ _ m hm, "Mathri.Erf.F64.P0.Gen.alt"⟩

end Mathri.Erf.F64.P0.Gen
