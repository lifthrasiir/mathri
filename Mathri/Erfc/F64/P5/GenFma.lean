/-
The binary64 `erfc_p5` (FMA, `Mathri.Erfc.c64QFn`) on the words of `Mathri.Erf.F64.P4.Data`
and `Mathri.Erfc.F64.Data`: `mathri_erfc_p5`, within `2^5` ulp of `erfc x` with no axiom, and, as
`Mathri.AltMode64`, `mathri_erfc_p5_any` below `|x| = 26` outside round-to-nearest.
-/
module

public import Mathri.Erfc.F64.P5.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.P5.GenFma

open Mathri.Erfc Mathri.F64

/-- `mathri_erfc_p5`: `1 - erf` from the pair of `erf_p4`, `erfc_p0`'s big path. -/
def p5 : CertifiedErfc where
  fn := c64QFn false false Erf.F64.P4.Data.words F64.Data.words "mathri_erfc_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F64.P5.GenFma.p5"
  sound := c64Q_rn_spec false _

/-- `mathri_erfc_p5` outside round-to-nearest: `mathri_erfc_p5_any` below `|x| = 26`. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p5,
    c64QFn false true Erf.F64.P4.Data.words F64.Data.words "mathri_erfc_p5_any", BitVec.ofNat 64 wAlt,
    fun m hm => erfcQ_alt64_spec false _ _ m hm, "Mathri.Erfc.F64.P5.GenFma.alt"⟩

end Mathri.Erfc.F64.P5.GenFma
