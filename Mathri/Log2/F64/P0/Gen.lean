/-
`mathri_log2_p0`: the faithful binary64 `log2` on the kernel of `mathri_log2_cr`'s first stage
(`Mathri.Log.lfP0Fn`), with `Mathri.Log2.F64.Inst.p0` as the slow path. No axiom.
-/
module

public import Mathri.Log.F64.P0.Quick
public import Mathri.Log2.F64.KerData
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2.F64.P0.Gen

open Mathri.Log Mathri.Log2 Mathri.Log2.F64.CR

/-- The faithful function. -/
def certified : CertifiedLog2 where
  fn := lfP0Fn false FastData.P F64.Inst.p0.fn "log2_p0_full" "mathri_log2_p0"
  p := 0
  theorem_ := "Mathri.Log2.F64.P0.Gen.certified"
  sound := lfP0Fn_spec FastData.all (by simp) KerData.width FastData.one F64.Inst.p0.sound _ _

end Mathri.Log2.F64.P0.Gen
