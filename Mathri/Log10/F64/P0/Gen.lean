/-
`mathri_log10_p0`: the faithful binary64 `log10` on the kernel of `mathri_log10_cr`'s first stage
(`Mathri.Log.lfP0Fn`), with `Mathri.Log10.F64.Inst.p0` as the slow path. No axiom.
-/
module

public import Mathri.Log.F64.P0.Quick
public import Mathri.Log10.F64.KerData
public import Mathri.Log10.F64.Inst
public import Mathri.Log10.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log10.F64.P0.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log10 Mathri.Log10.F64.CR

/-- The faithful function. -/
def certified : CertifiedLog10 where
  fn := lfP0Fn false FastData.P F64.Inst.p0.fn "log10_p0_full" "mathri_log10_p0"
  p := 0
  theorem_ := "Mathri.Log10.F64.P0.Gen.certified"
  sound := lfP0Fn_spec FastData.all (by simp) KerData.width FastData.one F64.Inst.p0.sound _ _

/-- The FMA-free variant, on the kernel without FMA. -/
def noFma : CertifiedLog10 where
  fn := lfP0FnN false FastData.P CR.NoFma.Data.N F64.Inst.p0NoFma.fn "log10_p0_full_nf" "mathri_log10_p0"
  p := 0
  theorem_ := "Mathri.Log10.F64.P0.Gen.noFma"
  sound := lfP0FnN_spec CR.NoFma.Data.all (by simp) CR.NoFma.Data.one F64.Inst.p0NoFma.sound _ _

end Mathri.Log10.F64.P0.Gen
