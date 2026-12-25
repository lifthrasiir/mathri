/-
`mathri_log10_in`, the strict enclosure of the binary64 `log10`: the kernel of `mathri_log10_cr`'s first stage
with the neighbour test (`Mathri.Log.lfInQFn`), and `Mathri.Log10.F64.IN.Inst.full` as the slow path, which
alone needs the axiom `Mathri.TMD.log10_in_tmd`.
-/
module

public import Mathri.Log.F64.IN.Quick
public import Mathri.Log10.F64.KerData
public import Mathri.Log10.F64.IN.Inst
public import Mathri.Log10.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log10.F64.IN.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log10 Mathri.Log10.F64.CR

set_option maxRecDepth 100000 in
/-- At `x = 1`, whose result is exact, the neighbour test fails. -/
theorem one : lfInOneOK false FastData.P = true := by decide +kernel

/-- The enclosure. -/
def certified : CertifiedLog10In where
  fn := lfInQFn false FastData.P Inst.full.fn "log10_in_full" "mathri_log10_in"
  theorem_ := "Mathri.Log10.F64.IN.Gen.certified"
  sound := lfInQFn_spec FastData.all (by simp) KerData.width one Inst.full.sound _ _

set_option maxRecDepth 100000 in
theorem oneN : lfInOneOKN false FastData.P CR.NoFma.Data.N = true := by decide +kernel

/-- The FMA-free variant, on the kernel without FMA, with the FMA-free slow path. -/
def noFma : CertifiedLog10In where
  fn := lfInQFnN false FastData.P CR.NoFma.Data.N Inst.inNoFma.fn "log10_in_full_nf" "mathri_log10_in"
  theorem_ := "Mathri.Log10.F64.IN.Gen.noFma"
  sound := lfInQFnN_spec CR.NoFma.Data.all (by simp) oneN Inst.inNoFma.sound _ _

end Mathri.Log10.F64.IN.Gen
