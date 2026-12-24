/-
`mathri_log2_cr`, the correctly rounded binary64 `log2`: the fast path of `Mathri.Log.F64.CR.FastFn` in
base `2`, with the data checked in `Mathri.Log2.F64.CR.FastData`, in front of the program without one
(`Mathri.Log2.F64.Inst.cr`, kept as the work version `mathri_log2_cr_base2`), under the axiom of its
accurate path, `Mathri.TMD.log2_tmd`. The FMA-free variant is that program's.
-/
module

public import Mathri.Log2.F64.CR.FastData
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2.F64.CR.Gen

open Mathri.Log Mathri.Log2 Mathri.Log2.F64.CR

/-- The correctly rounded function. -/
def cr : CertifiedLog2CR where
  fn := lf64Fn false FastData.P F64.Inst.cr.fn "log2_slow" "mathri_log2_cr"
  theorem_ := "Mathri.Log2.F64.CR.Gen.cr"
  sound := lfFn_cr FastData.all (by simp) FastData.one F64.Inst.cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog2CR where
  fn := { F64.Inst.cr.fn with name := "mathri_log2_cr_base2" }
  theorem_ := "Mathri.Log2.F64.CR.Gen.base2"
  sound := F64.Inst.cr.sound

end Mathri.Log2.F64.CR.Gen
