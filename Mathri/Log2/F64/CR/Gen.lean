/-
`mathri_log2_cr`, the correctly rounded binary64 `log2`: the fast path of `Mathri.Log.F64.CR.Quick` in
base `2`, with the data checked in `Mathri.Log2.F64.CR.FastData`, in front of the program without one
(`Mathri.Log2.F64.Inst.cr`, kept as the work version `mathri_log2_cr_base2`), under the axiom of its
accurate path, `Mathri.TMD.log2_tmd`. `noFma`: the FMA-free
variant, on the kernel of `Mathri.Log.F64.CR.NoFma.Ker`.
-/
module

public import Mathri.Log.F64.CR.Quick
public import Mathri.Log2.F64.CR.FastData
public import Mathri.Log2.F64.KerData
public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log2.F64.CR.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log2 Mathri.Log2.F64.CR

set_option maxRecDepth 100000 in
theorem one : lfOneOKQ true false FastData.P = true := by decide +kernel

/-- The correctly rounded function. -/
def cr : CertifiedLog2CR where
  fn := lf64QFn true false FastData.P F64.Inst.cr.fn "log2_slow" "mathri_log2_cr"
  theorem_ := "Mathri.Log2.F64.CR.Gen.cr"
  sound := lf64QFn_cr FastData.all (by simp) (fun _ => ⟨rfl, rfl⟩) KerData.width one F64.Inst.cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog2CR where
  fn := { F64.Inst.cr.fn with name := "mathri_log2_cr_base2" }
  theorem_ := "Mathri.Log2.F64.CR.Gen.base2"
  sound := F64.Inst.cr.sound

/-- The FMA-free variant: the fast path on the kernel without FMA, in front of the FMA-free program
without one. -/
def noFma : CertifiedLog2CR where
  fn := lf64FnN false FastData.P NoFma.Data.N F64.Inst.crNoFma.fn "log2_slow_nf" "mathri_log2_cr"
  theorem_ := "Mathri.Log2.F64.CR.Gen.noFma"
  sound := lf64FnN_cr NoFma.Data.all (by simp) NoFma.Data.one F64.Inst.crNoFma.sound _ _

end Mathri.Log2.F64.CR.Gen
