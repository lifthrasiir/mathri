/-
`mathri_log10_cr`, the correctly rounded binary64 `log10`: the fast path of `Mathri.Log.F64.CR.FastFn` in
base `10`, with the data checked in `Mathri.Log10.F64.CR.FastData`, in front of the program without one
(`Mathri.Log10.F64.Inst.cr`, kept as the work version `mathri_log10_cr_base2`), under the axiom of its
accurate path, `Mathri.TMD.log10_tmd`. `noFma`: the FMA-free
variant, on the kernel of `Mathri.Log.F64.CR.NoFma.Ker`.
-/
module

public import Mathri.Log10.F64.CR.FastData
public import Mathri.Log10.F64.Inst
public import Mathri.Log10.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log10.F64.CR.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log10 Mathri.Log10.F64.CR

/-- The correctly rounded function. -/
def cr : CertifiedLog10CR where
  fn := lf64Fn false FastData.P F64.Inst.cr.fn "log10_slow" "mathri_log10_cr"
  theorem_ := "Mathri.Log10.F64.CR.Gen.cr"
  sound := lfFn_cr FastData.all (by simp) FastData.one F64.Inst.cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog10CR where
  fn := { F64.Inst.cr.fn with name := "mathri_log10_cr_base2" }
  theorem_ := "Mathri.Log10.F64.CR.Gen.base2"
  sound := F64.Inst.cr.sound

/-- The FMA-free variant: the fast path on the kernel without FMA, in front of the FMA-free program
without one. -/
def noFma : CertifiedLog10CR where
  fn := lf64FnN false FastData.P NoFma.Data.N F64.Inst.crNoFma.fn "log10_slow_nf" "mathri_log10_cr"
  theorem_ := "Mathri.Log10.F64.CR.Gen.noFma"
  sound := lf64FnN_cr NoFma.Data.all (by simp) NoFma.Data.one F64.Inst.crNoFma.sound _ _

end Mathri.Log10.F64.CR.Gen
