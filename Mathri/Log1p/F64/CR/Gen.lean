/-
`mathri_log1p_cr`, the correctly rounded binary64 `log1p`: the fast path of `Mathri.Log1p.F64.CR.FastFn`
with the data checked in `Mathri.Log.F64.CR.FastDDData`, in front of the program without one
(`Mathri.Log1p.F64.CR.Inst.log1p_cr`, kept as the work version `mathri_log1p_cr_base2`), under the axioms
of its accurate paths. The FMA-free variant is that program's.
-/
module

public import Mathri.Log1p.F64.CR.FastFn
public import Mathri.Log.F64.CR.FastDDData
public import Mathri.Log1p.F64.CR.Inst

@[expose] public section

namespace Mathri.Log1p.F64.CR.Gen

open Mathri.Log Mathri.Log1p Mathri.Log.F64.CR

/-- The correctly rounded function. -/
def cr : CertifiedLog1pCR where
  fn := log1pFastFn FastDDData.D1 Inst.log1p_cr.fn "log1p_slow" "mathri_log1p_cr"
  theorem_ := "Mathri.Log1p.F64.CR.Gen.cr"
  sound := log1pFastFn_spec FastDDData.tab1 FastDDData.poly1 (by norm_num) (by norm_num)
    Inst.log1p_cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLog1pCR where
  fn := { Inst.log1p_cr.fn with name := "mathri_log1p_cr_base2" }
  theorem_ := "Mathri.Log1p.F64.CR.Gen.base2"
  sound := Inst.log1p_cr.sound

end Mathri.Log1p.F64.CR.Gen
