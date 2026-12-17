/-
`mathri_log10p1_in`: the enclosure of the binary64 `log10p1` (`Mathri.Log10p1.log10p1InFn`): the
exact `10^k - 1` first, then `sin_in`'s last step (`Mathri.Sin.zStep`) on `log10p1_cr`'s fast path
`(rh, tl)`, around five accurate paths with truncating outputs, integer code: `log10p1_cr`'s for
`|x| ≥ 2^-26` (`Mathri.Log10p1.F64.IN.LinAcc`, on the data of `log2`'s accurate kernel and of
`atan`'s reciprocal, `Mathri.Atan.F64.CR.AccData`), for `2^-53 ≤ |x| < 2^-26` and
`3·2^-1022 ≤ |x| < 2^-53`, and the floor on the subnormal grid below `3·2^-1022`
(`Mathri.Log10p1.F64.IN.LinTiny`), under the axiom `Mathri.TMD.log10p1_in_tmd`. With FMA
(`log10p1_in`) and its FMA-free variant under the same name (`log10p1_inNoFma`: `log10p1_cr`'s
FMA-free fast path; the accurate paths are shared).
-/
module

public import Mathri.Log10p1.F64.IN.Spec
public import Mathri.Log10p1.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.IN.Inst

open Mathri.Log10p1 Mathri.Log2.F64.Data

/-- The axioms `mathri_log10p1_in` rests on. -/
def inAxioms : String := "Mathri.TMD.log10p1_in_tmd"

def log10p1_in : CertifiedLog10p1In where
  fn := log10p1InFn false W (lgpAccInCall D) (lgpNAccInCall Mathri.Atan.F64.CR.AccData.D D) lgpSInCall
    lgpSubInCall lgpTInCall "mathri_log10p1_in"
  theorem_ := "Mathri.Log10p1.F64.IN.Inst.log10p1_in"
  sound := log10p1InFn_spec false Mathri.Log2.F64.Inst.inst (lgpAccInCall_ir _) (lgpNAccInCall_ir _ _)
    lgpSInCall_ir lgpSubInCall_ir lgpTInCall_ir
    (lgpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lgpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lgpSInCall_spec lgpSubInCall_spec lgpTInCall_spec _

def log10p1_inNoFma : CertifiedLog10p1In where
  fn := log10p1InFn true W (lgpAccInCall D) (lgpNAccInCall Mathri.Atan.F64.CR.AccData.D D) lgpSInCall
    lgpSubInCall lgpTInCall "mathri_log10p1_in"
  theorem_ := "Mathri.Log10p1.F64.IN.Inst.log10p1_inNoFma"
  sound := log10p1InFn_spec true Mathri.Log2.F64.Inst.inst (lgpAccInCall_ir _) (lgpNAccInCall_ir _ _)
    lgpSInCall_ir lgpSubInCall_ir lgpTInCall_ir
    (lgpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lgpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lgpSInCall_spec lgpSubInCall_spec lgpTInCall_spec _

end Mathri.Log10p1.F64.IN.Inst
