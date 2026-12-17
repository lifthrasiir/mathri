/-
`mathri_log10p1_cr`: the correctly rounded binary64 `log10p1`, the fast path
(`Mathri.Log10p1.F64.CR.Fn`: `log10p1_p0`'s evaluations under Ziv's test, the exact `10^k - 1`
first) around five accurate paths, integer code: `log1p_cr`'s kernels with `log10`'s output for
`|x| ≥ 2^-26` (`Mathri.Log10p1.F64.CR.LinAcc`, on the data of `log2`'s accurate kernel and of
`atan`'s reciprocal, `Mathri.Atan.F64.CR.AccData`), `log1p_cr`'s series times `1/ln 10` for
`2^-53 ≤ |x| < 2^-26` (`…LinSmall`) and the short series for `0 < |x| < 2^-53` (`…LinTiny`), under the
axiom `Mathri.TMD.log10p1_tmd`. With FMA (`log10p1_cr`) and its FMA-free variant under the same name
(`log10p1_crNoFma`: the fast path on Dekker's products; the accurate paths are shared). Both run in
round-to-nearest.
-/
module

public import Mathri.Log10p1.F64.CR.Spec
public import Mathri.Log10p1.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Log10p1.F64.CR.Inst

open Mathri.Log10p1 Mathri.Log2.F64.Data

/-- The axioms `mathri_log10p1_cr` rests on. -/
def crAxioms : String := "Mathri.TMD.log10p1_tmd"

def log10p1_cr : CertifiedLog10p1CR where
  fn := crFn false W (lgpAccCall D) (lgpNAccCall Mathri.Atan.F64.CR.AccData.D D) lgpSCall lgpTSCall
    lgpTNCall "mathri_log10p1_cr"
  theorem_ := "Mathri.Log10p1.F64.CR.Inst.log10p1_cr"
  sound := crFn_spec false Mathri.Log2.F64.Inst.inst (lgpAccCall_ir _) (lgpNAccCall_ir _ _)
    lgpSCall_ir lgpTSCall_ir lgpTNCall_ir
    (lgpAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lgpNAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lgpSCall_spec lgpTSCall_spec lgpTNCall_spec _

def log10p1_crNoFma : CertifiedLog10p1CR where
  fn := crFn true W (lgpAccCall D) (lgpNAccCall Mathri.Atan.F64.CR.AccData.D D) lgpSCall lgpTSCall
    lgpTNCall "mathri_log10p1_cr"
  theorem_ := "Mathri.Log10p1.F64.CR.Inst.log10p1_crNoFma"
  sound := crFn_spec true Mathri.Log2.F64.Inst.inst (lgpAccCall_ir _) (lgpNAccCall_ir _ _)
    lgpSCall_ir lgpTSCall_ir lgpTNCall_ir
    (lgpAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lgpNAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lgpSCall_spec lgpTSCall_spec lgpTNCall_spec _

end Mathri.Log10p1.F64.CR.Inst
