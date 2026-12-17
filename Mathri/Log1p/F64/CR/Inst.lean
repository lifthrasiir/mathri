/-
`mathri_log1p_cr`: the correctly rounded binary64 `log1p`, the fast path (`Mathri.Log1p.F64.CR.Fn`,
`log1p_p0`'s exact `1 + x` into Ziv's test on the kernel of the binary64 `log2`,
`Mathri.Log2.F64.Data`) around three accurate paths: `asinh_cr`'s kernel on `1 + x` for `x ≥ 2^-26`
(`Mathri.Log1p.F64.CR.LinAcc`), on `(1 + a)/(1 - a)` and `1 + a` for `-1 < x ≤ -2^-26`, and the
series for `2^-54 ≤ |x| < 2^-26` (`Mathri.Log1p.F64.CR.LinSmall`), on the data of `log2`'s accurate
kernel and of `atan`'s reciprocal (`Mathri.Atan.F64.CR.AccData`), under the axioms
`Mathri.TMD.log1p_tmd` and `Mathri.TMD.log1p_tmd_small`. With FMA (`log1p_cr`) and its FMA-free
variant under the same name (`log1p_crNoFma`: Ziv's test on Dekker's products; the accurate paths are
integer code, shared). Both run in round-to-nearest.
-/
module

public import Mathri.Log1p.F64.CR.Spec
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Log1p.F64.CR.Inst

open Mathri.Log1p Mathri.Log2.F64.Data

/-- The axioms `mathri_log1p_cr` rests on. -/
def crAxioms : String := "Mathri.TMD.log1p_tmd, Mathri.TMD.log1p_tmd_small"

def log1p_cr : CertifiedLog1pCR where
  fn := log1pCRFn false W (lpAccCall D) (lpNAccCall Mathri.Atan.F64.CR.AccData.D D) lpSCall
    "mathri_log1p_cr"
  theorem_ := "Mathri.Log1p.F64.CR.Inst.log1p_cr"
  sound := log1pCRFn_spec false Mathri.Log2.F64.Inst.inst (lpAccCall_ir _) (lpNAccCall_ir _ _)
    lpSCall_ir
    (lpAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lpNAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lpSCall_spec _

def log1p_crNoFma : CertifiedLog1pCR where
  fn := log1pCRFn true W (lpAccCall D) (lpNAccCall Mathri.Atan.F64.CR.AccData.D D) lpSCall
    "mathri_log1p_cr"
  theorem_ := "Mathri.Log1p.F64.CR.Inst.log1p_crNoFma"
  sound := log1pCRFn_spec true Mathri.Log2.F64.Inst.inst (lpAccCall_ir _) (lpNAccCall_ir _ _)
    lpSCall_ir
    (lpAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lpNAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lpSCall_spec _

end Mathri.Log1p.F64.CR.Inst
