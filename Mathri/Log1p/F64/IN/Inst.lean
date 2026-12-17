/-
`mathri_log1p_in`: the enclosure of the binary64 `log1p` (`Mathri.Log1p.log1pInFn`), the fast path of
`asinh_in` (`Mathri.Asinh.arInZN`, on the kernel words of the binary64 `log2`,
`Mathri.Log2.F64.Data`) on `log1p_cr`'s arguments, around three accurate paths with truncating
outputs: `asinh_cr`'s kernel on `1 + x` for `x ≥ 2^-26` (`Mathri.Log1p.F64.IN.LinAcc`), on
`(1 + a)/(1 - a)` and `1 + a` for `-1 < x ≤ -2^-26`, and the series for `2^-54 ≤ |x| < 2^-26`
(`Mathri.Log1p.F64.IN.LinSmall`), on the data of `log2`'s accurate kernel and of `atan`'s reciprocal
(`Mathri.Atan.F64.CR.AccData`), under the axioms `Mathri.TMD.log1p_in_tmd` and
`Mathri.TMD.log1p_in_tmd_small`. With FMA (`log1p_in`) and its FMA-free variant under the same name
(`log1p_inNoFma`: `asinh_in`'s FMA-free fast path; the accurate paths are integer code, shared).
-/
module

public import Mathri.Log1p.F64.IN.Spec
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Log1p.F64.IN.Inst

open Mathri.Log1p Mathri.Log2.F64.Data

/-- The axioms `mathri_log1p_in` rests on. -/
def inAxioms : String := "Mathri.TMD.log1p_in_tmd, Mathri.TMD.log1p_in_tmd_small"

def log1p_in : CertifiedLog1pIn where
  fn := log1pInFn false W (lpAccInCall D) (lpNAccInCall Mathri.Atan.F64.CR.AccData.D D) lpSInCall
    "mathri_log1p_in"
  theorem_ := "Mathri.Log1p.F64.IN.Inst.log1p_in"
  sound := log1pInFn_spec false Mathri.Log2.F64.Inst.inst (lpAccInCall_ir _) (lpNAccInCall_ir _ _)
    lpSInCall_ir
    (lpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lpSInCall_spec _

def log1p_inNoFma : CertifiedLog1pIn where
  fn := log1pInFn true W (lpAccInCall D) (lpNAccInCall Mathri.Atan.F64.CR.AccData.D D) lpSInCall
    "mathri_log1p_in"
  theorem_ := "Mathri.Log1p.F64.IN.Inst.log1p_inNoFma"
  sound := log1pInFn_spec true Mathri.Log2.F64.Inst.inst (lpAccInCall_ir _) (lpNAccInCall_ir _ _)
    lpSInCall_ir
    (lpAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK)
    (lpNAccInCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin)
    lpSInCall_spec _

end Mathri.Log1p.F64.IN.Inst
