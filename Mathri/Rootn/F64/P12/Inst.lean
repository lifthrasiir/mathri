/-
The binary64 `rootn` within `2^12` ulp (`Mathri.Rootn.rootnG` on the core `rqMagW`): the fast paths of
`log2_p1` (`Mathri.Log2.F64.P1.Data.P2`) and `exp2_p1` (`Mathri.Exp2.F64.P1.Data.T`) on
`t = log2 a / n`; `mathri_rootn_p12`, with no axiom. `|n| > 2^53` runs p0's core
(`Mathri.Log2.F64.Data.W`, `Mathri.Exp2.F64.Data.W`).

The program needs FMA: the FMA-free ladder runs `mathri_rootn_p0`'s program for this name.
-/
module

public import Mathri.Rootn.F64.P12.Spec
public import Mathri.Pow.F64.P12.Inst
public import Mathri.Rootn.F64.P0.Inst

@[expose] public section

namespace Mathri.Rootn.F64.P12.Inst

open Mathri.Rootn Mathri.Pow Mathri.IR

/-- The core, as the C function `rootn_core_p12`. -/
def mag {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  rqCallIR Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W
    Exp2.F64.Data.W ax n

theorem mag_ok : PnMagOK mag (rqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T
    Log2.F64.Data.W Exp2.F64.Data.W) :=
  rqCallIR_ok _ _ _ _ _

/-- `mathri_rootn_p12`. -/
def rootn_p12 : CertifiedRootn where
  fn := ⟨"mathri_rootn_p12", rootnIR mag⟩
  p := 12
  theorem_ := "Mathri.Rootn.F64.P12.Inst.rootn_p12"
  sound := by
    have h : (⟨"mathri_rootn_p12", rootnIR mag⟩ : Fn2ND).run =
        rootnG (rqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W
          Exp2.F64.Data.W) :=
      funext fun x => funext fun n => rootnIR_eval mag_ok x n
    rw [h]
    exact Mathri.Rootn.rootn_p12 Log2.F64.P1.Data.inst2 Pow.F64.P12.Inst.exp2P1
      Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

end Mathri.Rootn.F64.P12.Inst
