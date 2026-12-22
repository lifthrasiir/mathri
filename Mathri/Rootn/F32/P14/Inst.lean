/-
`mathri_rootnf_p14`: within `2^14` ulp with no axiom, all in binary32 on the fast path
(`Mathri.Rootn.rzCore`). The `log2` kernel is the fast path of `log2f_p6` and the `2^r` kernel that
of `exp2f_p6` (`Mathri.Pow.F32.P14.Inst`), the exponent `y = 1/(float)n`; the other inputs run the
faithful core of `rootnf_p0` (`Mathri.Pow.pqMag`).
-/
module

public import Mathri.Rootn.F32.PnSpec
public import Mathri.Rootn.F32.P0.Inst
public import Mathri.Pow.F32.P14.Inst
public import Mathri.Pow.F32.PnBoundT

@[expose] public section

namespace Mathri.Rootn.F32.P14.Inst

open Mathri.Rootn Mathri.Pow Mathri.IR FloatLib.Floats
open Mathri.Pow.F32.P14.Inst (Lg K lg_ok ker_ok)

/-- The faithful core of `rootnf_p0`, on `(ax, n)`, in the context `[n, ax]`. -/
def slowIR : Exp [.u64, .u32] .u32 := ydMag magQ (v# 1) (v# 0)

theorem slow_ok (ax : BitVec 32) (n : BitVec 64) :
    slowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pqMag ax (ydOf n) :=
  ydMag_ok magQ_ok (Γ' := [.u64, .u32]) (v# 1) (v# 0) (.cons n (.cons ax .nil))

theorem bound : PzBoundT (1 / 2 ^ 22) (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) Exp2.F32.P6.Cert.ε 14 :=
  pzBoundT14 (by positivity) (by norm_num) (by unfold Exp2.F32.P6.Cert.ε; positivity)
    Exp2.F32.P6.Cert.ε_le8 (by unfold Exp2.F32.P6.Cert.ε; norm_num)

/-- The core, as the C function `rootnf_core_p14`. -/
def mag {Γ : List Ty} (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  rzCallIR (Log2.lp32FastIR Log2.F32.P6.Data.P2) (Exp2.e2pKIR Exp2.F32.P6.Cert.cw)
    "rootnf_core_p14" "rootnf_core_p14_slow" slowIR ax n

theorem mag_ok : RtMagOK mag (rzCore Lg K (fun ax n => pqMag ax (ydOf n))) :=
  rzCallIR_ok lg_ok ker_ok _ _ slow_ok

/-- `mathri_rootnf_p14`. -/
def rootnf_p14 : CertifiedRootnf where
  fn := ⟨"mathri_rootnf_p14", rootnfQIRGN "rootnf_p14_slow" mag⟩
  p := 14
  theorem_ := "Mathri.Rootn.F32.P14.Inst.rootnf_p14"
  sound := by
    have h : (⟨"mathri_rootnf_p14", rootnfQIRGN "rootnf_p14_slow" mag⟩ : Fn2N).run =
        rootnfQGN (rzCore Lg K (fun ax n => pqMag ax (ydOf n))) :=
      funext fun x => funext fun n => rootnfQIRGN_eval _ mag_ok x n
    rw [h]
    exact rootnfQ_pn Pow.F32.P14.Inst.log_rel Exp2.F32.P6.Cert.ker_ok bound
      (fun n hn ax hf h0 => rootMag_p0 Pow.F32.P0.Cert.linst Pow.F32.P0.Cert.einst hf h0 hn)

end Mathri.Rootn.F32.P14.Inst
