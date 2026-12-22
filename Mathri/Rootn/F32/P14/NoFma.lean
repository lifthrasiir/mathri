/-
`mathri_rootnf_p14` without FMA: within `2^14` ulp with no axiom, all in binary32 on the fast path
(`Mathri.Rootn.rzCore`), with the kernels of the FMA-free `powf_p14` (`Mathri.Pow.F32.P14.NoFma`):
the `log2` kernel of `log2f_p6` with a product and a sum per step, the `2^r` kernel of
`exp2f_p6` likewise, on `y = 1/(float)n`; the other inputs run the faithful FMA-free core of
`rootnf_p0` (`Mathri.Pow.F32.Inst.magP0`).
-/
module

public import Mathri.Rootn.F32.PnSpec
public import Mathri.Rootn.F32.P0.NoFma
public import Mathri.Pow.F32.P14.NoFma
public import Mathri.Pow.F32.PnBoundT

@[expose] public section

namespace Mathri.Rootn.F32.P14.NoFma

open Mathri.Rootn Mathri.Pow Mathri.IR FloatLib.Floats
open Mathri.Pow.F32.P14.NoFma (Lg log_rel)

/-- The faithful FMA-free core of `rootnf_p0`, on `(ax, n)`, in the context `[n, ax]`. -/
def slowIR : Exp [.u64, .u32] .u32 := ydMag Pow.F32.Inst.magP0 (v# 1) (v# 0)

theorem slow_ok (ax : BitVec 32) (n : BitVec 64) :
    slowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0 ax (ydOf n) :=
  ydMag_ok Pow.F32.Inst.magP0_ok (Γ' := [.u64, .u32]) (v# 1) (v# 0) (.cons n (.cons ax .nil))

theorem bound : PzBoundT (1 / 2 ^ 22) (2 ^ 6 / 2 ^ 24) Pow.F32.NoFma.ExpCert.ε 14 :=
  pzBoundT14 (by positivity) (by norm_num) (by unfold Pow.F32.NoFma.ExpCert.ε; positivity)
    Pow.F32.NoFma.ExpCert.ε_le8 (by unfold Pow.F32.NoFma.ExpCert.ε; norm_num)

/-- The core, as the C function `rootnf_core_p14_nofma`. -/
def mag {Γ : List Ty} (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  rzCallIR (lgMIR Log2.F32.P6.Data.P2) (e2mKIR Pow.F32.NoFma.ExpCert.cw)
    "rootnf_core_p14_nofma" "rootnf_core_p14_nofma_slow" slowIR ax n

theorem mag_ok : RtMagOK mag (rzCore Lg Pow.F32.P9.NoFma.K
    (fun ax n => pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0 ax (ydOf n))) :=
  rzCallIR_ok (lgM_ok _) Pow.F32.P9.NoFma.ker_ok _ _ slow_ok

/-- `mathri_rootnf_p14` without FMA. -/
def rootnf_p14 : CertifiedRootnf where
  fn := ⟨"mathri_rootnf_p14", rootnfQIRGN "rootnf_p14_nofma_slow" mag⟩
  p := 14
  theorem_ := "Mathri.Rootn.F32.P14.NoFma.rootnf_p14"
  sound := by
    have h : (⟨"mathri_rootnf_p14", rootnfQIRGN "rootnf_p14_nofma_slow" mag⟩ : Fn2N).run =
        rootnfQGN (rzCore Lg Pow.F32.P9.NoFma.K
          (fun ax n => pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0 ax (ydOf n))) :=
      funext fun x => funext fun n => rootnfQIRGN_eval _ mag_ok x n
    rw [h]
    exact rootnfQ_pn log_rel Pow.F32.NoFma.ExpCert.ker_ok bound
      (fun n hn ax hf h0 => rootMagNF_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst hf h0 hn)

end Mathri.Rootn.F32.P14.NoFma
