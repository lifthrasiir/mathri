/-
The binary32 exponential's `p0` programs are faithful in every rounding mode, with no axiom: for
any kernel within `2^-45·e^x` of `e^x` on `-150 < x/log 2 < 129`, and any last rounding at least as
close as `RN` (`efFGW_faithful`); the kernel with FMA in any mode (`efKerFmaM_spec`, from the
reduction `efRedM` and the core `Mathri.Exp2.e2CoreFmaM_spec`) and the last rounding
`Mathri.F32.rndBF` make `mathri_expf_p0` (`efFnFma_faithful`), the FMA-free kernel
(`efKerM_spec`) its variant (`efFnB_faithful`).
-/
module

public import Mathri.Exp.F32.Spec
public import Mathri.Exp.F32.P0.Fn
public import Mathri.Exp.F32.AnyMode.Kernel
public import Mathri.Exp2.F32.P0.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Decode
import Mathri.F64.Bits
import Mathri.Exp2.F32.P0.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- A kernel within `2^-45·e^x` of `e^x` on `-150 < x/log 2 < 129`, finite. -/
def EfKerOK (K : Binary32 → Binary64) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → -150 < F32.val x / Real.log 2 → F32.val x / Real.log 2 < 129 →
    Fin64 (K x) ∧ |val (K x) - Real.exp (F32.val x)| ≤ 1 / 2 ^ 45 * Real.exp (F32.val x)

/-- **The kernel with FMA in any mode.** -/
theorem efKerFmaM_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    EfKerOK (efKerFmaM m E) := by
  intro x hx hlo hhi
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := efRedM m hI.red hx hlo hhi
  obtain ⟨hf, hc⟩ :=
    e2CoreFmaM_spec m hI.base hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  rw [Mathri.Real.exp_eq_two_rpow]
  refine e2Ker_close ?_ hc
  convert hrd using 2; ring

/-- The ends and the non-finite inputs, for any last step. -/
private theorem efW_ends (fin : Binary32 → Binary32) : ExpSpecEnds32 (e2FGW wHiE32 wLoE32 fin) := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHiE32 wLoE32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (ef_hi' hx h), fun x hx h => ?_, hn, hi, hni⟩
  have h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := ef_lo' hc
    rw [lt_div_iff₀ Mathri.Real.log2_pos] at this
    linarith
  exact e2FGW_lo fin hHf hLf hx (h2.trans wLo_lt_wHi) h2

/-- **The shell is faithful** around a kernel within `2^-45` and a last rounding as close as
`RN`. -/
theorem efFGW_faithful {K : Binary32 → Binary64} {R : Binary64 → Binary32} (hK : EfKerOK K)
    (hR : RndOK R) : ExpSpec32 (e2FGW wHiE32 wLoE32 (fun x => R (K x))) 0 := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  refine ⟨?_, efW_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 := ef_hi_of hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have h0 := Real.exp_pos (F32.val x)
    have := F32.faithful (z := Real.exp (F32.val x)) (s := Real.exp (F32.val x))
      (by rw [sub_self, abs_zero]; linarith [le_trans (by positivity) (F32.ulp_ge (Real.exp (F32.val x)))])
    rw [roundAt_exp_tiny (ef_lo hx h2)] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hX := ef_hi hx h1
    obtain ⟨hf, hb⟩ := hK x hx (ef_lo' h2) (by linarith)
    have hr : |val (K x) - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
        1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
      rw [← Mathri.Real.exp_eq_two_rpow]; exact hb
    obtain ⟨f', hw⟩ := hR _ hf (e2_range45 hX hr)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel (Real.exp (F32.val x))
    have h0 := Real.exp_pos (F32.val x)
    rw [abs_of_pos h0] at h
    have : (1 : ℝ) / 2 ^ 45 ≤ 2 ^ (-25 : ℤ) := by norm_num
    nlinarith

/-- **`mathri_expf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem efFnFma_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) (m : Mode) : ExpSpec32 ((efFnFma E name).runM m) 0 := by
  rw [show (efFnFma E name).runM m = _ from funext (efFnFma_runM m E name)]
  exact efFGW_faithful (efKerFmaM_spec m hI hP) (rndBF_ok m)

/-- **Its FMA-free variant is faithful in every rounding mode**, with no axiom. -/
theorem efFnB_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) (m : Mode) : ExpSpec32 ((efFnB E name).runM m) 0 := by
  rw [show (efFnB E name).runM m = _ from funext (efFnB_runM m E name)]
  exact efFGW_faithful (fun x hx hlo hhi => efKerM_spec m hI hP hx hlo hhi) (rndBF_ok m)

/-- A program faithful in every mode is in round-to-nearest, for `Mathri.Exp.CertifiedExpf`. -/
theorem expSpec32_rn {f : Fn1} (h : ExpSpec32 (f.runM .nearest) 0) : ExpSpec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Exp
