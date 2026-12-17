/-
The binary32 `exp10` programs `p0` are faithful in every rounding mode, with no axiom: for any
kernel within `2^-45·10^x` of `10^x` on `-150 < x·log2 10 < 129`, and any last rounding at least as
close as `RN` (`e10FGW_faithful`); the kernel with FMA in any mode (`e10KerFmaM_spec`, from the
reduction `e10RedM` and the core `Mathri.Exp2.e2CoreFmaM_spec`) and the last rounding
`Mathri.F32.rndBF` make `mathri_exp10f_p0` (`e10FnFma_faithful`), the FMA-free kernel
(`e10KerM_spec`) its FMA-free variant (`e10FnB_faithful`).
-/
module

public import Mathri.Exp10.Spec
public import Mathri.Exp10.F32.Red
public import Mathri.Exp10.F32.Ends
public import Mathri.Exp2.F32.P0.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.AnyMode.Kernel
import Mathri.Exp2.F32.P0.Core
import Mathri.Exp2.F32.P0.Err
import Mathri.F32.Decode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- The obligations of an instance: those of `exp2`'s core and those of `log2 10 ≈ IH + IL`. -/
structure E10Inst (E : EfWords) (c1 c2 c3 c4 c5 : ℚ) (n : ℕ) (il : ℚ) : Prop where
  base : E2Inst E.W c1 c2 c3 c4 c5
  red : E10RedInst E n il

/-- A kernel within `2^-45·10^x` of `10^x` on `-150 < x·log2 10 < 129`, finite. -/
def E10KerOK (K : Binary32 → Binary64) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → -150 < F32.val x * (Real.log 10 / Real.log 2) →
    F32.val x * (Real.log 10 / Real.log 2) < 129 →
    Fin64 (K x) ∧ |val (K x) - (10 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 45 * (10 : ℝ) ^ F32.val x

/-- **The kernel with FMA in any mode.** -/
theorem e10KerFmaM_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : E10Inst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    E10KerOK (efKerFmaM m E) := by
  intro x hx hlo hhi
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := e10RedM m hI.red hx hlo hhi
  obtain ⟨hf, hc⟩ :=
    e2CoreFmaM_spec m hI.base hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  rw [exp10_eq_two_rpow]
  refine e2Ker_close ?_ hc
  convert hrd using 2; ring

/-- **The FMA-free kernel in any mode.** -/
theorem e10KerM_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : E10Inst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    E10KerOK (efKerM m E) := by
  intro x hx hlo hhi
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := e10RedM m hI.red hx hlo hhi
  obtain ⟨hf, hc⟩ :=
    e2CoreM_spec m hI.base hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  rw [exp10_eq_two_rpow]
  refine e2Ker_close ?_ hc
  convert hrd using 2; ring

/-- The ends and the non-finite inputs, for any last step. -/
theorem e10W_ends (fin : Binary32 → Binary32) :
    Exp10SpecEnds32 (e2FGW wHiT32 wLoT32 fin) := by
  obtain ⟨hHf, -⟩ := wHiT_spec
  obtain ⟨hLf, -⟩ := wLoT_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHiT32 wLoT32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (e10_hi' hx (le_mul_log10_iff.1 h)),
    fun x hx h => ?_, hn, hi, hni⟩
  have h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := e10_lo' hc
    have := mul_log10_le_iff.1 h
    linarith
  exact e2FGW_lo fin hHf hLf hx (h2.trans wLoT_lt_wHiT) h2

/-- **The shell is faithful** around a kernel within `2^-45` and a last rounding as close as
`RN`. -/
theorem e10FGW_faithful {K : Binary32 → Binary64} {R : Binary64 → Binary32} (hK : E10KerOK K)
    (hR : RndOK R) : Exp10Spec32 (e2FGW wHiT32 wLoT32 (fun x => R (K x))) 0 := by
  obtain ⟨hHf, -⟩ := wHiT_spec
  obtain ⟨hLf, -⟩ := wLoT_spec
  refine ⟨?_, e10W_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have hhi' := mul_log10_lt_iff.1 hhi
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := e10_hi_ge hc
    linarith
  have h0 := exp10_pos (F32.val x)
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (10 : ℝ) ^ F32.val x) (s := (10 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((10 : ℝ) ^ F32.val x))])
    rw [roundAt_exp10_tiny (e10_lo hx h2).le] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hX := e10_hi hx h1
    obtain ⟨hf, hb⟩ := hK x hx (e10_lo' h2) (by linarith)
    have hr : |val (K x) - (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2))| ≤
        1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2)) := by
      rw [← exp10_eq_two_rpow]; exact hb
    obtain ⟨f', hw⟩ := hR _ hf (e10_range45 hX hr)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel ((10 : ℝ) ^ F32.val x)
    rw [abs_of_pos h0] at h
    have : (1 : ℝ) / 2 ^ 45 ≤ 2 ^ (-25 : ℤ) := by norm_num
    nlinarith

/-- **`mathri_exp10f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem e10FnFma_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : E10Inst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) (m : Mode) : Exp10Spec32 ((e10FnFma E name).runM m) 0 := by
  rw [show (e10FnFma E name).runM m = _ from funext (e10FnFma_runM m E name)]
  exact e10FGW_faithful (e10KerFmaM_spec m hI hP) (rndBF_ok m)

/-- **Its FMA-free variant is faithful in every rounding mode**, with no axiom. -/
theorem e10FnB_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : E10Inst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) (m : Mode) : Exp10Spec32 ((e10FnB E name).runM m) 0 := by
  rw [show (e10FnB E name).runM m = _ from funext (e10FnB_runM m E name)]
  exact e10FGW_faithful (e10KerM_spec m hI hP) (rndBF_ok m)

/-- A program faithful in every mode is in round-to-nearest, for `CertifiedExp10f`. -/
theorem exp10Spec32_rn {f : Fn1} (h : Exp10Spec32 (f.runM .nearest) 0) : Exp10Spec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Exp10
