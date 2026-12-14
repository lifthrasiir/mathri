/-
The binary32 `exp2` `p0` programs are faithful in every rounding mode, with no axiom: for any
kernel within `2^-45·2^x` of `2^x` on `-150 < x < 128`, and any last rounding at least as close as
`RN` (`e2FGW_faithful`); the kernel with FMA in any mode (`e2KerFmaM_spec`, from the reduction
`e2RedM` and the core `e2CoreFmaM_spec`) and the last rounding `Mathri.F32.rndBF` (`Mathri.F32.rndBF_spec`) make
`mathri_exp2f_p0` (`e2FnFma_faithful`), the FMA-free kernel its variant (`e2FnB_faithful`).
-/
module

public import Mathri.Exp2.F32.Spec
public import Mathri.Exp2.F32.P0.Fn
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.Exp2.F32.AnyMode.Kernel
import Mathri.Exp2.F32.P0.Err
import Mathri.F32.Decode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- A kernel within `2^-45·2^x` of `2^x` on `-150 < x < 128`, finite. -/
def E2KerOK (K : Binary32 → Binary64) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → -150 < F32.val x → F32.val x < 128 →
    Fin64 (K x) ∧ |val (K x) - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ F32.val x

/-- A last rounding: on a finite binary64 up to the largest finite binary32, a finite binary32 at
least as close as `RN`. -/
def RndOK (R : Binary64 → Binary32) : Prop :=
  ∀ y : Binary64, Fin64 y → |val y| ≤ (Model.posMaxFinite F32.fmt).toReal →
    F32.Fin32 (R y) ∧ |F32.val (R y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y|

theorem rndBF_ok (m : Mode) : RndOK (F32.rndBF m) := fun _ hy hr => F32.rndBF_spec m hy hr

/-- **The kernel with FMA in any mode.** -/
theorem e2KerFmaM_spec (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : E2Inst W c1 c2 c3 c4 c5) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    E2KerOK (e2KerFmaM m W) := by
  intro x hx hlo hhi
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits, -, -, -⟩ := e2RedM m hx hlo.le hhi
  obtain ⟨hf, hc⟩ := e2CoreFmaM_spec m hI hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, e2Ker_close ?_ hc⟩
  convert hrd using 2; ring

/-- The FMA-free kernel in any mode (`e2KerM`), as `Mathri.Exp2.F32.AnyMode.Spec` has it. -/
theorem e2KerM_ok (m : Mode) {W : E2Words} {c1 c2 c3 c4 c5 : ℚ}
    (hI : E2Inst W c1 c2 c3 c4 c5) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    E2KerOK (e2KerM m W) := by
  intro x hx hlo hhi
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits, -, -, -⟩ := e2RedM m hx hlo.le hhi
  obtain ⟨hf, hc⟩ := e2CoreM_spec m hI hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, e2Ker_close ?_ hc⟩
  convert hrd using 2; ring

/-- The ends and the non-finite inputs of `exp2`, for any last step. -/
private theorem e2W_ends (fin : Binary32 → Binary32) : Exp2SpecEnds32 (e2FGW wHi32 wLo32 fin) := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHi32 wLo32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (by rw [hHv]; exact h),
    fun x hx h => e2FGW_lo fin hHf hLf hx (by rw [hHv]; linarith) (by rw [hLv]; linarith), hn, hi,
    hni⟩

/-- **The shell is faithful** around a kernel within `2^-45` and a last rounding as close as
`RN`. -/
theorem e2FGW_faithful {K : Binary32 → Binary64} {R : Binary64 → Binary32} (hK : E2KerOK K)
    (hR : RndOK R) : Exp2Spec32 (e2FGW wHi32 wLo32 (fun x => R (K x))) 0 := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  refine ⟨?_, e2W_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by
    rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (2 : ℝ) ^ F32.val x) (s := (2 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((2 : ℝ) ^ F32.val x))])
    rw [roundAt_two_rpow_tiny hl] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hlo : -150 < F32.val x := by rw [hLv] at h2; linarith
    obtain ⟨hf, hb⟩ := hK x hx hlo hhi
    obtain ⟨f', hw⟩ := hR _ hf (e2_range45 (f32_lt_128 hx hhi) hb)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel ((2 : ℝ) ^ F32.val x)
    have h0 := Mathri.Real.two_rpow_pos (F32.val x)
    rw [abs_of_pos h0] at h
    have : (1 : ℝ) / 2 ^ 45 ≤ 2 ^ (-25 : ℤ) := by norm_num
    nlinarith

/-- **`mathri_exp2f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem e2FnFma_faithful {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode) :
    Exp2Spec32 ((e2FnFma W name).runM m) 0 := by
  rw [show (e2FnFma W name).runM m = _ from funext (e2FnFma_runM m W name)]
  exact e2FGW_faithful (e2KerFmaM_spec m hI hP) (rndBF_ok m)

/-- **Its FMA-free variant is faithful in every rounding mode**, with no axiom. -/
theorem e2FnB_faithful {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode) :
    Exp2Spec32 ((e2FnB W name).runM m) 0 := by
  rw [show (e2FnB W name).runM m = _ from funext (e2FnB_runM m W name)]
  exact e2FGW_faithful (e2KerM_ok m hI hP) (rndBF_ok m)

/-- A program faithful in every mode is in round-to-nearest, for `Mathri.Exp2.CertifiedExp2f`. -/
theorem exp2Spec32_rn {f : Fn1} (h : Exp2Spec32 (f.runM .nearest) 0) : Exp2Spec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Exp2
