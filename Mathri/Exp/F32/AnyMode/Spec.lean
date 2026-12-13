/-
`mathri_expf_p0` (`efFnW`) is faithful in every rounding mode (`efFnW_faithful`), with no axiom:
the kernel in mode `m` is within `2^-45·e^x` of `e^x` (`efKerM_spec`), and the last rounding, on
the words, is at least as close as rounding to nearest (`Mathri.F32.rndWF_spec`), so faithful
(`Mathri.F32.faithful_of_le`). The ends of the range do not round.
-/
module

public import Mathri.Exp.F32.Spec
public import Mathri.Exp.F32.AnyMode.Kernel
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Sin.F32.P0.Faithful
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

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

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem efFnW_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) (m : Mode) : ExpSpec32 ((efFnW E name).runM m) 0 := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  have hrun : (efFnW E name).runM m = e2FGW wHiE32 wLoE32 (fun x => F32.rndWF (efKerM m E x)) :=
    funext (efFnW_runM m E name)
  rw [hrun]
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
    obtain ⟨hf, hb⟩ := efKerM_spec m hI hP hx (ef_lo' h2) (by linarith)
    have hr : |val (efKerM m E x) - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
        1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
      rw [← Mathri.Real.exp_eq_two_rpow]; exact hb
    obtain ⟨f', hw⟩ := F32.rndWF_spec hf (e2_range45 hX hr)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel (Real.exp (F32.val x))
    have h0 := Real.exp_pos (F32.val x)
    rw [abs_of_pos h0] at h
    have : (1 : ℝ) / 2 ^ 45 ≤ 2 ^ (-25 : ℤ) := by norm_num
    nlinarith

/-- The same in round-to-nearest, for `Mathri.Exp.CertifiedExpf`. -/
theorem efFnW_faithful_rn {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    (name : String) : ExpSpec32 (efFnW E name).run 0 := by
  have h := efFnW_faithful hI hP name .nearest
  rwa [show (efFnW E name).runM .nearest = (efFnW E name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Exp
