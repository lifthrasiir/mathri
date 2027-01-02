/-
The error of the kernel of the binary32 `cot` and `csc` below `2^-12` in the caller's rounding mode
(`Mathri.Special.Cot.kerTiny`, `Mathri.Special.Cot.F32.IN.AnyKer`).
-/
module

public import Mathri.Special.Cot.F32.IN.AnyKer
import Mathri.Special.Cot.F32.CR.Small
import Mathri.Tan.F32.CR.RowFn
import Mathri.Tan.F32.Lower
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F32.Decode
import Mathri.F32.Ops
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (rdM rdIR rdIR_evalM rdM_err rdOK_64 rdOK_128 kerI kerD ksinIR ksinM)
open Mathri.Tan.Row (ktanIR ktanM ktanM_err)

/-! ## Below `2^-12` -/

/-- `cot` and `csc` against their two first terms. -/
private theorem tiny_encl {k : Kind} (hk : k.odd = true) {X : ℝ} (h0 : X ≠ 0) (h1 : |X| ≤ 1 / 4096) :
    |k.F X - (1 / X + (if k = .cot then -(1 / 3) else 1 / 6) * X)| ≤ |X| ^ 3 / 8 := by
  have pos : ∀ t : ℝ, 0 < t → t ≤ 1 / 4096 →
      |k.F t - (1 / t + (if k = .cot then -(1 / 3) else 1 / 6) * t)| ≤ t ^ 3 / 8 := by
    intro t t0 t1
    have t3 : 0 ≤ t ^ 3 := by positivity
    cases k
    · have h := cot_small t0 t1
      rw [Real.cot_eq_cos_div_sin] at h
      change |Real.cos t / Real.sin t - (1 / t + -(1 / 3) * t)| ≤ t ^ 3 / 8
      exact abs_le.2 ⟨by linarith only [h.1], by linarith only [h.2, t3]⟩
    · have h := csc_small t0 t1
      change |1 / Real.sin t - (1 / t + 1 / 6 * t)| ≤ t ^ 3 / 8
      exact abs_le.2 ⟨by linarith only [h.1, t3], by linarith only [h.2]⟩
    · exact absurd hk (by decide)
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h1 ⊢
    have h := pos (-X) (by linarith only [hn]) h1
    rw [k.F_neg, ite_eq_left hk] at h
    rw [← abs_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) h
    rw [div_neg]; ring
  · rw [abs_of_pos hp] at h1 ⊢
    exact pos X hp h1

set_option maxHeartbeats 1000000 in
/-- **Below `2^-12`** `cot` and `csc`. -/
theorem kerTiny_spec {k : Kind} (hk : k.odd = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2 ^ 126 ≤ |F32.val x|) (hhi : |F32.val x| < 1 / 4096) :
    KerOK (kerTiny k m x) (k.F (F32.val x)) := by
  obtain ⟨xf, xv⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := one_spec
  have hpos : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) hlo
  have hX0 : F32.val x ≠ 0 := abs_pos.1 hpos
  have henc := tiny_encl hk hX0 hhi.le
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 140 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hR : |1 / F32.val x| = 1 / |F32.val x| := by rw [abs_div, abs_one]
  have hR1 : 4096 ≤ |1 / F32.val x| := by
    rw [hR, le_div_iff₀ hpos]; linarith only [hhi]
  have hR2 : |1 / F32.val x| ≤ 2 ^ 126 := by
    rw [hR, div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 ^ 126)
    have e : (2 : ℝ) ^ 126 * (1 / 2 ^ 126) = 1 := by norm_num
    linarith only [this, e]
  have hXR : |F32.val x| ≤ 1 / 2 ^ 24 * |1 / F32.val x| := by
    have h2 : |F32.val x| * |F32.val x| ≤ 1 / 4096 * (1 / 4096) :=
      mul_le_mul hhi.le hhi.le hpos.le (by norm_num)
    rw [hR, mul_one_div, le_div_iff₀ hpos]
    linarith only [h2]
  have hX3 : |F32.val x| ^ 3 ≤ 1 / 2 ^ 48 * |1 / F32.val x| := by
    have h2 : |F32.val x| * |F32.val x| ≤ 1 / 4096 * (1 / 4096) :=
      mul_le_mul hhi.le hhi.le hpos.le (by norm_num)
    have h4 := mul_le_mul h2 h2 (by positivity) (by norm_num)
    rw [hR, mul_one_div, le_div_iff₀ hpos]
    refine le_trans (le_of_eq ?_) (h4.trans (by norm_num))
    ring
  have hx0 : val (extM m x) ≠ 0 := by rw [xv]; exact hX0
  obtain ⟨fr, er⟩ := divM_err m f1 xf hx0 (by rw [v1, xv]; exact big (hR2.trans (by norm_num)))
  rw [v1, xv, two_u_52] at er
  set c : ℝ := if k = .cot then 1 / 3 else 1 / 6 with hc
  set w : Binary64 := ExecFloat.Binary.ofNatBits (if k = .cot then wThird else wSixth) with hwd
  obtain ⟨fw, hw, hwb⟩ : Fin64 w ∧ |val w - c| ≤ 1 / 2 ^ 53 ∧ |c| ≤ 1 / 2 := by
    obtain ⟨c1, c2⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
    obtain ⟨d1, d2⟩ := of_decodes (w := wSixth) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
    rw [hwd, hc]
    split_ifs
    · refine ⟨c1, ?_, by norm_num [abs_le]⟩
      rw [c2]; push_cast; rw [abs_le]; constructor <;> norm_num
    · refine ⟨d1, ?_, by norm_num [abs_le]⟩
      rw [d2]; push_cast; rw [abs_le]; constructor <;> norm_num
  have hwv : |val w| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val w) c
    linarith only [this, hw, hwb, show (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 by norm_num]
  have hXw : |F32.val x * val w| ≤ |F32.val x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hwv
  obtain ⟨fa, ea⟩ := mulM_err m xf fw (by
    rw [xv]; exact big (hXw.trans (hhi.le.trans (by norm_num))))
  rw [xv, two_u_52] at ea
  set r := val (ExecFloat.Binary.div one64 (extM m x) m) with hr
  set a := val (ExecFloat.Binary.mul (extM m x) w m) with ha
  have hη : 2 * η ≤ 1 / 2 ^ 100 * |1 / F32.val x| := by
    refine two_eta_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hR1 (by positivity)))
    norm_num
  have hrb : |r| ≤ 2 * |1 / F32.val x| := by
    have := abs_sub_abs_le_abs_sub r (1 / F32.val x)
    linarith only [this, er, hη, abs_nonneg (1 / F32.val x)]
  have hab : |a| ≤ 1 / 2 ^ 20 * |1 / F32.val x| := by
    have := abs_sub_abs_le_abs_sub a (F32.val x * val w)
    linarith only [this, ea, hXw, hXR, hη, abs_nonneg (1 / F32.val x)]
  -- `x·w` against `x·c`
  have hac : |a - c * F32.val x| ≤ 1 / 2 ^ 70 * |1 / F32.val x| := by
    have t := abs_sub_le a (F32.val x * val w) (c * F32.val x)
    have e : F32.val x * val w - c * F32.val x = (val w - c) * F32.val x := by ring
    have b : |(val w - c) * F32.val x| ≤ 1 / 2 ^ 53 * |F32.val x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    rw [e] at t
    linarith only [t, b, ea, hXw, hXR, hη, abs_nonneg (1 / F32.val x)]
  have e : (if k = .cot then -(1 / 3) else 1 / 6 : ℝ) = if k = .cot then -c else c := by
    rw [hc]; split_ifs <;> rfl
  rw [e] at henc
  set d : ℝ := if k = .cot then -c else c with hd
  have hdb : |d * F32.val x| ≤ 1 / 2 * |F32.val x| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [hd]; split_ifs
    · rwa [abs_neg]
    · exact hwb
  have hf : |k.F (F32.val x) - 1 / F32.val x| ≤ 1 / 2 ^ 20 * |1 / F32.val x| := by
    have t := abs_sub_le (k.F (F32.val x)) (1 / F32.val x + d * F32.val x) (1 / F32.val x)
    rw [add_sub_cancel_left] at t
    linarith only [t, hdb, henc, hX3, hXR, abs_nonneg (1 / F32.val x)]
  have hf1 : |1 / F32.val x| ≤ 2 * |k.F (F32.val x)| := by
    have := abs_sub_abs_le_abs_sub (1 / F32.val x) (k.F (F32.val x))
    rw [abs_sub_comm] at this
    linarith only [this, hf, abs_nonneg (1 / F32.val x)]
  have hf2 : |k.F (F32.val x)| ≤ 2 * |1 / F32.val x| := by
    have := abs_sub_abs_le_abs_sub (k.F (F32.val x)) (1 / F32.val x)
    linarith only [this, hf, abs_nonneg (1 / F32.val x)]
  obtain ⟨r1, r2⟩ := range_of (f := k.F (F32.val x))
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 2048) (by linarith only [hf1, hR1]))
    (hf2.trans (le_trans (mul_le_mul_of_nonneg_left hR2 (by norm_num)) (by norm_num)))
  -- the last operation
  have last : ∀ (y : Binary64) (s : ℝ), Fin64 y → |val y - s| ≤ 1 / 2 ^ 52 * |s| + 2 * η →
      |s - (1 / F32.val x + d * F32.val x)| ≤ 1 / 2 ^ 50 * |1 / F32.val x| → KerOK y (k.F (F32.val x)) := by
    intro y s fy ey es
    refine ⟨r1, r2, fy, ?_⟩
    rw [abs_sub_comm] at henc
    have t1 := abs_sub_le (val y) s (k.F (F32.val x))
    have t2 := abs_sub_le s (1 / F32.val x + d * F32.val x) (k.F (F32.val x))
    have hsb : |s| ≤ 2 * |1 / F32.val x| := by
      have t3 := abs_sub_abs_le_abs_sub s (1 / F32.val x + d * F32.val x)
      have t4 := abs_add_le (1 / F32.val x) (d * F32.val x)
      linarith only [t3, t4, hdb, es, hXR, abs_nonneg (1 / F32.val x)]
    linarith only [t1, t2, ey, hsb, es, henc, hX3, hf1, hη, abs_nonneg (1 / F32.val x)]
  have big2 : |r| + |a| ≤ 2 ^ 140 := by
    linarith only [hrb, hab, hR2, show (3 : ℝ) * 2 ^ 126 ≤ 2 ^ 140 by norm_num]
  rw [abs_sub_comm] at hac
  cases hk' : k
  · have hw3 : w = ExecFloat.Binary.ofNatBits wThird := by rw [hwd, hk']; rfl
    have hd3 : d = -c := by rw [hd, hk']; rfl
    obtain ⟨fy, ey⟩ := subM_err m fr fa (big ((abs_sub _ _).trans big2))
    rw [two_u_52, ← hr, ← ha] at ey
    rw [← hk']
    refine (?_ : KerOK (ExecFloat.Binary.sub (ExecFloat.Binary.div one64 (extM m x) m)
      (ExecFloat.Binary.mul (extM m x) w m) m) (k.F (F32.val x))) |> fun h => by
        rw [hw3] at h; rw [hk'] at h ⊢; exact h
    refine last _ (r - a) fy ey ?_
    have es : r - a - (1 / F32.val x + d * F32.val x) = (r - 1 / F32.val x) + (c * F32.val x - a) := by
      rw [hd3]; ring
    rw [es]
    refine (abs_add_le _ _).trans ?_
    linarith only [er, hac, hη, abs_nonneg (1 / F32.val x)]
  · have hw6 : w = ExecFloat.Binary.ofNatBits wSixth := by rw [hwd, hk']; rfl
    have hd6 : d = c := by rw [hd, hk']; rfl
    obtain ⟨fy, ey⟩ := addM_err m fr fa (big ((abs_add_le _ _).trans big2))
    rw [two_u_52, ← hr, ← ha] at ey
    rw [← hk']
    refine (?_ : KerOK (ExecFloat.Binary.add (ExecFloat.Binary.div one64 (extM m x) m)
      (ExecFloat.Binary.mul (extM m x) w m) m) (k.F (F32.val x))) |> fun h => by
        rw [hw6] at h; rw [hk'] at h ⊢; exact h
    refine last _ (r + a) fy ey ?_
    have es : r + a - (1 / F32.val x + d * F32.val x) = (r - 1 / F32.val x) - (c * F32.val x - a) := by
      rw [hd6]; ring
    rw [es]
    refine (abs_sub _ _).trans ?_
    linarith only [er, hac, hη, abs_nonneg (1 / F32.val x)]
  · rw [hk'] at hk; exact absurd hk (by decide)

end Mathri.Special.Cot
