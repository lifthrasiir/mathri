/-
The argument of `atanhf_p2` on `2^-12 ≤ a ≤ 1 - 2^-22`: `u = RN(2a/RN(1 - a))` is within
`(2 + 2^-13)·v·U` of `U = 2a/(1 - a)` (`v = 2^-24 + 2^-50`), `1 + U = (1 + a)/(1 - a)`, and with
`U ≥ 2^-11` the factor `(2 + U)/(2 + 2U)` of `Mathri.Asinh.frac_le_log` is at most
`(2 + 2^-11)/(2 + 2^-10)`: `log(1 + u)` is within `(2 - 2^-12)·2^-24·log(1 + U)` of `log(1 + U)`.
-/
module

public import Mathri.Asinh.F32.P2.Fn
public import Mathri.Asinh.F32.P2.Ops
import Mathri.F32.EFT
import Mathri.Asinh.F32.P2.Arg

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The argument of `atanhf`** on `2^-12 ≤ a ≤ 1 - 2^-22`. -/
theorem a2_atanh_arg {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a)
    (ha2 : val a ≤ 1 - 1 / 2 ^ 22) :
    Fin32 (a2AtU a) ∧ 1 / 2 ^ 13 ≤ val (a2AtU a) ∧ val (a2AtU a) ≤ 2 ^ 24 - 1 ∧
      |Real.log (1 + val (a2AtU a)) - 2 * Real.artanh (val a)| ≤
        (2 - 1 / 2 ^ 12) * (1 / 2 ^ 24) * (2 * Real.artanh (val a)) := by
  obtain ⟨fo, vo⟩ := one32
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hA1 : 0 < 1 - A := by linarith only [ha2]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  -- `2a`, exact
  have fn : Fin32 (a + a) := add_fin fa fa (by
    rw [abs_of_pos (by linarith only [hA0])]; linarith only [ha2, T])
  have vn : val (a + a) = 2 * A := by
    rw [add_val fn, show A + A = 2 * A by ring]
    exact roundAt_of_onGrid (onGrid_two_mul32 (onGrid_val fa))
  -- `1 - a`
  have fd : Fin32 (d32 wOne32 - a) := sub_fin fo fa (by
    rw [vo, abs_of_pos hA1]; linarith only [hA0, T])
  have ed : |val (d32 wOne32 - a) - (1 - A)| ≤ 1 * vr * (1 - A) := by
    have h := rel32' (z := 1 - A) (by linarith only [ha2])
    rw [abs_of_pos (a := 1 - A) hA1] at h
    rw [sub_val fd, vo, one_mul]; exact h
  obtain ⟨hda, -⟩ := rel_bounds32 hA1.le hvr0 hvr (by norm_num) ed
  have hd0 : 0 < val (d32 wOne32 - a) := by linarith only [hda, hA1]
  -- the quotient
  have hdd : 1 / 2 ^ 23 ≤ val (d32 wOne32 - a) := by linarith only [hda, ha2]
  have fu : Fin32 (a2AtU a) := div_fin32 fn fd hd0.ne' (by
    rw [vn, abs_div, abs_of_pos (by linarith only [hA0]), abs_of_pos hd0, div_le_iff₀ hd0]
    have h2 : 2 ^ (127 : ℤ) * (1 / 2 ^ 23) ≤ 2 ^ (127 : ℤ) * val (d32 wOne32 - a) :=
      mul_le_mul_of_nonneg_left hdd (by positivity)
    have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) * (1 / 2 ^ 23) := by norm_num
    linarith only [h2, this, ha2])
  have hU0 : 0 < 2 * A / (1 - A) := div_pos (by linarith only [hA0]) hA1
  have eq0 := div_step32 (p := 2 * A) (P := 2 * A) (k1 := 0) (k2 := 1) (k' := 1 + 1 / 2 ^ 14)
    (by linarith only [hA0]) hA1 hvr0 hvr le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp) ed
  obtain ⟨hqa, -⟩ := rel_bounds32 hU0.le hvr0 hvr (by norm_num) eq0
  set U := 2 * A / (1 - A) with hUd
  have hU11 : 1 / 2 ^ 11 ≤ U := by
    rw [hUd, le_div_iff₀ hA1]; nlinarith only [ha1, hA1, hA0]
  have hU23 : U ≤ 2 ^ 23 := by
    rw [hUd, div_le_iff₀ hA1]; linarith only [ha2]
  have eu : |val (a2AtU a) - U| ≤ (2 + 1 / 2 ^ 13) * vr * U := by
    unfold a2AtU
    rw [div_val32 fd fu, vn]
    refine rn_step32 hU0.le hvr0 hvr (by norm_num) (by norm_num) eq0 (rel32 ?_)
    rw [abs_of_pos (by linarith only [hqa, hU0])]
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 11 / 2 := by norm_num
    linarith only [hqa, hU11, this]
  -- the logarithm
  have hδ : (2 + 1 / 2 ^ 13) * vr ≤ 1 / 4 := by rw [vr_eq]; norm_num
  have hδ0 : 0 ≤ (2 + 1 / 2 ^ 13) * vr := mul_nonneg (by norm_num) hvr0
  have hlog := log_step32 hU0 hδ0 hδ eu
  have hG := frac_le_log hU0.le
  have hGc : (2 + U) / (2 + 2 * U) ≤ (2 + 1 / 2 ^ 11) / (2 + 1 / 2 ^ 10) := by
    rw [div_le_div_iff₀ (by linarith only [hU0]) (by norm_num)]
    nlinarith only [hU11]
  have hL0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU0])
  have hc : (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) *
      ((2 + 1 / 2 ^ 11) / (2 + 1 / 2 ^ 10)) ≤ (2 - 1 / 2 ^ 12) * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  have hB : (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) * (U / (1 + U)) ≤
      (2 - 1 / 2 ^ 12) * (1 / 2 ^ 24) * Real.log (1 + U) := by
    have h0 : 0 ≤ (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) :=
      mul_nonneg hδ0 (by linarith only [hδ0])
    calc _ ≤ (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) *
          ((2 + U) / (2 + 2 * U) * Real.log (1 + U)) := mul_le_mul_of_nonneg_left hG h0
      _ ≤ (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) *
          ((2 + 1 / 2 ^ 11) / (2 + 1 / 2 ^ 10) * Real.log (1 + U)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGc hL0) h0
      _ = (2 + 1 / 2 ^ 13) * vr * (1 + 2 * ((2 + 1 / 2 ^ 13) * vr)) *
          ((2 + 1 / 2 ^ 11) / (2 + 1 / 2 ^ 10)) * Real.log (1 + U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hL0
  have hart : 2 * Real.artanh A = Real.log (1 + U) := by
    have e : 1 + 2 * A / (1 - A) = (1 + A) / (1 - A) := by field_simp; ring
    rw [Real.artanh_eq_half_log ⟨by linarith only [hA0], by linarith only [hA1]⟩, hUd, e]
    ring
  rw [hart]
  obtain ⟨hua, hub⟩ := abs_le.1 eu
  have hδU : (2 + 1 / 2 ^ 13) * vr * U ≤ 1 / 4 * U := mul_le_mul_of_nonneg_right hδ hU0.le
  have hδU2 : (2 + 1 / 2 ^ 13) * vr * U ≤ 1 / 2 ^ 21 * U :=
    mul_le_mul_of_nonneg_right (by rw [vr_eq]; norm_num) hU0.le
  refine ⟨fu, ?_, ?_, hlog.trans hB⟩
  · linarith only [hua, hδU, hU11]
  · have : 1 / 2 ^ 21 * U ≤ 1 / 2 ^ 21 * 2 ^ 23 := mul_le_mul_of_nonneg_left hU23 (by norm_num)
    linarith only [hub, hδU2, hU23, this]

end Mathri.Asinh
