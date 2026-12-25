/-
The kernel `y/(√(1 + y) + 1)` of the binary64 `sqrt1pm1` within `4u` relatively in round-to-nearest,
`u = 2^-53` (`sq_ker`): the square root halves the error of `1 + y`, in all `3.6u`.
-/
module

public import Mathri.Special.Exprel.F64.Err
public import Mathri.Special.Exprel.Real
import Mathri.F64.EFT
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `sqrt1pm1` -/

/-- A binary64 above `-1` is `2^-53` above it at least. -/
theorem gap_m1_64 {x : ℝ} (hg : OnGrid x) (h : -1 < x) : 1 / 2 ^ 53 ≤ 1 + x := by
  by_cases h2 : x ≤ -(1 / 2)
  · obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
      rw [abs_of_neg (by linarith only [h2])]; norm_num; linarith only [h2])
    have e : 1 + x = ((2 ^ 53 + n : ℤ) : ℝ) * (1 / 2 ^ 53) := by rw [hn]; push_cast; norm_num; ring
    have hp : (0 : ℤ) < 2 ^ 53 + n := by
      have : 0 < 1 + x := by linarith only [h]
      rw [e] at this; exact_mod_cast pos_of_mul_pos_left this (by positivity)
    have h1 : (1 : ℝ) ≤ ((2 ^ 53 + n : ℤ) : ℝ) := by exact_mod_cast hp
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this]
  · push Not at h2; norm_num; linarith only [h2]

/-- `y/(√(1 + y) + 1)`. -/
def sqK (y : Binary64) : Binary64 :=
  y / (ExecFloat.Binary.sqrt (f64w 0x3ff0000000000000 + y) + f64w 0x3ff0000000000000)

theorem sq_ker {y : Binary64} (hy : Fin64 y) (h1 : -1 ≤ val y) (h0 : 1 / 2 ^ 61 ≤ |val y|)
    (h2 : val y ≤ 2 ^ 200) :
    Fin64 (sqK y) ∧ |val (sqK y) - sqrt1pm1 (val y)| ≤ 4 / 2 ^ 53 * |sqrt1pm1 (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  have a0 : 0 ≤ 1 + val y := by linarith only [h1]
  have ahi : 1 + val y ≤ 2 ^ 201 := by
    have e : (1 : ℝ) + 2 ^ 200 ≤ 2 ^ 201 := by norm_num
    linarith only [h2, e]
  have wf : Fin64 (f64w 0x3ff0000000000000 + y) := add_fin o1 hy (by
    rw [o2, two_1023, abs_of_nonneg a0]; exact ahi.trans (by norm_num))
  have wv := add_val wf
  rw [o2] at wv
  set w := f64w 0x3ff0000000000000 + y
  set a := 1 + val y with had
  set s := Real.sqrt a with hsd
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s * s = a := Real.mul_self_sqrt a0
  have shi : s ≤ 2 ^ 101 := by
    rw [hsd, show (2 : ℝ) ^ 101 = Real.sqrt (2 ^ 101 * 2 ^ 101) from
      (Real.sqrt_mul_self (by positivity)).symm]
    exact Real.sqrt_le_sqrt (ahi.trans (by norm_num))
  -- `T ≈ s` within `1.53u·s`
  have key : 0 ≤ val w ∧ |Model.roundAt fmt (Real.sqrt (val w)) - s| ≤ 153 / 100 / 2 ^ 53 * s := by
    rcases eq_or_lt_of_le a0 with h | h
    · have z0 : Model.roundAt fmt (0 : ℝ) = 0 :=
        roundAt_of_onGrid ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
      have hw : val w = 0 := by rw [wv, ← h]; exact z0
      have hs : s = 0 := by rw [hsd, ← h, Real.sqrt_zero]
      rw [hw, hs, Real.sqrt_zero, z0]; norm_num
    · have hge := gap_m1_64 (onGrid_val hy) (by linarith only [h, had])
      have hr := round_rel (z := a) (by
        rw [abs_of_pos h]; exact (inv_pow_le' (by norm_num)).trans hge)
      rw [← wv, abs_of_pos h] at hr
      obtain ⟨r1, r2⟩ := abs_le.1 hr
      norm_num at r1 r2
      have w0 : 0 ≤ val w := by linarith only [r1, h]
      have sp : 0 < s := Real.sqrt_pos.2 h
      have t0 := Real.sqrt_nonneg (val w)
      have tt := Real.mul_self_sqrt w0
      have w1 : 99 / 100 * 99 / 100 * a ≤ val w := by linarith only [r1, h]
      set t := Real.sqrt (val w) with ht
      -- `t ≥ 0.99 s`
      have ts : 99 / 100 * s ≤ t := by
        have : Real.sqrt ((99 / 100 * s) * (99 / 100 * s)) ≤ t := by
          rw [ht]; refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) w1); rw [← ss]; ring
        rwa [Real.sqrt_mul_self (by positivity)] at this
      have m : |t - s| * s ≤ 51 / 100 / 2 ^ 53 * s * s := by
        have e : (t - s) * (t + s) = val w - a := by rw [← tt, ← ss]; ring
        have h3 : |t - s| * (t + s) = |val w - a| := by
          rw [← e, abs_mul, abs_of_nonneg (by linarith only [t0, sp] : 0 ≤ t + s)]
        have h4 : |t - s| * (199 / 100 * s) ≤ |t - s| * (t + s) :=
          mul_le_mul_of_nonneg_left (by linarith only [ts]) (abs_nonneg _)
        rw [h3] at h4
        have e2 : |t - s| * (199 / 100 * s) = 199 / 100 * (|t - s| * s) := by ring
        rw [e2] at h4
        rw [mul_assoc, ss]
        norm_num at hr ⊢; linarith only [h4, hr, h]
      have hts := le_of_mul_le_mul_right m sp
      -- `s ≥ 2^-27`
      have slo : 1 / 2 ^ 27 ≤ s := by
        rw [hsd, show (1 : ℝ) / 2 ^ 27 = Real.sqrt (1 / 2 ^ 27 * (1 / 2 ^ 27)) from
          (Real.sqrt_mul_self (by positivity)).symm]
        exact Real.sqrt_le_sqrt (le_trans (by norm_num) hge)
      have hrt := round_rel (z := t) (by
        rw [abs_of_nonneg t0]
        refine le_trans (inv_pow_le' (by norm_num : 28 ≤ 1000)) ?_
        norm_num at slo ⊢; linarith only [slo, ts])
      rw [abs_of_nonneg t0] at hrt
      refine ⟨w0, ?_⟩
      have h5 := abs_sub_le (Model.roundAt fmt t) t s
      have h6 := (abs_le.1 hts).2
      norm_num at hts hrt h6 ⊢; linarith only [h5, h6, hts, hrt, sp]
  obtain ⟨w0, kt⟩ := key
  have tf := sqrt_fin wf w0
  rw [← sqrt_val wf w0] at kt
  set T := ExecFloat.Binary.sqrt w
  obtain ⟨k1, k2⟩ := abs_le.1 kt
  norm_num at k1 k2
  have b1 : 1 / 2 ≤ val T + 1 := by linarith only [k1, s0]
  have b2 : val T + 1 ≤ 2 ^ 103 := by norm_num at shi ⊢; linarith only [k2, s0, shi]
  obtain ⟨df, dv⟩ := add_rel tf o1
    (by rw [o2, abs_of_pos (by linarith only [b1])]; exact le_trans (by norm_num) b1)
    (by rw [o2, abs_of_pos (by linarith only [b1])]; exact b2.trans (by norm_num))
  rw [o2, abs_of_pos (by linarith only [b1] : 0 < val T + 1)] at dv
  set D := T + f64w 0x3ff0000000000000
  obtain ⟨d1, d2⟩ := abs_le.1 dv
  norm_num at d1 d2
  have D0 : 1 / 4 ≤ val D := by linarith only [d1, b1]
  have D1 : val D ≤ 2 ^ 104 := by norm_num at b2 ⊢; linarith only [d2, b2]
  have Dp : 0 < val D := by linarith only [D0]
  have yabs : |val y| ≤ 2 ^ 200 := by
    rw [abs_le]; norm_num at h2 ⊢; constructor <;> linarith only [h1, h2]
  obtain ⟨qf, qv⟩ := div_rel hy df Dp.ne'
    (by rw [abs_div, abs_of_pos Dp, le_div_iff₀ Dp]
        have := mul_le_mul_of_nonneg_left D1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
        exact this.trans (le_trans (by norm_num) h0))
    (by rw [abs_div, abs_of_pos Dp, div_le_iff₀ Dp]
        have := mul_le_mul_of_nonneg_left D0 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
        exact yabs.trans (le_trans (by norm_num) this))
  refine ⟨qf, ?_⟩
  rw [sqrt1pm1_eq h1]
  -- `1/D` against `1/(s + 1)`: within `2.6u`
  have S0 : 0 < s + 1 := by linarith only [s0]
  have e1 : val y / val D - val y / (s + 1) = val y / (s + 1) * ((s + 1 - val D) / val D) := by
    field_simp
  have e2 : |(s + 1 - val D) / val D| ≤ 26 / 10 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos Dp, div_le_iff₀ Dp, abs_le]
    norm_num; constructor <;> linarith only [k1, k2, d1, d2, s0]
  set Q := val y / (s + 1)
  have e3 : |val y / val D - Q| ≤ 26 / 10 / 2 ^ 53 * |Q| := by
    rw [e1, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right e2 (abs_nonneg _)
  have h5 := abs_sub_le (val (sqK y)) (val y / val D) Q
  have h6 := abs_sub_abs_le_abs_sub (val y / val D) Q
  change |val (sqK y) - val y / val D| ≤ _ at qv
  have := abs_nonneg Q
  norm_num at qv e3 ⊢; linarith only [h5, h6, qv, e3, this]

end Mathri.Special.Exprel
