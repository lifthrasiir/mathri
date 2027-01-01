/-
The odd arms of `asinh` and `atanh` (`asinhOdd`, `atanhOdd`), and the halving of a value rounded in the mode
(`half`).
-/
module

public import Mathri.Asinh.F64.AnyMode.CrSpec
import Mathri.Asinh.F64.AnyMode.CrSeries
public import Mathri.Log.F64.CR.FastData
import Mathri.F64.ModeZiv
import Mathri.F64.ModeOut
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.CrAny

open Mathri Mathri.IR Mathri.F64 Mathri.Log Mathri.Asinh Mathri.Log.F64.CR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The odd arms -/

private theorem odd_bounds {f : ℝ → ℝ} {x S : ℝ} (hx : |x| ≤ 1 / 2 ^ 8)
    (h : |f x - (x + x ^ 3 * S)| ≤ |x| ^ 3 / 2 ^ 52) (hS : |S| ≤ 1 / 2) :
    |x| / 2 ≤ |f x| ∧ |f x| ≤ 2 * |x| := by
  have ax := abs_nonneg x
  have X : |x| ^ 3 ≤ |x| / 2 ^ 16 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ax hx 2) ax
    rw [← pow_succ'] at this
    exact this.trans_eq (by ring)
  have m : |x ^ 3 * S| ≤ |x| ^ 3 * (1 / 2) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hS (pow_nonneg ax 3)
  have a := abs_sub_abs_le_abs_sub (f x) (x + x ^ 3 * S)
  have b := abs_sub_abs_le_abs_sub (x + x ^ 3 * S) (f x)
  rw [abs_sub_comm] at b
  have c := abs_add_le x (x ^ 3 * S)
  have d := abs_sub_abs_le_abs_sub x (-(x ^ 3 * S))
  rw [abs_neg, sub_neg_eq_add] at d
  exact ⟨by linarith only [b, d, h, m, X, ax], by linarith only [a, c, h, m, X, ax]⟩

/-- `S = q0 + z(q1 + z(q2 + z q3))` is small for `z ≤ 2^-16`. -/
private theorem poly_small {q0 q1 q2 q3 x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) (h0 : |q0| ≤ 17 / 50)
    (h1 : |q1| ≤ 1 / 4) (h2 : |q2| ≤ 1 / 4) (h3 : |q3| ≤ 1 / 4) :
    |q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))| ≤ 1 / 2 := by
  have z : |x ^ 2| ≤ 1 / 2 ^ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
  have st : ∀ {c t : ℝ}, |c| ≤ 1 / 4 → |t| ≤ 1 / 2 → |c + x ^ 2 * t| ≤ 1 / 4 + 1 / 2 ^ 17 := by
    intro c t hc ht
    have a := abs_add_le c (x ^ 2 * t)
    rw [abs_mul] at a
    have b := mul_le_mul z ht (abs_nonneg _) (by norm_num)
    linarith only [a, b, hc]
  have a := st h2 (h3.trans (by norm_num))
  have b := st h1 (a.trans (by norm_num))
  have c := abs_add_le q0 (x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3)))
  rw [abs_mul] at c
  have d := mul_le_mul z (b.trans (show (1 : ℝ) / 4 + 1 / 2 ^ 17 ≤ 1 / 2 by norm_num))
    (abs_nonneg _) (by norm_num)
  linarith only [c, d, h0]

private theorem oddOK {C : CraPoly} {f : ℝ → ℝ} (q0 q1 q2 q3 : ℚ) (d0 : decodes C.c0 q0 = true)
    (d1 : decodes C.c1 q1 = true) (d2 : decodes C.c2 q2 = true) (d3 : decodes C.c3 q3 = true)
    (b0 : |(q0 : ℝ)| ≤ 17 / 50) (b1 : |(q1 : ℝ)| ≤ 1 / 4) (b2 : |(q2 : ℝ)| ≤ 1 / 4)
    (b3 : |(q3 : ℝ)| ≤ 1 / 4)
    (h : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 →
      |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52) :
    OddOK C f where
  con := ⟨q0, q1, q2, q3, d0, d1, d2, d3, b0, b1, b2, b3, h⟩
  lo x hx := (odd_bounds hx (h x hx) (poly_small hx b0 b1 b2 b3)).1
  hi x hx := (odd_bounds hx (h x hx) (poly_small hx b0 b1 b2 b3)).2

/-- The exact polynomial against the one with the rounded constants. -/
private theorem near_poly {f : ℝ → ℝ} {x c0 c1 c2 c3 q0 q1 q2 q3 : ℝ} (hx : |x| ≤ 1 / 2 ^ 8)
    (hf : |f x - (x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))))| ≤
      |x| ^ 3 / 2 ^ 60)
    (h0 : |c0 - q0| ≤ 1 / 2 ^ 54) (h1 : |c1 - q1| ≤ 1 / 2 ^ 50) (h2 : |c2 - q2| ≤ 1 / 2 ^ 50)
    (h3 : |c3 - q3| ≤ 1 / 2 ^ 50) :
    |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52 := by
  have z : |x ^ 2| ≤ 1 / 2 ^ 16 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
  have st : ∀ {d t : ℝ}, |d| ≤ 1 / 2 ^ 50 → |t| ≤ 1 / 2 ^ 49 → |d + x ^ 2 * t| ≤ 1 / 2 ^ 49 := by
    intro d t hd ht
    have a := abs_add_le d (x ^ 2 * t)
    rw [abs_mul] at a
    have b := mul_le_mul z ht (abs_nonneg _) (by norm_num)
    linarith only [a, b, hd]
  have a := st h2 (h3.trans (by norm_num))
  have b := st h1 a
  have e : |(c0 - q0) + x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3)))| ≤
      1 / 2 ^ 53 := by
    have c := abs_add_le (c0 - q0) (x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3))))
    rw [abs_mul] at c
    have d := mul_le_mul z b (abs_nonneg _) (by norm_num)
    linarith only [c, d, h0]
  have s := abs_sub_le (f x) (x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))))
    (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))
  have t : x + x ^ 3 * (c0 + x ^ 2 * (c1 + x ^ 2 * (c2 + x ^ 2 * c3))) -
      (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3)))) =
      x ^ 3 * ((c0 - q0) + x ^ 2 * ((c1 - q1) + x ^ 2 * ((c2 - q2) + x ^ 2 * (c3 - q3)))) := by
    ring
  rw [t, abs_mul, abs_pow] at s
  have m := mul_le_mul_of_nonneg_left e (pow_nonneg (abs_nonneg x) 3)
  linarith only [s, m, hf, pow_nonneg (abs_nonneg x) 3]

theorem asinhOdd : OddOK craAsinhP Real.arsinh := by
  refine oddOK (-6004799503160661 / 36028797018963968) (5404319552844595 / 72057594037927936)
    (-6433713753386423 / 144115188075855872) (8756999275442631 / 288230376151711744)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le])
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le]) fun x hx => ?_
  push_cast
  exact near_poly hx (arsinh_series hx) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le])

theorem atanhOdd : OddOK craAtanhP Real.artanh := by
  refine oddOK (6004799503160661 / 18014398509481984) (3602879701896397 / 18014398509481984)
    (2573485501354569 / 18014398509481984) (2001599834386887 / 18014398509481984)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le])
    (by push_cast; norm_num [abs_le]) (by push_cast; norm_num [abs_le]) fun x hx => ?_
  push_cast
  exact near_poly hx (artanh_series hx) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le])

/-- Halving a result rounded in the mode. -/
theorem half (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {r : Binary64}
    {Y : ℝ} (h : r = altNaN64 ∨ IsRound m Y r) (h1 : 1 / 2 ^ 9 ≤ |Y|) (h2 : |Y| ≤ 2 ^ 11) :
    ExecFloat.Binary.mul r (d64 wCraHalf) m = altNaN64 ∨
      IsRound m (Y / 2) (ExecFloat.Binary.mul r (d64 wCraHalf) m) := by
  rcases h with rfl | h
  · left
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  right
  obtain ⟨fw, ww⟩ := of_decodes (w := wCraHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at ww
  have g : OnGrid ((2 : ℝ) ^ 11) := by
    have := onGrid_of_int 1 11 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (11 : ℤ) = 2 ^ 11 by norm_num] at this
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt fmt a m ≤ Model.roundAt fmt b m :=
    fun h => Model.roundAt_mono fmt h m
  have rb : |Model.roundAt fmt Y m| ≤ 2 ^ 11 := by
    have a := abs_le.1 h2
    have lo := mono a.1
    have hi := mono a.2
    rw [roundAtM_of_onGrid m (onGrid_neg g)] at lo
    rw [roundAtM_of_onGrid m g] at hi
    exact abs_le.2 ⟨lo, hi⟩
  have mx : |Model.roundAt fmt Y m| ≤ maxR := by
    refine rb.trans ?_
    rw [maxR, posMax_eq]; norm_num
  unfold IsRound at h
  rw [ite_eq_left mx] at h
  obtain ⟨fr, vr, -⟩ := h
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 10 := by
    rw [show (1 : ℝ) / 2 ^ 10 = 2 ^ (-10 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e1 : ∀ z : ℝ, z * 2 ^ (-1 : ℤ) = z / 2 := fun z => by
    rw [zpow_neg_one, div_eq_mul_inv]
  have sc := roundAtM_mul_two_zpow m (v := Y) (-1)
    (small.trans (le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) h1))
    (small.trans (by
      rw [e1, abs_div, abs_two]
      linarith only [h1]))
  rw [e1, e1, ← vr] at sc
  have pr : val r * val (d64 wCraHalf) = val r / 2 := by rw [ww]; ring
  have rb2 : |val r / 2| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div, abs_two, vr]
    refine le_trans (show |Model.roundAt fmt Y m| / 2 ≤ 2 ^ 11 by
      linarith only [rb, abs_nonneg (Model.roundAt fmt Y m)]) ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fz, vz⟩ := mulM_spec m fr fw (by rw [pr]; exact rb2)
  rw [pr, ← sc] at vz
  have vz' : val (ExecFloat.Binary.mul r (d64 wCraHalf) m) = Model.roundAt fmt (Y / 2) m := by
    rw [vz]
    exact roundAtM_of_onGrid m (onGrid_roundAtM m _)
  refine isRound_mid fz vz' ?_ ?_
  · rw [abs_div, abs_two]
    have a : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 2 ^ 10 by norm_num] at a
    exact a.trans (by linarith only [h1])
  · rw [abs_div, abs_two]
    refine le_trans (show |Y| / 2 ≤ 2 ^ 11 by linarith only [h2, abs_nonneg Y]) ?_
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast _ _]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)

end Mathri.Asinh.CrAny
