/-
The logarithm of the fast paths (`Mathri.Lgamma.lnDD`): for a positive normal double-double
`a = a.1 + a.2`, within `2^-78·(1 + |log a|)` of `log a` (`lnDD_spec`).

`a.1 = m·2^e`, `R` from the top bits of `m` with `v = (m + a.2·2^-e)·R - 1` small, `W = wd.1` and
`Wl = wd.2` its double-double (`ln_red`), the series of `log (1 + W + Wl)` to `W^11` (`ln_ser`),
then `-log R` and `e·log 2`.
-/
module

public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.Lgamma.F64.CR.FastLnTab
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EndsZ
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- The value of a positive normal word. -/
private theorem val_fw_norm {e f : ℕ} (he : 1 ≤ e) (he' : e ≤ 2046) (hf : f < 2 ^ 52) :
    Fin64 (fw (e * 2 ^ 52 + f)) ∧
      val (fw (e * 2 ^ 52 + f)) = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  have hw : e * 2 ^ 52 + f < 0x7ff0000000000000 := by omega
  have fin : Fin64 (fw (e * 2 ^ 52 + f)) := fin_of_word hw
  refine ⟨fin, ?_⟩
  have ht : ExecFloat.Binary.toNatBits (fw (e * 2 ^ 52 + f)) = e * 2 ^ 52 + f :=
    bits_lt64 _ (by omega)
  have hmod : (e * 2 ^ 52 + f) % 2 ^ 63 = e * 2 ^ 52 + f := Nat.mod_eq_of_lt (by omega)
  have h := val_word fin (by rw [ht, hmod]; omega)
  rw [ht, hmod] at h
  have c : e * 2 ^ 52 + f < 2 ^ 63 := by omega
  rw [h]
  simp only [c, ↓reduceIte, one_mul]
  unfold wordAbs
  rw [show (e * 2 ^ 52 + f) % 2 ^ 52 = f by omega, show (e * 2 ^ 52 + f) / 2 ^ 52 = e by omega]

/-- The exponent and mantissa of a positive normal binary64. -/
private theorem pos_word {x : Binary64} (fx : Fin64 x) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    ∃ e f : ℕ, 1 ≤ e ∧ e ≤ 2046 ∧ f < 2 ^ 52 ∧ ExecFloat.Binary.toNatBits x = e * 2 ^ 52 + f ∧
      val x = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  have h0 : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) hx
  obtain ⟨-, hlt⟩ := word_pos fx h0
  set w := ExecFloat.Binary.toNatBits x with hw
  have hx' : x = fw w := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have h52 : 2 ^ 52 ≤ w := by
    by_contra h
    have hlt52 : w < 2 ^ 52 := not_le.1 h
    obtain ⟨-, v⟩ := val_sub_word hlt52
    rw [hx'] at hx
    change (2 : ℝ) ^ (-1022 : ℤ) ≤ val (ExecFloat.Binary.ofNatBits w : Binary64) at hx
    rw [v] at hx
    have h1 : (w : ℝ) < 2 ^ 52 := by exact_mod_cast hlt52
    have h2 := mul_lt_mul_of_pos_right h1 (two_zpow_pos (-1074))
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
    linarith only [hx, h2, h3]
  refine ⟨w / 2 ^ 52, w % 2 ^ 52, by omega, by omega, Nat.mod_lt _ (by norm_num), by omega, ?_⟩
  have := (val_fw_norm (e := w / 2 ^ 52) (f := w % 2 ^ 52) (by omega) (by omega)
    (Nat.mod_lt _ (by norm_num))).2
  rw [show w / 2 ^ 52 * 2 ^ 52 + w % 2 ^ 52 = w by omega, ← hx'] at this
  exact this

private theorem val_one : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  have h := val_fw_norm (e := 1023) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1023 * 2 ^ 52 + 0 = 0x3ff0000000000000 by norm_num] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  norm_num

private theorem val_half : Fin64 (fw 0x3fe0000000000000) ∧ val (fw 0x3fe0000000000000) = 1 / 2 := by
  have h := val_fw_norm (e := 1022) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1022 * 2 ^ 52 + 0 = 0x3fe0000000000000 by norm_num] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show ((1022 : ℕ) : ℤ) - 1075 = -(53 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  norm_num

/-- `-(x/2)`, exact but for the subnormal range. -/
private theorem neg_half {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1) :
    Fin64 (-(fw 0x3fe0000000000000 * x)) ∧
      |val (-(fw 0x3fe0000000000000 * x)) - -(val x / 2)| ≤ 1 / 2 ^ 1000 := by
  obtain ⟨fh, vh⟩ := val_half
  have hb : |val (fw 0x3fe0000000000000) * val x| ≤ 2 ^ 1000 := by
    rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    linarith only [hx, h]
  obtain ⟨fm, vm, em⟩ := op_mul fh fx hb
  refine ⟨neg_fin fm, ?_⟩
  rw [val_neg fm]
  have key : |val (fw 0x3fe0000000000000 * x) - val x / 2| ≤ 1 / 2 ^ 1000 := by
    by_cases hg : OnGrid (val x / 2)
    · rw [vm, vh, show (1 : ℝ) / 2 * val x = val x / 2 by ring, roundAt_of_onGrid hg, sub_self,
        abs_zero]
      positivity
    have hsm : |val x| < 2 ^ (-1021 : ℤ) := by
      by_contra h
      obtain ⟨m, e, hm, hm', he⟩ := onGrid_val fx
      refine hg ⟨m, e - 1, by rw [hm, zpow_sub_one₀ (by norm_num)]; ring, hm', ?_⟩
      rcases eq_or_lt_of_le he with rfl | he'
      · exfalso
        rw [hm, abs_mul, abs_of_pos (two_zpow_pos _)] at h
        have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
        rw [e2, not_lt] at h
        have := le_of_mul_le_mul_right h (two_zpow_pos _)
        rw [← Int.cast_abs] at this
        have : (2 : ℤ) ^ 53 ≤ |m| := by exact_mod_cast this
        omega
      · omega
    have h1 := round_err (val (fw 0x3fe0000000000000) * val x)
    rw [← vm, vh, u_val] at h1
    have eη : η = 1 / 2 ^ 1075 := by
      show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    have eP : (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 := by
      rw [show (-1021 : ℤ) = -((1021 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [eη] at h1
    rw [eP] at hsm
    have h2 : |1 / 2 * val x| = |val x| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [show (1 : ℝ) / 2 * val x = val x / 2 by ring] at h1
    rw [show |val x / 2| = |val x| / 2 by rw [abs_div, abs_two]] at h1
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1021 / 2) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsm.le (show (0 : ℝ) ≤ 2 by norm_num))
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    exact h1.trans (le_trans (add_le_add h4 le_rfl) h3)
  rw [show -val (fw 0x3fe0000000000000 * x) - -(val x / 2) =
    -(val (fw 0x3fe0000000000000 * x) - val x / 2) by ring, abs_neg]
  exact key

/-! ## The series -/

/-- `log (1 + W)` to `W^11`. -/
private theorem log_ser {W : ℝ} (hW : |W| ≤ 1 / 511) :
    |Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 +
      W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))| ≤ 1 / 2 ^ 107 := by
  have hW1 : |W| < 1 := hW.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := -W) (by rwa [abs_neg]) 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [show (1 : ℝ) - -W = 1 + W by ring, abs_neg] at h
  have e : |Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 +
      W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))| =
      |0 + (-W) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-W) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
        (-W) ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + (-W) ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) +
        (-W) ^ (4 + 1) / ((4 : ℕ) + 1 : ℝ) + (-W) ^ (5 + 1) / ((5 : ℕ) + 1 : ℝ) +
        (-W) ^ (6 + 1) / ((6 : ℕ) + 1 : ℝ) + (-W) ^ (7 + 1) / ((7 : ℕ) + 1 : ℝ) +
        (-W) ^ (8 + 1) / ((8 : ℕ) + 1 : ℝ) + (-W) ^ (9 + 1) / ((9 : ℕ) + 1 : ℝ) +
        (-W) ^ (10 + 1) / ((10 : ℕ) + 1 : ℝ) + Real.log (1 + W)| := by
    congr 1; push_cast; ring
  rw [e]
  refine h.trans ?_
  have h1 : |W| ^ (11 + 1) ≤ (1 / 511) ^ 12 := pow_le_pow_left₀ (abs_nonneg _) hW 12
  have h2 : (510 : ℝ) / 511 ≤ 1 - |W| := by linarith only [hW]
  refine (div_le_div₀ (by positivity) h1 (by norm_num) h2).trans (by norm_num)

/-- **The series** of `log (1 + W + Wl)` against the parts the program computes: `w21 + w22 = W²`,
`c ≈ w21·W`, `q ≈ Q(W)`, `r1 ≈ c·q - w22/2`, `r2 ≈ W·Wl`, `t ≈ r1 - r2`. -/
private theorem ln_ser_alg {W Wl w21 w22 c q Q r1 r2 t : ℝ} (hW : |W| ≤ 1 / 512 + 1 / 2 ^ 45)
    (hw2 : |W ^ 2 - (w21 + w22)| ≤ 1 / 2 ^ 280) (hw22 : |w22| ≤ 101 / 100 / 2 ^ 71)
    (hc : |c - w21 * W| ≤ 1 / 2 ^ 80 * (101 / 100))
    (hQ : |q - Q| ≤ 7 / 10 / 2 ^ 53) (hq : |q| ≤ 336 / 1000)
    (hr1 : |r1 - (c * q - w22 / 2)| ≤ 68 / 100 / 2 ^ 80)
    (hr2 : |r2 - W * Wl| ≤ 1 / 2 ^ 120) (ht : |t - (r1 - r2)| ≤ 34 / 100 / 2 ^ 80) :
    |(W + Wl) - w21 / 2 + t - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl)| ≤
      25 / 10 / 2 ^ 80 := by
  have e : (W + Wl) - w21 / 2 + t - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl) =
      (W ^ 2 - (w21 + w22)) / 2 + (t - (r1 - r2)) + (r1 - (c * q - w22 / 2)) -
        (r2 - W * Wl) + ((c - w21 * W) * q + W * (w21 - W ^ 2) * q + W ^ 3 * (q - Q)) := by ring
  rw [e]
  have h1 : |(W ^ 2 - (w21 + w22)) / 2| ≤ 1 / 2 ^ 280 := by
    rw [abs_div, abs_two]; linarith only [hw2, abs_nonneg (W ^ 2 - (w21 + w22))]
  have h2 : |(c - w21 * W) * q| ≤ 1 / 2 ^ 80 * (101 / 100) * (336 / 1000) := by
    rw [abs_mul]; exact mul_le_mul hc hq (abs_nonneg _) (by positivity)
  have hw : |w21 - W ^ 2| ≤ 101 / 100 / 2 ^ 71 + 1 / 2 ^ 280 := by
    have h := abs_add_le (-(W ^ 2 - (w21 + w22))) (-w22)
    rw [abs_neg, abs_neg, show -(W ^ 2 - (w21 + w22)) + -w22 = w21 - W ^ 2 by ring] at h
    linarith only [h, hw2, hw22]
  have h3 : |W * (w21 - W ^ 2) * q| ≤
      (1 / 512 + 1 / 2 ^ 45) * (101 / 100 / 2 ^ 71 + 1 / 2 ^ 280) * (336 / 1000) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hW hw (abs_nonneg _) (by positivity)) hq (abs_nonneg _)
      (by positivity)
  have h4 : |W ^ 3 * (q - Q)| ≤ (1 / 512 + 1 / 2 ^ 45) ^ 3 * (7 / 10 / 2 ^ 53) := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hW 3) hQ (abs_nonneg _) (by positivity)
  have n : (1 : ℝ) / 2 ^ 280 + 34 / 100 / 2 ^ 80 + 68 / 100 / 2 ^ 80 + 1 / 2 ^ 120 +
      (1 / 2 ^ 80 * (101 / 100) * (336 / 1000) +
        (1 / 512 + 1 / 2 ^ 45) * (101 / 100 / 2 ^ 71 + 1 / 2 ^ 280) * (336 / 1000) +
        (1 / 512 + 1 / 2 ^ 45) ^ 3 * (7 / 10 / 2 ^ 53)) ≤ 25 / 10 / 2 ^ 80 := by norm_num
  refine le_trans ?_ n
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sub _ _).trans (add_le_add ?_ hr2)
    refine (abs_add_le _ _).trans (add_le_add ?_ hr1)
    exact (abs_add_le _ _).trans (add_le_add h1 ht)
  · exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) h4)

/-- `log (1 + W + Wl)` to the order of the program. -/
private theorem ln_ser_log {W Wl : ℝ} (hW : |W| ≤ 1 / 512 + 1 / 2 ^ 45)
    (hWl : |Wl| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) {Q : ℝ}
    (hQ : Q = 1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 + W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 -
      W ^ 7 / 10 + W ^ 8 / 11) :
    |Real.log (1 + (W + Wl)) - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl)| ≤
      103 / 100 / 2 ^ 80 := by
  have hW511 : |W| ≤ 1 / 511 := hW.trans (by norm_num)
  have h1W : 0 < 1 + W := by
    have := neg_abs_le W; linarith only [this, hW511]
  have hsum : 0 < 1 + (W + Wl) := by
    have h1 := neg_abs_le W
    have h2 := neg_abs_le Wl
    have h3 : (1 : ℝ) / 511 + 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) < 1 := by norm_num
    linarith only [h1, h2, h3, hW511, hWl]
  set z := Wl / (1 + W) with hz
  have hlog : Real.log (1 + (W + Wl)) = Real.log (1 + W) + Real.log (1 + z) := by
    have e : 1 + (W + Wl) = (1 + W) * (1 + z) := by rw [hz]; field_simp; ring
    have h1z : 0 < 1 + z := by
      rw [e] at hsum; exact pos_of_mul_pos_right hsum h1W.le
    rw [e, Real.log_mul h1W.ne' h1z.ne']
  have hzb : |z| ≤ 1 / 2 ^ 61 := by
    rw [hz, abs_div, abs_of_pos h1W, div_le_iff₀ h1W]
    have h1 := neg_abs_le W
    have h2 : (1 : ℝ) / 2 ^ 62 * (1 + 1 / 2 ^ 20) ≤ 1 / 2 ^ 61 * (1 - 1 / 511) := by norm_num
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) - 1 / 511 ≤ 1 + W by
      linarith only [h1, hW511]) (show (0 : ℝ) ≤ 1 / 2 ^ 61 by norm_num)
    linarith only [hWl, h2, h3]
  have hl2 : |Real.log (1 + z) - z| ≤ 1 / 2 ^ 121 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -z)
      (by rw [abs_neg]; exact hzb.trans_lt (by norm_num)) 1
    simp only [Finset.sum_range_one] at h
    rw [show (1 : ℝ) - -z = 1 + z by ring, abs_neg] at h
    have e : Real.log (1 + z) - z = (-z) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + Real.log (1 + z) := by
      push_cast; ring
    rw [e]
    refine h.trans ?_
    have h1 : |z| ^ (1 + 1) ≤ (1 / 2 ^ 61) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzb 2
    have h2 : (1 : ℝ) / 2 ≤ 1 - |z| := by
      have : (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 := by norm_num
      linarith only [hzb, this]
    exact (div_le_div₀ (by positivity) h1 (by norm_num) h2).trans (by norm_num)
  have hzW : |z - (Wl - W * Wl)| ≤ 101 / 100 / 2 ^ 80 := by
    have e : z - (Wl - W * Wl) = W ^ 2 * Wl / (1 + W) := by rw [hz]; field_simp; ring
    rw [e, abs_div, abs_of_pos h1W, div_le_iff₀ h1W, abs_mul, abs_pow]
    have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hW 2) hWl (abs_nonneg _)
      (by positivity)
    have h2 := neg_abs_le W
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) - 1 / 511 ≤ 1 + W by
      linarith only [h2, hW511]) (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 80 by positivity)
    have h4 : (1 / 512 + 1 / 2 ^ 45 : ℝ) ^ 2 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) ≤
        101 / 100 / 2 ^ 80 * (1 - 1 / 511) := by norm_num
    exact h1.trans (h4.trans h3)
  have hs := log_ser hW511
  rw [← hQ] at hs
  have e : Real.log (1 + (W + Wl)) - ((W - W ^ 2 / 2 + W ^ 3 * Q) + Wl - W * Wl) =
      (Real.log (1 + W) - (W - W ^ 2 / 2 + W ^ 3 * Q)) + (Real.log (1 + z) - z) +
        (z - (Wl - W * Wl)) := by rw [hlog]; ring
  rw [e]
  have n : (1 : ℝ) / 2 ^ 107 + 1 / 2 ^ 121 + 101 / 100 / 2 ^ 80 ≤ 103 / 100 / 2 ^ 80 := by
    norm_num
  refine le_trans ?_ n
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs hl2)) hzW)

/-! ## The polynomial `Q` and the sums -/

/-- `Q(W)` as the program computes it. -/
private theorem ln_q (nf : Bool) {W : Binary64} (fW : Fin64 W)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 45) :
    let q := hornD nf W ((List.range 9).map fun k => fw (fc.getD (26 + k) 0))
    Fin64 q ∧ |val q| ≤ 336 / 1000 ∧ |val q - (1 / 3 - val W / 4 + val W ^ 2 / 5 -
      val W ^ 3 / 6 + val W ^ 4 / 7 - val W ^ 5 / 8 + val W ^ 6 / 9 - val W ^ 7 / 10 +
      val W ^ 8 / 11)| ≤ 7 / 10 / 2 ^ 53 := by
  intro q
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := lnConsts_spec
  set c : ℕ → ℝ := fun k => val (fw (fc.getD (26 + k) 0)) with hcd
  have h0 := hc 0 (by norm_num)
  set rest := (List.range 8).map fun k => fc.getD (27 + k) 0 with hrest
  have eq : q = pdMA nf (hornD nf W (rest.map fw)) W (fw (fc.getD 26 0)) := rfl
  set Z : ℝ := 1 / 512 + 1 / 2 ^ 45 with hZ
  have hB : WordsLe rest (List.replicate 8 (334 / 1000)) := by
    have k : ∀ k < 8, Fin64 (fw (fc.getD (27 + k) 0)) ∧
        |val (fw (fc.getD (27 + k) 0))| ≤ 334 / 1000 := by
      intro k hk
      have := hc (k + 1) (by omega)
      rw [show 26 + (k + 1) = 27 + k by omega] at this
      exact ⟨this.1, this.2.2⟩
    unfold WordsLe
    rw [hrest]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.replicate]
    exact .cons (k 0 (by norm_num)) (.cons (k 1 (by norm_num)) (.cons (k 2 (by norm_num))
      (.cons (k 3 (by norm_num)) (.cons (k 4 (by norm_num)) (.cons (k 5 (by norm_num))
      (.cons (k 6 (by norm_num)) (.cons (k 7 (by norm_num)) .nil)))))))
  have hS : (List.replicate 8 (334 / 1000 : ℝ)).sum ≤ 2 ^ 60 := by
    rw [List.sum_replicate]; norm_num
  obtain ⟨fh, eh⟩ := hornD_spec nf fW (Z := Z) hW (by rw [hZ]; norm_num) hB hS
    (by rw [hrest]; simp)
  set h := hornD nf W (rest.map fw)
  set P := rv (val W) (rest.map fun w => val (fw w))
  have hsum : hornSum Z (List.replicate 8 (334 / 1000)) ≤ 3347 / 10000 := by
    rw [hZ]; norm_num [hornSum, List.replicate]
  have hw : hornW Z (List.replicate 8 (334 / 1000)) ≤ 1 := by
    rw [hZ]; norm_num [hornW, hornSum, List.replicate]
  have hP : |P| ≤ 3347 / 10000 := by
    refine le_trans ?_ hsum
    exact rv_le hW hB
  have eh' : |val h - P| ≤ 1 / 2 ^ 50 := by
    refine eh.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    have h2 : (rest.length : ℝ) = 8 := by rw [hrest]; simp
    have h3 : (1 : ℝ) / 2 ^ 51 * 1 + 8 / 2 ^ 990 ≤ 1 / 2 ^ 50 := by norm_num
    rw [h2]; linarith only [h1, h3]
  have hhb : |val h| ≤ 3348 / 10000 := by
    have h1 := abs_le_of_sub eh'
    have h2 : (1 : ℝ) / 2 ^ 50 + 3347 / 10000 ≤ 3348 / 10000 := by norm_num
    linarith only [h1, h2, hP]
  have hhW : |val h * val W| ≤ 3348 / 10000 * Z := by
    rw [abs_mul]; exact mul_le_mul hhb hW (abs_nonneg _) (by norm_num)
  have hc0 := h0.2.2
  have big : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 900 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  have hZ1 : (3348 : ℝ) / 10000 * Z ≤ 1 := by rw [hZ]; norm_num
  obtain ⟨fq, eq'⟩ := op_ma' nf fh fW h0.1 (big _ (hhW.trans hZ1))
    (big _ (hc0.trans (by norm_num)))
  change Fin64 (pdMA nf h W (fw (fc.getD 26 0))) at fq
  change |val (pdMA nf h W (fw (fc.getD 26 0))) - (val h * val W + c 0)| ≤
    1 / 2 ^ 53 * |val h * val W + c 0| + _ * |val h * val W| + _ at eq'
  change |c 0| ≤ _ at hc0
  rw [← eq] at fq eq'
  have hsumb : |val h * val W + c 0| ≤ 3347 / 10000 := by
    have h1 := abs_add_le (val h * val W) (c 0)
    have h2 : (3348 : ℝ) / 10000 * Z + 334 / 1000 ≤ 3347 / 10000 := by rw [hZ]; norm_num
    linarith only [h1, h2, hhW, hc0]
  have eq'' : |val q - (val h * val W + c 0)| ≤ 34 / 100 / 2 ^ 53 := by
    refine eq'.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hsumb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hhW
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) by positivity)
    have h3 : (1 : ℝ) / 2 ^ 53 * (3347 / 10000) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (3348 / 10000 * Z) + 1 / 2 ^ 998 ≤ 34 / 100 / 2 ^ 53 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, h3]
  refine ⟨fq, ?_, ?_⟩
  · have h1 := abs_le_of_sub eq''
    have h2 : (34 : ℝ) / 100 / 2 ^ 53 + 3347 / 10000 ≤ 336 / 1000 := by norm_num
    linarith only [h1, h2, hsumb]
  have hd : ∀ k < 9, |c k - (-1) ^ k / (k + 3)| ≤ 1 / 2 ^ 55 := fun k hk => (hc k hk).2.1
  have hPe : P = rv (val W) [c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8] := by
    simp only [P, hrest, hcd, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil]
  set x := val W with hx
  set Q := 1 / 3 - x / 4 + x ^ 2 / 5 - x ^ 3 / 6 + x ^ 4 / 7 - x ^ 5 / 8 + x ^ 6 / 9 -
    x ^ 7 / 10 + x ^ 8 / 11 with hQ
  have hcoef : |(c 0 + x * P) - Q| ≤ 26 / 100 / 2 ^ 53 := by
    set d : ℕ → ℝ := fun k => c k - (-1) ^ k / (k + 3) with hdd
    have db : ∀ k < 9, |d k| ≤ 1 / 2 ^ 55 := hd
    have e : (c 0 + x * P) - Q = rv x [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8] := by
      rw [hPe, hQ]; simp only [rv, hdd]; push_cast; ring
    have wl : ∀ (l : List ℝ), (∀ y ∈ l, |y| ≤ 1 / 2 ^ 55) →
        |rv x l| ≤ 1 / 2 ^ 55 * (1 / (1 - Z)) := by
      intro l hl
      have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
      have hZ1' : 0 < 1 - Z := by rw [hZ]; norm_num
      induction l with
      | nil => simp only [rv, abs_zero]; positivity
      | cons y ys ih =>
        have i := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        have hy := hl y (by simp)
        simp only [rv]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h1 := mul_le_mul hW i (abs_nonneg _) hZ0
        have h2 : 1 / 2 ^ 55 + Z * (1 / 2 ^ 55 * (1 / (1 - Z))) =
            1 / 2 ^ 55 * (1 / (1 - Z)) := by field_simp; ring
        linarith only [h1, h2, hy]
    rw [e]
    refine (wl _ ?_).trans (by rw [hZ]; norm_num)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact db _ (by norm_num)
  have e : val q - Q = (val q - (val h * x + c 0)) + x * (val h - P) + ((c 0 + x * P) - Q) := by
    ring
  rw [e]
  have h1 : |x * (val h - P)| ≤ Z * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul hW eh' (abs_nonneg _) (by rw [hZ]; positivity)
  have n : (34 : ℝ) / 100 / 2 ^ 53 + Z * (1 / 2 ^ 50) + 26 / 100 / 2 ^ 53 ≤ 7 / 10 / 2 ^ 53 := by
    rw [hZ]; norm_num
  refine le_trans ?_ n
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add eq'' h1)) hcoef)

/-- **The series part** of `lnDD`: `s ≈ log (1 + W + Wl)`. -/
private theorem ln_sum (nf : Bool) {W Wl : Binary64} (fW : Fin64 W) (fWl : Fin64 Wl)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 46) (hWl : |val Wl| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) :
    let q := hornD nf W ((List.range 9).map fun k => fw (fc.getD (26 + k) 0))
    let w2 := (W * W, pdTP nf W W (W * W))
    let half : Binary64 := fw 0x3fe0000000000000
    let s1 := ddAddD (W, Wl) (-(half * w2.1))
    let s := ddAddD s1 (pdMA nf (w2.1 * W) q (-(half * w2.2)) - W * Wl)
    Fin64 s.1 ∧ Fin64 s.2 ∧ |val s.1 + val s.2 - Real.log (1 + (val W + val Wl))| ≤
      354 / 100 / 2 ^ 80 ∧ |val s.1| ≤ 1 / 499 ∧ |val s.2| ≤ 1 / 2 ^ 59 := by
  intro q w2 half s1 s
  have hW45 : |val W| ≤ 1 / 512 + 1 / 2 ^ 45 := hW.trans (by norm_num)
  obtain ⟨fq, hqb, hqe⟩ := ln_q nf fW hW45
  change Fin64 q at fq
  change |val q| ≤ _ at hqb
  change |val q - _| ≤ _ at hqe
  have W1 : |val W| ≤ 1 := hW45.trans (by norm_num)
  have big : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 900 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  have big1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  set x := val W with hx
  set Z : ℝ := 1 / 512 + 1 / 2 ^ 45 with hZ
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have hxx : |x * x| ≤ Z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hW45 hW45 (abs_nonneg _) Z0
  obtain ⟨f21, v21, e21⟩ := op_mul fW fW (hxx.trans (by
    rw [hZ]; exact le_trans (by norm_num) big1))
  set w21 := val (W * W) with hw21
  obtain ⟨-, f22, he22⟩ := op_tp nf fW fW (hW45.trans (by rw [hZ] at *; norm_num))
    (hW45.trans (by norm_num))
  set w22 := val (pdTP nf W W (W * W)) with hw22
  change |w22 - (x * x - w21)| ≤ _ at he22
  have e21' : |w21 - x * x| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000 :=
    e21.trans (add_le_add (mul_le_mul_of_nonneg_left hxx (by norm_num)) le_rfl)
  have w21b : |w21| ≤ Z ^ 2 * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_le_of_sub e21'
    have h2 : Z ^ 2 + (1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000) ≤ Z ^ 2 * (1 + 1 / 2 ^ 40) := by
      rw [hZ]; norm_num
    exact h1.trans ((add_le_add hxx le_rfl).trans h2)
  have w22b : |w22| ≤ 101 / 100 / 2 ^ 71 := by
    have h1 := abs_le_of_sub he22
    rw [abs_sub_comm (x * x)] at h1
    have h2 : (1 : ℝ) / 2 ^ 290 + (1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000) ≤ 101 / 100 / 2 ^ 71 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, e21']
  have hw2 : |x ^ 2 - (w21 + w22)| ≤ 1 / 2 ^ 280 := by
    have e : x ^ 2 - (w21 + w22) = -(w22 - (x * x - w21)) := by ring
    rw [e, abs_neg]; exact he22.trans (by norm_num)
  have w211 : |w21| ≤ 1 := w21b.trans (by rw [hZ]; norm_num)
  have w221 : |w22| ≤ 1 := w22b.trans (by norm_num)
  obtain ⟨fb, hb⟩ := neg_half f21 w211
  obtain ⟨fh2, hh2⟩ := neg_half f22 w221
  set b := -(half * (W * W)) with hbd
  change Fin64 b at fb
  change |val b - -(w21 / 2)| ≤ _ at hb
  set h2 := -(half * pdTP nf W W (W * W)) with hh2d
  change Fin64 h2 at fh2
  change |val h2 - -(w22 / 2)| ≤ _ at hh2
  -- `c`
  have hw21x : |w21 * x| ≤ Z ^ 3 * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul]
    have := mul_le_mul w21b hW45 (abs_nonneg _) (by positivity)
    exact this.trans (le_of_eq (by ring))
  obtain ⟨fc', -, ec⟩ := op_mul f21 fW (hw21x.trans (le_trans (by rw [hZ]; norm_num) big1))
  set c := val (W * W * W) with hcd
  change |c - w21 * x| ≤ _ at ec
  have ec' : |c - w21 * x| ≤ 1 / 2 ^ 80 * (101 / 100) := by
    refine ec.trans ((add_le_add (mul_le_mul_of_nonneg_left hw21x (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have cb : |c| ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) := by
    have h1 := abs_le_of_sub ec
    have h2' := mul_le_mul_of_nonneg_left hw21x (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : 1 / 2 ^ 53 * (Z ^ 3 * (1 + 1 / 2 ^ 40)) + 1 / 2 ^ 1000 +
        Z ^ 3 * (1 + 1 / 2 ^ 40) ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) := by rw [hZ]; norm_num
    linarith only [h1, h2', h3, hw21x]
  have hcq : |c * val q| ≤ Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) := by
    rw [abs_mul]; exact mul_le_mul cb hqb (abs_nonneg _) (by positivity)
  have h2b : |val h2| ≤ 102 / 100 / 2 ^ 72 := by
    have h1 := abs_le_of_sub hh2
    rw [abs_neg, abs_div, abs_two] at h1
    have h3 : (1 : ℝ) / 2 ^ 1000 + 101 / 100 / 2 ^ 71 / 2 ≤ 102 / 100 / 2 ^ 72 := by norm_num
    linarith only [h1, h3, w22b]
  obtain ⟨fr1, er1⟩ := op_ma' nf fc' fq fh2
    (hcq.trans (big _ (by rw [hZ]; norm_num))) (h2b.trans (big _ (by norm_num)))
  set r1 := val (pdMA nf (W * W * W) q h2) with hr1d
  change |r1 - (c * val q + val h2)| ≤
    1 / 2 ^ 53 * |c * val q + val h2| + _ * |c * val q| + _ at er1
  have hsum1 : |c * val q + val h2| ≤
      Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) + 102 / 100 / 2 ^ 72 :=
    (abs_add_le _ _).trans (add_le_add hcq h2b)
  have er1' : |r1 - (c * val q + val h2)| ≤ 678 / 1000 / 2 ^ 80 := by
    refine er1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hsum1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 := mul_le_mul_of_nonneg_left hcq
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) by positivity)
    have n : 1 / 2 ^ 53 * (Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) + 102 / 100 / 2 ^ 72) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000)) +
        1 / 2 ^ 998 ≤ 678 / 1000 / 2 ^ 80 := by rw [hZ]; norm_num
    linarith only [h1, h3, n]
  have hr1 : |r1 - (c * val q - w22 / 2)| ≤ 68 / 100 / 2 ^ 80 := by
    have h1 := abs_sub_le r1 (c * val q + val h2) (c * val q - w22 / 2)
    rw [show c * val q + val h2 - (c * val q - w22 / 2) = val h2 - -(w22 / 2) by ring] at h1
    have n : (678 : ℝ) / 1000 / 2 ^ 80 + 1 / 2 ^ 1000 ≤ 68 / 100 / 2 ^ 80 := by norm_num
    linarith only [h1, er1', hh2, n]
  have r1b : |r1| ≤ 337 / 1000 * Z ^ 3 := by
    have h1 := abs_le_of_sub er1'
    have n : (678 : ℝ) / 1000 / 2 ^ 80 +
        (Z ^ 3 * (1 + 1 / 2 ^ 30) * (336 / 1000) + 102 / 100 / 2 ^ 72) ≤ 337 / 1000 * Z ^ 3 := by
      rw [hZ]; norm_num
    linarith only [h1, hsum1, n]
  -- `r2`
  set y := val Wl with hy
  have hxy : |x * y| ≤ Z * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) := by
    rw [abs_mul]; exact mul_le_mul hW45 hWl (abs_nonneg _) Z0
  obtain ⟨fr2, -, er2⟩ := op_mul fW fWl (hxy.trans (le_trans (by rw [hZ]; norm_num) big1))
  set r2 := val (W * Wl) with hr2d
  have hr2 : |r2 - x * y| ≤ 1 / 2 ^ 120 := by
    refine er2.trans ((add_le_add (mul_le_mul_of_nonneg_left hxy (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have r2b : |r2| ≤ 1 / 2 ^ 70 := by
    have h1 := abs_le_of_sub hr2
    have n : (1 : ℝ) / 2 ^ 120 + Z * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) ≤ 1 / 2 ^ 70 := by
      rw [hZ]; norm_num
    linarith only [h1, hxy, n]
  have h12 : |r1 - r2| ≤ 338 / 1000 * Z ^ 3 := by
    have h1 := abs_sub r1 r2
    have n : 337 / 1000 * Z ^ 3 + 1 / 2 ^ 70 ≤ 338 / 1000 * Z ^ 3 := by rw [hZ]; norm_num
    linarith only [h1, r1b, r2b, n]
  obtain ⟨ft, -, et⟩ := op_sub fr1 fr2 (h12.trans (le_trans (by rw [hZ]; norm_num) big1))
  set t := pdMA nf (W * W * W) q h2 - W * Wl with htd
  have ht : |val t - (r1 - r2)| ≤ 34 / 100 / 2 ^ 80 := by
    refine et.trans ((add_le_add (mul_le_mul_of_nonneg_left h12 (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have tb : |val t| ≤ 1 / 2 ^ 27 := by
    have h1 := abs_le_of_sub ht
    have n : (34 : ℝ) / 100 / 2 ^ 80 + 338 / 1000 * Z ^ 3 ≤ 1 / 2 ^ 27 := by rw [hZ]; norm_num
    linarith only [h1, h12, n]
  -- the two sums
  have bb : |val b| ≤ 1 / 2 ^ 18 := by
    have h1 := abs_le_of_sub hb
    rw [abs_neg, abs_div, abs_two] at h1
    have n : (1 : ℝ) / 2 ^ 1000 + Z ^ 2 * (1 + 1 / 2 ^ 40) / 2 ≤ 1 / 2 ^ 18 := by
      rw [hZ]; norm_num
    linarith only [h1, w21b, n]
  have h400 : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 400 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  obtain ⟨g1, g2, gerr, glo, ghi⟩ := ddAddD_spec (a := (W, Wl)) (b := b)
    (A := 1 / 512 + 1 / 2 ^ 46) (α := 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) (B := 1 / 2 ^ 18)
    fW fWl fb hW hWl bb (h400 _ (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
  change Fin64 s1.1 at g1
  change Fin64 s1.2 at g2
  change |val s1.1 + val s1.2 - (x + y + val b)| ≤ _ at gerr
  change |val s1.2| ≤ _ at glo
  change |val s1.1 - (x + val b)| ≤ _ at ghi
  have s1e : |val s1.1 + val s1.2 - (x + y + val b)| ≤ 1 / 2 ^ 108 :=
    gerr.trans (by norm_num)
  have s1lo : |val s1.2| ≤ 1 / 2 ^ 59 := glo.trans (by norm_num)
  have s1hi : |val s1.1| ≤ 1 / 500 := by
    have h1 := abs_le_of_sub ghi
    have h3 := abs_add_le x (val b)
    have n : (1 : ℝ) / 2 ^ 50 * (1 / 512 + 1 / 2 ^ 46 + 1 / 2 ^ 18) +
        2 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 20)) + 1 / 2 ^ 280 + (1 / 512 + 1 / 2 ^ 46 + 1 / 2 ^ 18) ≤
        1 / 500 := by norm_num
    linarith only [h1, h3, hW, bb, n]
  obtain ⟨k1, k2, kerr, klo, khi⟩ := ddAddD_spec (a := s1) (b := t)
    (A := 1 / 500) (α := 1 / 2 ^ 59) (B := 1 / 2 ^ 27) g1 g2 ft s1hi s1lo tb
    (h400 _ (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
  change Fin64 s.1 at k1
  change Fin64 s.2 at k2
  change |val s.1 + val s.2 - (val s1.1 + val s1.2 + val t)| ≤ _ at kerr
  change |val s.2| ≤ _ at klo
  change |val s.1 - (val s1.1 + val t)| ≤ _ at khi
  have se : |val s.1 + val s.2 - (val s1.1 + val s1.2 + val t)| ≤ 1 / 2 ^ 108 :=
    kerr.trans (by norm_num)
  refine ⟨k1, k2, ?_, ?_, klo.trans (by norm_num)⟩
  · have alg := ln_ser_alg (W := x) (Wl := y) (w21 := w21) (w22 := w22) (c := c) (q := val q)
      (r1 := r1) (r2 := r2) (t := val t) hW45 hw2 w22b ec' hqe hqb hr1 hr2 ht
    have lg := ln_ser_log hW45 hWl rfl
    set T := (x - x ^ 2 / 2 + x ^ 3 * (1 / 3 - x / 4 + x ^ 2 / 5 - x ^ 3 / 6 + x ^ 4 / 7 -
      x ^ 5 / 8 + x ^ 6 / 9 - x ^ 7 / 10 + x ^ 8 / 11)) + y - x * y
    have h1 := abs_sub_le (val s.1 + val s.2) (val s1.1 + val s1.2 + val t)
      (x + y - w21 / 2 + val t)
    have h3 : |val s1.1 + val s1.2 + val t - (x + y - w21 / 2 + val t)| ≤
        1 / 2 ^ 108 + 1 / 2 ^ 1000 := by
      have e : val s1.1 + val s1.2 + val t - (x + y - w21 / 2 + val t) =
          (val s1.1 + val s1.2 - (x + y + val b)) + (val b - -(w21 / 2)) := by ring
      rw [e]; exact (abs_add_le _ _).trans (add_le_add s1e hb)
    have h4 := abs_sub_le (val s.1 + val s.2) (x + y - w21 / 2 + val t)
      (Real.log (1 + (x + y)))
    have h5 := abs_sub_le (x + y - w21 / 2 + val t) T (Real.log (1 + (x + y)))
    rw [abs_sub_comm T] at h5
    have n : (1 : ℝ) / 2 ^ 108 + (1 / 2 ^ 108 + 1 / 2 ^ 1000) + 25 / 10 / 2 ^ 80 +
        103 / 100 / 2 ^ 80 ≤ 354 / 100 / 2 ^ 80 := by norm_num
    linarith only [h1, se, h3, h4, h5, alg, lg, n]
  · have h1 := abs_le_of_sub khi
    have h3 := abs_add_le (val s1.1) (val t)
    have n : (1 : ℝ) / 2 ^ 50 * (1 / 500 + 1 / 2 ^ 27) + 2 * (1 / 2 ^ 59) + 1 / 2 ^ 280 +
        (1 / 500 + 1 / 2 ^ 27) ≤ 1 / 499 := by norm_num
    linarith only [h1, h3, s1hi, tb, n]

/-! ## The kernel -/

private theorem big_ge (x : ℝ) (h : x ≤ 2 ^ 20) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **The reduction**: `p = RN(m·R)`, `wd = W + Wl` the double-double of `m·R - 1 + ml·R`,
within `3·2^-100` of `v = (m + a2)·R - 1`. -/
private theorem ln_red (nf : Bool) {m R ml : Binary64} {a2 : ℝ} {i : ℕ} (fm : Fin64 m)
    (fR : Fin64 R) (fml : Fin64 ml) (hm1 : 1 + i / 256 ≤ val m)
    (hm2 : val m ≤ 1 + (i + 1) / 256) (hi : i < 256) (hR1 : 1 / 2 ≤ val R) (hR2 : val R ≤ 1)
    (hR3 : 511 / 512 ≤ val R * (1 + i / 256)) (hR4 : val R * (1 + (i + 1) / 256) ≤ 513 / 512)
    (ha2 : |a2| ≤ 1 / 2 ^ 49) (hml : |val ml - a2| ≤ 1 / 2 ^ 101) :
    let p := m * R
    let wd := f2s (p - fw 0x3ff0000000000000) (pdMA nf ml R (pdTP nf m R p))
    Fin64 wd.1 ∧ Fin64 wd.2 ∧ |(val m + a2) * val R - 1| ≤ 1 / 512 + 1 / 2 ^ 49 ∧
      |val wd.1 + val wd.2 - ((val m + a2) * val R - 1)| ≤ 3 / 2 ^ 100 ∧
      |val wd.1| ≤ 1 / 512 + 1 / 2 ^ 46 ∧ |val wd.2| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) := by
  intro p wd
  obtain ⟨f1, v1⟩ := val_one
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi1 : (i : ℝ) + 1 ≤ 256 := by exact_mod_cast hi
  have m1 : 1 ≤ val m := by
    have : (0 : ℝ) ≤ (i : ℝ) / 256 := by positivity
    linarith only [this, hm1]
  have m2 : val m ≤ 2 := by linarith only [hm2, hi1]
  have mR1 : 511 / 512 ≤ val m * val R := by
    have := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ val R by linarith only [hR1])
    linarith only [this, hR3, mul_comm (val m) (val R)]
  have mR2 : val m * val R ≤ 513 / 512 := by
    have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ val R by linarith only [hR1])
    linarith only [this, hR4, mul_comm (val m) (val R)]
  have hmR : |val m * val R| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [mR1])]; linarith only [mR2]
  have mab : |val m| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (by linarith only [m1])]; exact m2.trans (by norm_num)
  have Rab : |val R| ≤ 2 ^ 64 := by
    rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2.trans (by norm_num)
  have v0 : |(val m + a2) * val R - 1| ≤ 1 / 512 + 1 / 2 ^ 49 := by
    have h1 : |a2 * val R| ≤ 1 / 2 ^ 49 * 1 := by
      rw [abs_mul]
      exact mul_le_mul ha2 (by rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2)
        (abs_nonneg _) (by positivity)
    have h2 := abs_le.1 h1
    rw [abs_le]
    have e : (val m + a2) * val R = val m * val R + a2 * val R := by ring
    rw [e]
    constructor <;> linarith only [h2.1, h2.2, mR1, mR2]
  obtain ⟨fp, fe, he⟩ := op_tp nf fm fR mab Rab
  have vp := mul_val fp
  have hpe := rerr (val m * val R)
  rw [← vp] at hpe
  change |val p - val m * val R| ≤ _ at hpe
  change Fin64 p at fp
  set e := pdTP nf m R p with hed
  change Fin64 e at fe
  change |val e - (val m * val R - val p)| ≤ _ at he
  have hpe' : |val p - val m * val R| ≤ 1 / 2 ^ 52 := by
    have h1 := mul_le_mul_of_nonneg_left hmR (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 + 1 / 2 ^ 1000 := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 53 * |val m * val R| ≤ 1 / 2 ^ 53 * (513 / 512) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [mR1])]; exact mR2)
        (by norm_num)
    have h4 : (1 : ℝ) / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    exact hpe.trans ((add_le_add h3 le_rfl).trans h4)
  have pab := abs_le.1 hpe'
  have c52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1024 := by norm_num
  have p1 : 1 / 2 ≤ val p := by linarith only [pab.1, mR1, c52]
  have p2 : val p ≤ 2 := by linarith only [pab.2, mR2, c52]
  have hst : Model.roundAt fmt (val p - val (fw 0x3ff0000000000000)) =
      val p - val (fw 0x3ff0000000000000) :=
    sterbenz (onGrid_val fp) (onGrid_val f1) (by rw [v1]; linarith only [p2])
      (by rw [v1]; linarith only [p1])
  rw [v1] at hst
  have hp1 : |val p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [p1, p2]
  have big1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  obtain ⟨fd, vd, -⟩ := op_sub fp f1 (by rw [v1]; exact hp1.trans big1)
  rw [v1, hst] at vd
  set d := p - fw 0x3ff0000000000000
  -- `y`
  have hmlb : |val ml| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_le_of_sub hml
    have h2 : (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by norm_num
    linarith only [h1, h2, ha2]
  have hmlR : |val ml * val R| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul]
    have := mul_le_mul hmlb (show |val R| ≤ 1 by
      rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2) (abs_nonneg _) (by positivity)
    linarith only [this]
  have heb : |val e| ≤ 1 / 2 ^ 52 := by
    have h1 := abs_le_of_sub he
    have h2 : |val m * val R - val p| ≤ 1 / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]
      exact hpe.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (by linarith only [mR1])]; exact mR2) (by norm_num)) le_rfl)
    have h3 : (1 : ℝ) / 2 ^ 290 + (1 / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000) ≤ 1 / 2 ^ 52 := by
      norm_num
    linarith only [h1, h2, h3]
  obtain ⟨fy, hy⟩ := op_ma nf fml fR fe (big_ge _ (hmlR.trans (by norm_num)))
    (big_ge _ (heb.trans (by norm_num)))
  set y := pdMA nf ml R e
  have hyb : |val y| ≤ 1 / 2 ^ 48 * (3 / 4) := by
    have h1 := abs_le_of_sub hy
    have h2 := abs_add_le (val ml * val R) (val e)
    have h3 : (1 : ℝ) / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52 +
        3 / 2 ^ 53 * (1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52) + 1 / 2 ^ 998 ≤
        1 / 2 ^ 48 * (3 / 4) := by norm_num
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hmlR heb)
      (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    linarith only [h1, h2, h3, h4, hmlR, heb]
  have hye : |val y - (val ml * val R + val e)| ≤ 1 / 2 ^ 100 := by
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hmlR heb)
      (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    have h3 : 3 / 2 ^ 53 * (1 / 2 ^ 49 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52) + 1 / 2 ^ 998 ≤
        (1 : ℝ) / 2 ^ 100 := by norm_num
    linarith only [hy, h4, h3]
  have hdb : |val d| ≤ 2 ^ 900 := by rw [vd]; exact big_ge _ (hp1.trans (by norm_num))
  obtain ⟨g1, g2, v1w, herr, -⟩ := f2s_err fd fy hdb (big_ge _ (hyb.trans (by norm_num)))
  change Fin64 wd.1 at g1
  change Fin64 wd.2 at g2
  change val wd.1 = Model.roundAt fmt (val d + val y) at v1w
  change |val wd.1 + val wd.2 - (val d + val y)| ≤ _ at herr
  rw [vd] at v1w herr
  -- `p - 1 + y` against `v`
  have hsum : |val p - 1 + val y - ((val m + a2) * val R - 1)| ≤ 1 / 2 ^ 100 * (8 / 5) := by
    have e1 : val p - 1 + val y - ((val m + a2) * val R - 1) =
        (val y - (val ml * val R + val e)) + (val e - (val m * val R - val p)) +
          (val ml - a2) * val R := by ring
    rw [e1]
    have h1 : |(val ml - a2) * val R| ≤ 1 / 2 ^ 101 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hml (by rw [abs_of_nonneg (by linarith only [hR1])]; exact hR2)
        (abs_nonneg _) (by positivity)
    have h2 := abs_add_le ((val y - (val ml * val R + val e)) +
      (val e - (val m * val R - val p))) ((val ml - a2) * val R)
    have h3 := abs_add_le (val y - (val ml * val R + val e)) (val e - (val m * val R - val p))
    have h6 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 290 + 1 / 2 ^ 101 * 1 ≤ 1 / 2 ^ 100 * (8 / 5) := by
      norm_num
    linarith only [h1, h2, h3, hye, he, h6]
  have hpy : |val p - 1 + val y| ≤ 1 / 512 + 1 / 2 ^ 48 := by
    have h1 := abs_le_of_sub hsum
    have h2 : (1 : ℝ) / 2 ^ 100 * (8 / 5) + (1 / 512 + 1 / 2 ^ 49) ≤ 1 / 512 + 1 / 2 ^ 48 := by
      norm_num
    linarith only [h1, h2, v0]
  have herr' : |val wd.1 + val wd.2 - (val p - 1 + val y)| ≤ 1 / 2 ^ 100 := by
    refine herr.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hyb (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hpy (show (0 : ℝ) ≤ 1 / 2 ^ 104 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 48 * (3 / 4)) + 1 / 2 ^ 104 * (1 / 512 + 1 / 2 ^ 48) +
        1 / 2 ^ 990 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [h1, h2, h3]
  have htot : |val wd.1 + val wd.2 - ((val m + a2) * val R - 1)| ≤ 3 / 2 ^ 100 := by
    have h1 := abs_sub_le (val wd.1 + val wd.2) (val p - 1 + val y) ((val m + a2) * val R - 1)
    have h4 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 100 * (8 / 5) ≤ 3 / 2 ^ 100 := by norm_num
    linarith only [h1, herr', hsum, h4]
  have h511 : |val wd.1 - (val p - 1 + val y)| ≤ 1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) := by
    have h1 := rerr (val p - 1 + val y)
    rw [← v1w] at h1
    have h2 := mul_le_mul_of_nonneg_left hpy (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 512 + 1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤
        1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) := by norm_num
    linarith only [h1, h2, h3]
  refine ⟨g1, g2, v0, htot, ?_, ?_⟩
  · have h1 := abs_le_of_sub h511
    have h2 : (1 : ℝ) / 2 ^ 62 * (1 + 1 / 2 ^ 30) + (1 / 512 + 1 / 2 ^ 48) ≤
        1 / 512 + 1 / 2 ^ 46 := by norm_num
    linarith only [h1, h2, hpy]
  · have h1 := abs_sub_le (val wd.1 + val wd.2) (val p - 1 + val y) (val wd.1)
    rw [add_sub_cancel_left] at h1
    rw [abs_sub_comm (val p - 1 + val y)] at h1
    have h2 : |val wd.1 + val wd.2 - (val p - 1 + val y)| ≤ 1 / 2 ^ 100 := herr'
    have h3 : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 62 * (1 + 1 / 2 ^ 30) ≤
        1 / 2 ^ 62 * (1 + 1 / 2 ^ 20) := by norm_num
    linarith only [h1, h2, h3, h511]

/-! ## The logarithm -/

private theorem log_near {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have key : ∀ x y : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ y → Real.log x - Real.log y ≤ 2 * |x - y| := by
    intro x y hx hy
    have x0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have y0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
    rw [← Real.log_div x0.ne' y0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
    rw [div_sub_one y0.ne', div_le_iff₀ y0]
    have h1 := le_abs_self (x - y)
    have h2 := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 * |x - y| by positivity)
    linarith only [h1, h2]
  rw [abs_le]
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [abs_sub_comm] at h2
  exact ⟨by linarith only [h2], h1⟩

/-- The exponent `k` of a word, `(2^52 + e) - 2^52 - 1023`. -/
private theorem ln_exp {e : ℕ} (he : e ≤ 2046) :
    let ef : Binary64 := (fw (0x4330000000000000 + e) - fw 0x4330000000000000) -
      fw 0x408ff80000000000
    Fin64 ef ∧ val ef = (((e : ℤ) - 1023 : ℤ) : ℝ) := by
  intro ef
  have big : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 1000 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h1 := val_fw_norm (e := 1075) (f := e) (by norm_num) (by norm_num) (by omega)
  rw [show 1075 * 2 ^ 52 + e = 0x4330000000000000 + e by norm_num] at h1
  have h2 := val_fw_norm (e := 1075) (f := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1075 * 2 ^ 52 + 0 = 0x4330000000000000 by norm_num] at h2
  have h3 := val_fw_norm (e := 1032) (f := 0xff80000000000) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show 1032 * 2 ^ 52 + 0xff80000000000 = 0x408ff80000000000 by norm_num] at h3
  obtain ⟨f1, v1⟩ := h1
  obtain ⟨f2, v2⟩ := h2
  obtain ⟨f3, v3⟩ := h3
  have e0 : ((1075 : ℕ) : ℤ) - 1075 = 0 := by norm_num
  rw [e0, zpow_zero, mul_one] at v1 v2
  have v3' : val (fw 0x408ff80000000000) = 1023 := by
    rw [v3, show ((1032 : ℕ) : ℤ) - 1075 = -(43 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    norm_num
  have d : val (fw (0x4330000000000000 + e)) - val (fw 0x4330000000000000) = (e : ℝ) := by
    rw [v1, v2]; push_cast; ring
  have eb : (e : ℝ) ≤ 2046 := by exact_mod_cast he
  have e0' : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  obtain ⟨g1, w1, -⟩ := op_sub f1 f2 (by
    rw [d, abs_of_nonneg e0']; exact big _ (eb.trans (by norm_num)))
  have ge : OnGrid (e : ℝ) := by
    have := onGrid_int (e : ℤ) (by rw [Nat.abs_cast]; omega)
    exact_mod_cast this
  rw [d, roundAt_of_onGrid ge] at w1
  have d2 : (e : ℝ) - 1023 = (((e : ℤ) - 1023 : ℤ) : ℝ) := by push_cast; ring
  have gk : OnGrid (((e : ℤ) - 1023 : ℤ) : ℝ) := by
    refine onGrid_int _ (lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) (show (2000 : ℤ) < 2 ^ 53 by norm_num))
      <;> omega
  obtain ⟨g2, w2, -⟩ := op_sub g1 f3 (by
    rw [w1, v3']
    refine big _ (le_trans (abs_le.2 ⟨?_, ?_⟩) (show (2000 : ℝ) ≤ 2 ^ 60 by norm_num))
    · linarith only [e0']
    · linarith only [eb])
  rw [w1, v3', d2, roundAt_of_onGrid gk] at w2
  exact ⟨g2, w2⟩

/-- `k·log 2` as a double-double. -/
private theorem ln_k {ef : Binary64} {k : ℤ} (fe : Fin64 ef) (ve : val ef = k)
    (hk : |k| ≤ 1023) :
    let v := f2s (ef * fcw 0) (ef * fcw 1)
    Fin64 v.1 ∧ Fin64 v.2 ∧ |val v.1 + val v.2 - k * Real.log 2| ≤ 1 / 2 ^ 82 ∧
      |val v.1| ≤ 71 / 100 * |(k : ℝ)| + 1 / 2 ^ 30 ∧ |val v.2| ≤ 1 / 2 ^ 40 := by
  intro v
  obtain ⟨fh, fl, ⟨n, hn⟩, h0, h7, hl, herr, -⟩ := lnConsts_spec
  change Fin64 (fcw 0) at fh
  change Fin64 (fcw 1) at fl
  change val (fcw 0) = _ at hn
  change 0 ≤ val (fcw 0) at h0
  change val (fcw 0) ≤ _ at h7
  change |val (fcw 1)| ≤ _ at hl
  change |val (fcw 0) + val (fcw 1) - _| ≤ _ at herr
  have big : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 900 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big1 : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 1000 :=
    fun x h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have kR : |(k : ℝ)| ≤ 1023 := by exact_mod_cast hk
  have k0 := abs_nonneg (k : ℝ)
  have hx : |(k : ℝ) * val (fcw 0)| ≤ |(k : ℝ)| * (7 / 10) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h7 k0
  have hy : |(k : ℝ) * val (fcw 1)| ≤ |(k : ℝ)| * (1 / 2 ^ 43) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl k0
  have hx' : |(k : ℝ) * val (fcw 0)| ≤ 1023 := by
    have := hx.trans (mul_le_mul_of_nonneg_right kR (show (0 : ℝ) ≤ 7 / 10 by norm_num))
    exact this.trans (by norm_num)
  have hy' : |(k : ℝ) * val (fcw 1)| ≤ 1 / 2 ^ 33 :=
    hy.trans ((mul_le_mul_of_nonneg_right kR (by norm_num)).trans (by norm_num))
  have gx : OnGrid ((k : ℝ) * val (fcw 0)) := by
    refine ⟨k * n, -42, by rw [hn]; push_cast; ring, ?_, by norm_num⟩
    have h1 : |((k * n : ℤ) : ℝ)| ≤ 1023 * 2 ^ 42 := by
      have e : ((k * n : ℤ) : ℝ) = (k : ℝ) * val (fcw 0) * 2 ^ 42 := by
        rw [hn, zpow_neg, show (2 : ℝ) ^ (42 : ℤ) = 2 ^ (42 : ℕ) from zpow_natCast _ _]
        push_cast; field_simp
      rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 42 by positivity)]
      exact mul_le_mul_of_nonneg_right hx' (by positivity)
    have h2 : (1023 : ℝ) * 2 ^ 42 < 2 ^ 53 := by norm_num
    exact_mod_cast h1.trans_lt h2
  obtain ⟨f1, w1, -⟩ := op_mul fe fh (by rw [ve]; exact big1 _ (hx'.trans (by norm_num)))
  rw [ve, roundAt_of_onGrid gx] at w1
  obtain ⟨f2, -, e2⟩ := op_mul fe fl (by rw [ve]; exact big1 _ (hy'.trans (by norm_num)))
  rw [ve] at e2
  set x := val (ef * fcw 0)
  set y := val (ef * fcw 1) with hyd
  have e2' : |y - k * val (fcw 1)| ≤ 1 / 2 ^ 85 := by
    refine e2.trans ((add_le_add (mul_le_mul_of_nonneg_left hy' (by norm_num)) le_rfl).trans ?_)
    norm_num
  have yk : |y| ≤ |(k : ℝ)| * (1 / 2 ^ 42) := by
    by_cases hk0 : k = 0
    · have : y = 0 := by
        rw [hyd, mul_val f2, ve, hk0, Int.cast_zero, zero_mul,
          roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]
      rw [this, abs_zero]; positivity
    have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h1 := abs_le_of_sub e2'
    have h2 := mul_le_mul_of_nonneg_right k1 (show (0 : ℝ) ≤ 1 / 2 ^ 43 by positivity)
    have h3 : (1 : ℝ) / 2 ^ 85 ≤ 1 / 2 ^ 43 := by norm_num
    have h4 : |(k : ℝ)| * (1 / 2 ^ 42) = |(k : ℝ)| * (1 / 2 ^ 43) + |(k : ℝ)| * (1 / 2 ^ 43) := by
      ring
    linarith only [h1, h2, h3, h4, hy]
  have yb : |y| ≤ 1 / 2 ^ 32 :=
    yk.trans ((mul_le_mul_of_nonneg_right kR (by norm_num)).trans (by norm_num))
  have xb : |x| ≤ |(k : ℝ)| * (7 / 10) := by rw [w1]; exact hx
  have xb' : |x| ≤ 1023 := by rw [w1]; exact hx'
  obtain ⟨g1, g2, v1, verr, v2⟩ := f2s_err f1 f2 (big _ (xb'.trans (by norm_num)))
    (big _ (yb.trans (by norm_num)))
  change Fin64 v.1 at g1
  change Fin64 v.2 at g2
  change val v.1 = Model.roundAt fmt (x + y) at v1
  change |val v.1 + val v.2 - (x + y)| ≤ _ at verr
  change |val v.2| ≤ 1 / 2 ^ 52 * |x + y| + 1 / 2 ^ 51 * |y| + 1 / 2 ^ 990 at v2
  change |val v.1 + val v.2 - (x + y)| ≤
    1 / 2 ^ 52 * |y| + 1 / 2 ^ 104 * |x + y| + 1 / 2 ^ 990 at verr
  have xy : |x + y| ≤ 1024 := by
    have h := abs_add_le x y
    have n : (1023 : ℝ) + 1 / 2 ^ 32 ≤ 1024 := by norm_num
    linarith only [h, xb', yb, n]
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · have verr' : |val v.1 + val v.2 - (x + y)| ≤ 1 / 2 ^ 83 := by
      refine verr.trans ?_
      have h1 := mul_le_mul_of_nonneg_left yb (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
      have h2 := mul_le_mul_of_nonneg_left xy (show (0 : ℝ) ≤ 1 / 2 ^ 104 by norm_num)
      have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 32) + 1 / 2 ^ 104 * 1024 + 1 / 2 ^ 990 ≤
          1 / 2 ^ 83 := by norm_num
      linarith only [h1, h2, n]
    have e : val v.1 + val v.2 - k * Real.log 2 = (val v.1 + val v.2 - (x + y)) +
        (y - k * val (fcw 1)) + k * (val (fcw 0) + val (fcw 1) - Real.log 2) := by
      rw [w1]; ring
    have h3 : |(k : ℝ) * (val (fcw 0) + val (fcw 1) - Real.log 2)| ≤ 1023 * (1 / 2 ^ 96) := by
      rw [abs_mul]; exact mul_le_mul kR herr (abs_nonneg _) (by norm_num)
    have n : (1 : ℝ) / 2 ^ 83 + 1 / 2 ^ 85 + 1023 * (1 / 2 ^ 96) ≤ 1 / 2 ^ 82 := by norm_num
    rw [e]
    refine le_trans ?_ n
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add verr' e2')) h3)
  · rw [v1]
    have h1 := rerr (x + y)
    have h2 := abs_le_of_sub h1
    have h3 := abs_add_le x y
    have h4 : |x + y| ≤ |(k : ℝ)| * (701 / 1000) := by
      have n : |(k : ℝ)| * (7 / 10) + |(k : ℝ)| * (1 / 2 ^ 42) ≤ |(k : ℝ)| * (701 / 1000) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) k0
      linarith only [h3, xb, yk, n]
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (|(k : ℝ)| * (701 / 1000)) + |(k : ℝ)| * (701 / 1000) ≤
        71 / 100 * |(k : ℝ)| := by
      have c : (1 : ℝ) / 2 ^ 53 * (701 / 1000) + 701 / 1000 ≤ 71 / 100 := by norm_num
      have := mul_le_mul_of_nonneg_right c k0
      linarith only [this]
    have m : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [h2, h4, h5, n, m]
  · have h1 := mul_le_mul_of_nonneg_left xy (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left yb (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    have n : (1 : ℝ) / 2 ^ 52 * 1024 + 1 / 2 ^ 51 * (1 / 2 ^ 32) + 1 / 2 ^ 990 ≤
        1 / 2 ^ 40 := by norm_num
    linarith only [v2, h1, h2, n]

/-- **The logarithm of a double-double.** -/
theorem lnDD_spec (nf : Bool) {a : Binary64 × Binary64} (fa : Fin64 a.1) (fl : Fin64 a.2)
    (hpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a.1) (hl : |val a.2| ≤ val a.1 / 2 ^ 50) :
    Fin64 (lnDD nf a).1 ∧ Fin64 (lnDD nf a).2 ∧
      |val (lnDD nf a).1 + val (lnDD nf a).2 - Real.log (val a.1 + val a.2)| ≤
        1 / 2 ^ 78 ∧
      |val (lnDD nf a).2| ≤ (1 + |Real.log (val a.1 + val a.2)|) / 2 ^ 50 := by
  obtain ⟨e, f, e1, e2, hf, hw, va⟩ := pos_word fa hpos
  have a0 : 0 < val a.1 := lt_of_lt_of_le (two_zpow_pos _) hpos
  set i := f / 2 ^ 44 with hi_def
  have hi : i < 256 := by omega
  have q1 : (e * 2 ^ 52 + f) / 2 ^ 44 % 256 = i := by omega
  have q2 : (e * 2 ^ 52 + f) % 2 ^ 52 = f := by omega
  have q3 : (e * 2 ^ 52 + f) / 2 ^ 52 % 2048 = e := by omega
  -- the mantissa
  have hm := val_fw_norm (e := 1023) (f := f) (by norm_num) (by norm_num) hf
  rw [show 1023 * 2 ^ 52 + f = f + 0x3ff0000000000000 by omega] at hm
  obtain ⟨fm, vm⟩ := hm
  set m := fw (f + 0x3ff0000000000000) with hmd
  have vm' : val m = 1 + f / 2 ^ 52 := by
    rw [vm, show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    push_cast; field_simp; norm_num
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have fR52 : (f : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hf.le
  have hm1 : 1 + (i : ℝ) / 256 ≤ val m := by
    have h : (i : ℝ) * 2 ^ 44 ≤ f := by
      exact_mod_cast (show i * 2 ^ 44 ≤ f by omega)
    have e : (i : ℝ) / 256 = i * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  have hm2 : val m ≤ 1 + ((i : ℝ) + 1) / 256 := by
    have h : (f : ℝ) ≤ (i + 1) * 2 ^ 44 := by
      exact_mod_cast (show f ≤ (i + 1) * 2 ^ 44 by omega)
    have e : ((i : ℝ) + 1) / 256 = (i + 1) * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  -- the scale
  set k : ℤ := (e : ℤ) - 1023 with hkd
  have hk : |k| ≤ 1023 := by rw [abs_le]; omega
  have ak : val a.1 = val m * 2 ^ k := by
    rw [va, vm, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 2
    push_cast; omega
  have m1 : 1 ≤ val m := by
    have : (0 : ℝ) ≤ (f : ℝ) / 2 ^ 52 := by positivity
    linarith only [vm', this]
  have m2 : val m ≤ 2 := by
    have : (f : ℝ) / 2 ^ 52 ≤ 1 := (div_le_one (by positivity)).2 fR52
    linarith only [vm', this]
  have m0 : 0 < val m := lt_of_lt_of_le one_pos m1
  have P0 := two_zpow_pos k
  have P1 := two_zpow_pos (-k)
  have PP : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by
    rw [← zpow_add₀ (two_ne_zero' ℝ), add_neg_cancel, zpow_zero]
  have quo : val m / val a.1 = 2 ^ (-k) := by
    rw [ak, div_mul_cancel_left₀ m0.ne', zpow_neg]
  have gq : OnGrid ((2 : ℝ) ^ (-k)) := by
    have := (abs_le.1 hk).2
    exact ⟨1, -k, by simp, by norm_num, by omega⟩
  have qb : (2 : ℝ) ^ (-k) ≤ 2 ^ (1023 : ℤ) := by
    have := (abs_le.1 hk).1
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have fq : Fin64 (m / a.1) := div_fin fm fa a0.ne' (by rw [quo, abs_of_pos P1]; exact qb)
  have vq : val (m / a.1) = 2 ^ (-k) := by rw [div_val fa fq, quo, roundAt_of_onGrid gq]
  set a2 := val a.2 * 2 ^ (-k) with ha2d
  have ha2 : |a2| ≤ 1 / 2 ^ 49 := by
    rw [ha2d, abs_mul, abs_of_pos P1]
    have h1 := mul_le_mul_of_nonneg_right hl P1.le
    have h2 : val a.1 / 2 ^ 50 * 2 ^ (-k) = val m / 2 ^ 50 := by
      rw [ak]; linear_combination val m / 2 ^ 50 * PP
    rw [h2] at h1
    refine h1.trans ?_
    rw [show (1 : ℝ) / 2 ^ 49 = 2 / 2 ^ 50 by norm_num]
    exact div_le_div_of_nonneg_right m2 (by positivity)
  have big1 : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 1000 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  obtain ⟨fml, -, eml⟩ := op_mul fl fq (by
    rw [vq, ← ha2d]; exact big1 _ (ha2.trans (by norm_num)))
  rw [vq, ← ha2d] at eml
  have eml' : |val (a.2 * (m / a.1)) - a2| ≤ 1 / 2 ^ 101 := by
    refine eml.trans ((add_le_add (mul_le_mul_of_nonneg_left ha2 (by norm_num)) le_rfl).trans ?_)
    norm_num
  obtain ⟨fR, fh, flo, hR1, hR2, hR3, hR4, hhb, hlb, htab⟩ := lnTab_spec hi
  set R := fw (lnR.getD i 0) with hRd
  obtain ⟨g1, g2, v0, htot, hW, hWl⟩ :=
    ln_red nf fm fR fml hm1 hm2 hi hR1 hR2 hR3 hR4 ha2 eml'
  set wd := f2s (m * R - fw 0x3ff0000000000000)
    (pdMA nf (a.2 * (m / a.1)) R (pdTP nf m R (m * R))) with hwd
  obtain ⟨t1, t2, terr, thi, tlo⟩ := ln_sum nf g1 g2 hW hWl
  set W := wd.1 with hWd
  set q := hornD nf W ((List.range 9).map fun k => fw (fc.getD (26 + k) 0)) with hqd
  set s := ddAddD (ddAddD wd (-(fw 0x3fe0000000000000 * (W * W))))
    (pdMA nf (W * W * W) q (-(fw 0x3fe0000000000000 * pdTP nf W W (W * W))) - W * wd.2) with hsd
  change Fin64 s.1 at t1
  change Fin64 s.2 at t2
  change |val s.1 + val s.2 - _| ≤ _ at terr
  change |val s.1| ≤ _ at thi
  change |val s.2| ≤ _ at tlo
  have b400 : ∀ x : ℝ, x ≤ 2000 → x ≤ 2 ^ 400 := fun x h =>
    h.trans (le_trans (show (2000 : ℝ) ≤ 2 ^ 11 by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  set h := fw (lnTh.getD i 0) with hhd
  set l := fw (lnTl.getD i 0) with hld
  obtain ⟨r1, r2, rerr', rlo, rhi⟩ := ddAdd_spec (a := (h, l)) (b := s)
    (A := 1) (α := 1 / 2 ^ 53) (B := 1 / 499) (β := 1 / 2 ^ 59)
    fh flo t1 t2 hhb hlb thi tlo (b400 _ (by norm_num)) (b400 _ (by norm_num))
    (b400 _ (by norm_num)) (b400 _ (by norm_num))
  set r := ddAdd (h, l) s with hrd
  change |val r.1 + val r.2 - (val h + val l + (val s.1 + val s.2))| ≤ _ at rerr'
  change |val r.2| ≤ _ at rlo
  change |val r.1 - (val h + val s.1)| ≤ _ at rhi
  have r1b : |val r.1| ≤ 101 / 100 := by
    have h1 := abs_le_of_sub rhi
    have h2 := abs_add_le (val h) (val s.1)
    have n : (1 : ℝ) / 2 ^ 50 * (1 + 1 / 499) + 2 * (1 / 2 ^ 53 + 1 / 2 ^ 59) + 1 / 2 ^ 280 +
        (1 + 1 / 499) ≤ 101 / 100 := by norm_num
    linarith only [h1, h2, hhb, thi, n]
  have r2b : |val r.2| ≤ 1 / 2 ^ 50 := rlo.trans (by norm_num)
  have rE : |val r.1 + val r.2 - (val h + val l + (val s.1 + val s.2))| ≤ 1 / 2 ^ 100 :=
    rerr'.trans (by norm_num)
  obtain ⟨fe, ve⟩ := ln_exp (e := e) e2
  rw [← hkd] at ve
  set ef : Binary64 := (fw (0x4330000000000000 + e) - fw 0x4330000000000000) -
    fw 0x408ff80000000000 with hefd
  obtain ⟨v1, v2, verr, v1b, v2b⟩ := ln_k fe ve hk
  set v := f2s (ef * fcw 0) (ef * fcw 1) with hvd
  have kR : |(k : ℝ)| ≤ 1023 := by exact_mod_cast hk
  have Ab : 71 / 100 * |(k : ℝ)| + 1 / 2 ^ 30 ≤ 2000 := by
    have n : (71 : ℝ) / 100 * 1023 + 1 / 2 ^ 30 ≤ 2000 := by norm_num
    linarith only [n, kR]
  obtain ⟨o1, o2, oerr, olo, -⟩ := ddAdd_spec (a := v) (b := r)
    (A := 71 / 100 * |(k : ℝ)| + 1 / 2 ^ 30) (α := 1 / 2 ^ 40) (B := 101 / 100) (β := 1 / 2 ^ 50)
    v1 v2 r1 r2 v1b v2b r1b r2b (b400 _ Ab) (b400 _ (by norm_num))
    (b400 _ (by norm_num)) (b400 _ (by norm_num))
  have eq : lnDD nf a = ddAdd v r := by
    unfold lnDD
    simp only [hw, q1, q2, q3, ← hmd, ← hRd, ← hwd, ← hWd, ← hqd, ← hsd, ← hhd, ← hld, ← hrd,
      ← hefd, ← hvd]
  rw [eq]
  -- the logarithm
  have hsum : val a.1 + val a.2 = 2 ^ k * (val m + a2) := by
    rw [ak, ha2d]; linear_combination -(val a.2) * PP
  have c40 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 40 := by norm_num
  have c41 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000 := by norm_num
  have ma := abs_le.1 (ha2.trans c40)
  have ma0 : 0 < val m + a2 := by linarith only [ma.1, m1, c41]
  have hlog : Real.log (val a.1 + val a.2) = k * Real.log 2 + Real.log (val m + a2) := by
    rw [hsum, Real.log_mul P0.ne' ma0.ne', Real.log_zpow]
  have R0 : 0 < val R := lt_of_lt_of_le (by norm_num) hR1
  have hlm : Real.log (val m + a2) =
      -Real.log (val R) + Real.log (1 + ((val m + a2) * val R - 1)) := by
    rw [add_sub_cancel, Real.log_mul ma0.ne' R0.ne']; ring
  set v' := (val m + a2) * val R - 1 with hv'
  have vb := abs_le.1 v0
  have c49 : (1 : ℝ) / 2 ^ 49 ≤ 1 / 1024 := by norm_num
  have wb : |val W + val wd.2 - v'| ≤ 1 / 2 ^ 98 := htot.trans (by norm_num)
  have wc := abs_le.1 (wb.trans (show (1 : ℝ) / 2 ^ 98 ≤ 1 / 1024 by norm_num))
  have hln : |Real.log (1 + (val W + val wd.2)) - Real.log (1 + v')| ≤ 1 / 2 ^ 97 := by
    refine (log_near (by linarith only [wc.1, vb.1, c49]) (by linarith only [vb.1, c49])).trans ?_
    rw [show 1 + (val W + val wd.2) - (1 + v') = val W + val wd.2 - v' by ring]
    exact (mul_le_mul_of_nonneg_left wb (by norm_num)).trans (by norm_num)
  refine ⟨o1, o2, ?_, ?_⟩
  · rw [hlog, hlm]
    have e : val (ddAdd v r).1 + val (ddAdd v r).2 -
        (k * Real.log 2 + (-Real.log (val R) + Real.log (1 + v'))) =
        (val (ddAdd v r).1 + val (ddAdd v r).2 - (val v.1 + val v.2 + (val r.1 + val r.2))) +
          (val v.1 + val v.2 - k * Real.log 2) +
          (val r.1 + val r.2 - (val h + val l + (val s.1 + val s.2))) +
          (val h + val l - -Real.log (val R)) +
          (val s.1 + val s.2 - Real.log (1 + (val W + val wd.2))) +
          (Real.log (1 + (val W + val wd.2)) - Real.log (1 + v')) := by ring
    have oE : |val (ddAdd v r).1 + val (ddAdd v r).2 - (val v.1 + val v.2 + (val r.1 + val r.2))| ≤
        1 / 2 ^ 89 := by
      refine oerr.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (add_le_add Ab (le_refl (101 / 100 : ℝ)))
        (show (0 : ℝ) ≤ 1 / 2 ^ 102 by norm_num)
      have n : (1 : ℝ) / 2 ^ 102 * (2000 + 101 / 100) + 1 / 2 ^ 50 * (1 / 2 ^ 40 + 1 / 2 ^ 50) +
          1 / 2 ^ 280 ≤ 1 / 2 ^ 89 := by norm_num
      linarith only [h1, n]
    have n : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 82 + 1 / 2 ^ 100 + 1 / 2 ^ 100 + 354 / 100 / 2 ^ 80 +
        1 / 2 ^ 97 ≤ 1 / 2 ^ 78 := by norm_num
    rw [e]
    refine le_trans ?_ n
    refine (abs_add_le _ _).trans (add_le_add ?_ hln)
    refine (abs_add_le _ _).trans (add_le_add ?_ terr)
    refine (abs_add_le _ _).trans (add_le_add ?_ htab)
    refine (abs_add_le _ _).trans (add_le_add ?_ rE)
    exact (abs_add_le _ _).trans (add_le_add oE verr)
  · set L := Real.log (val a.1 + val a.2) with hL
    have l2 := Real.log_two_gt_d9
    have l2' := Real.log_two_lt_d9
    have lmu : Real.log (val m + a2) ≤ 694 / 1000 := by
      have h1 : Real.log (val m + a2) ≤ Real.log (2 * (1 + 1 / 2 ^ 40)) :=
        Real.log_le_log ma0 (by linarith only [ma.2, m2, c41])
      rw [Real.log_mul two_ne_zero (by positivity)] at h1
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 2 ^ 40 by positivity)
      have n : (0.6931471808 : ℝ) + 1 / 2 ^ 40 ≤ 694 / 1000 := by norm_num
      linarith only [h1, h2, l2', n]
    have lml : -(1 / 100) ≤ Real.log (val m + a2) := by
      have h1 : Real.log (99 / 100 + 1 / 200) ≤ Real.log (val m + a2) :=
        Real.log_le_log (by norm_num) (by linarith only [ma.1, m1, c41])
      have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 99 / 100 + 1 / 200 by norm_num)
      have n : -(1 / 100 : ℝ) ≤ 1 - (99 / 100 + 1 / 200)⁻¹ := by norm_num
      exact n.trans (h2.trans h1)
    have klb : 693 / 1000 * |(k : ℝ)| - 7 / 10 ≤ |L| := by
      rcases le_total 0 (k : ℝ) with hk0 | hk0
      · rw [abs_of_nonneg hk0]
        have h1 := mul_le_mul_of_nonneg_left (show (693 / 1000 : ℝ) ≤ Real.log 2 by
          linarith only [l2]) hk0
        have h2 := le_abs_self L
        rw [hlog] at h2 ⊢
        linarith only [h1, h2, lml]
      · rw [abs_of_nonpos hk0]
        have h1 := mul_le_mul_of_nonneg_left (show (693 / 1000 : ℝ) ≤ Real.log 2 by
          linarith only [l2]) (neg_nonneg.2 hk0)
        have h2 := neg_le_abs L
        rw [hlog] at h2 ⊢
        linarith only [h1, h2, lmu]
    refine olo.trans ?_
    have n : (1 : ℝ) / 2 ^ 50 * (1 / 2 ^ 40 + 1 / 2 ^ 50) + 1 / 2 ^ 280 +
        1 / 2 ^ 51 * (1 / 2 ^ 30 + 101 / 100) ≤ 1 / 2 ^ 51 * (102 / 100) := by norm_num
    have key : 71 / 100 * |(k : ℝ)| + 102 / 100 ≤ 2 * (1 + |L|) := by
      have k0 := abs_nonneg (k : ℝ)
      have h1 := abs_nonneg L
      by_cases hk1 : |(k : ℝ)| ≤ 1
      · linarith only [hk1, h1]
      · linarith only [klb, not_le.1 hk1]
    have h2 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    have e : (1 + |L|) / 2 ^ 50 = 1 / 2 ^ 51 * (2 * (1 + |L|)) := by ring
    rw [e]
    linarith only [h2, n]

end Mathri.Lgamma
