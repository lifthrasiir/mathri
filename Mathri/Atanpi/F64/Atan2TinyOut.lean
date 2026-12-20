/-
The output of the accurate tiny path of the binary64 `atan2pi` (`Mathri.Atanpi.LinAtan2Tiny`):
with `f = arctan(Q)/π`, `Q = P·2^-d`, `T = f·2^(260 + d)`,

* `M` lies within `45` of `T` and in `(2^257, 2^260)` (`t_M`);
* `N = 2^256 + a2tRr = ⌊M·2^k/8⌋`, so `f` lies within `24·c` of `N·c`, `c = 2^(ie' - 2304)`, when
  `ie' > 0`, and below `2^-1100` when `ie' = 0` (`t_main`).
-/
module

public import Mathri.Atanpi.F64.Atan2TinyAcc
import Mathri.Atan.F64.CR.AccThetaJ
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.Atan2
open _root_.Real

set_option exponentiation.threshold 2000

/-- The series of `arctan` to `Q⁵`, for `0 ≤ Q ≤ 2^-54`. -/
private theorem atan_poly {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1 / 2 ^ 54) :
    |arctan Q - (Q - Q ^ 3 / 3 + Q ^ 5 / 5)| ≤ 2 * Q ^ 7 := by
  have hQ1 : |Q| < 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have h := Mathri.Real.atan_series_err hQ1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have e : Q - Q ^ 3 / 3 + Q ^ 5 / 5 = Q + -Q ^ 3 / 3 + Q ^ 5 / 5 := by ring
  rw [e]
  refine h.trans ?_
  have hq2 : Q ^ 2 ≤ 1 / 2 := by nlinarith only [h0, h1]
  rw [abs_of_nonneg h0, div_le_iff₀ (by linarith only [hq2])]
  have : 0 ≤ Q * (Q ^ 2) ^ 3 := by positivity
  nlinarith only [this, hq2]

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- **`M` within `45` of `T = f·2^(260+d)`**, in `(2^257, 2^260)`. -/
theorem t_M (wa wb s : ℕ) (hd : 55 ≤ a2tD wa wb s) :
    |(a2tM D wa wb s : ℝ) - arctan ((arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s) / π *
        2 ^ (260 + a2tD wa wb s)| ≤ 45 ∧
      2 ^ 257 < a2tM D wa wb s ∧ a2tM D wa wb s < 2 ^ 260 := by
  have hM0 := t_M0 hD wa wb
  obtain ⟨hG, hGb⟩ := t_G hD wa wb s hd
  have hMa : (2 : ℝ) ^ 52 ≤ arcM wa := by exact_mod_cast arcM_ge wa
  have hMa2 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wa
  have hMb : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast arcM_ge wb
  have hMb2 : (arcM wb : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have hP2 : (arcM wa : ℝ) / arcM wb ≤ 2 := by rw [div_le_iff₀ hMb0]; linarith only [hMa2, hMb]
  have hP1 : 1 / 2 ≤ (arcM wa : ℝ) / arcM wb := by rw [le_div_iff₀ hMb0]; linarith only [hMa, hMb2]
  set P := (arcM wa : ℝ) / arcM wb with hPd
  set d := a2tD wa wb s with hdd
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 : π < 3.15 := pi_lt_d2
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  set Q := P / 2 ^ d with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : Q ≤ 1 / 2 ^ 54 := by
    rw [hQ, div_le_iff₀ h2d]
    have : (2 : ℝ) ^ 55 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have e : (1 : ℝ) / 2 ^ 54 * 2 ^ 55 = 2 := by norm_num
    nlinarith only [this, hP2, e]
  set B := (2 : ℝ) ^ (260 + d) / π with hB
  have hB0 : 0 < B := by positivity
  have hX0 : P / π * 2 ^ 260 = Q * B := by
    rw [hQ, hB, pow_add]; field_simp
  rw [hX0] at hM0
  have hXu : Q * B ≤ 2 ^ 261 / 3 := by
    rw [← hX0, div_mul_eq_mul_div, div_le_div_iff₀ hpi (by norm_num)]
    nlinarith only [hP2, hpi3]
  have hXl : 2 ^ 257 * (5 / 4) ≤ Q * B := by
    rw [← hX0, div_mul_eq_mul_div, le_div_iff₀ hpi]
    nlinarith only [hP1, hpi4]
  -- `M = M0 - ⌊M0·G/2^256⌋`
  have hG0 : (0 : ℝ) ≤ a2tG D wa wb s := Nat.cast_nonneg _
  have l1 := nd_le2 (a2tM0 D wa wb * a2tG D wa wb s) 256
  have l2 := nd_gt2 (a2tM0 D wa wb * a2tG D wa wb s) 256
  rw [Nat.cast_mul] at l1 l2
  set MG := a2tM0 D wa wb * a2tG D wa wb s / 2 ^ 256 with hMG
  have hMG1 : (MG : ℝ) ≤ a2tM0 D wa wb * a2tG D wa wb s / 2 ^ 256 := by
    rw [le_div_iff₀ (by positivity)]; exact l1
  have hMG2 : (a2tM0 D wa wb : ℝ) * a2tG D wa wb s / 2 ^ 256 < MG + 1 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [l2]
  have hGle : a2tG D wa wb s ≤ 2 ^ 256 := by
    have : (a2tG D wa wb s : ℝ) ≤ 2 ^ 256 := hGb.trans (by norm_num)
    exact_mod_cast this
  have hMGle : MG ≤ a2tM0 D wa wb := by
    rw [hMG]; apply Nat.div_le_of_le_mul
    calc a2tM0 D wa wb * a2tG D wa wb s ≤ a2tM0 D wa wb * 2 ^ 256 := Nat.mul_le_mul_left _ hGle
      _ = _ := Nat.mul_comm _ _
  have hM0lt : a2tM0 D wa wb < 2 ^ (32 * 9) := by unfold a2tM0; exact Nat.mod_lt _ (by positivity)
  have hM : a2tM D wa wb s = a2tM0 D wa wb - MG := by
    show a2tM0 D wa wb - a2tM0 D wa wb * a2tG D wa wb s / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 9) = _
    rw [show (32 * 8 + 0 : ℕ) = 256 from rfl, ← hMG, Nat.mod_eq_of_lt (lt_of_le_of_lt hMGle hM0lt)]
  have hMr : (a2tM D wa wb s : ℝ) = a2tM0 D wa wb - MG := by rw [hM, Nat.cast_sub hMGle]
  have hm := m_core hM0 (by positivity) hXu hG0 hG hGb hMG1 hMG2
  rw [← hMr] at hm
  -- the series
  have hat := atan_poly hQ0 hQ1
  have e1 : Q * B * (1 - (Q ^ 2 / 3 - Q ^ 4 / 5) * 2 ^ 256 / 2 ^ 256) = B * (Q - Q ^ 3 / 3 + Q ^ 5 / 5) := by
    field_simp; ring
  rw [e1] at hm
  have hT : arctan Q / π * 2 ^ (260 + d) = B * arctan Q := by rw [hB]; ring
  rw [hT]
  have hQ6 : Q ^ 6 ≤ 1 / 2 ^ 324 := by
    calc Q ^ 6 ≤ (1 / 2 ^ 54) ^ 6 := pow_le_pow_left₀ hQ0 hQ1 6
      _ = 1 / 2 ^ 324 := by norm_num
  have hs : |B * arctan Q - B * (Q - Q ^ 3 / 3 + Q ^ 5 / 5)| ≤ 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul, abs_of_pos hB0]
    have h1 := mul_le_mul_of_nonneg_left hat hB0.le
    have h2 : B * (2 * Q ^ 7) = 2 * (Q * B) * Q ^ 6 := by ring
    rw [h2] at h1
    have h3 := mul_le_mul hXu hQ6 (by positivity) (by positivity)
    nlinarith only [h1, h3]
  have hTM : |(a2tM D wa wb s : ℝ) - B * arctan Q| ≤ 45 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hm
    obtain ⟨b1, b2⟩ := abs_le.1 hs
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  refine ⟨hTM, ?_, ?_⟩
  · have hpl : Q - Q ^ 3 / 3 + Q ^ 5 / 5 ≥ Q * (1 - 1 / 2 ^ 100) := by
      have : Q ^ 2 ≤ 1 / 2 ^ 108 := by
        calc Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ hQ0 hQ1 2
          _ = 1 / 2 ^ 108 := by norm_num
      nlinarith only [this, hQ0, pow_nonneg hQ0 5]
    have : B * (Q - Q ^ 3 / 3 + Q ^ 5 / 5) ≥ Q * B * (1 - 1 / 2 ^ 100) := by
      nlinarith only [mul_le_mul_of_nonneg_left hpl hB0.le]
    have h : (2 : ℝ) ^ 257 < a2tM D wa wb s := by
      obtain ⟨a1, -⟩ := abs_le.1 hm
      nlinarith only [a1, this, hXl]
    exact_mod_cast h
  · have hpu : Q - Q ^ 3 / 3 + Q ^ 5 / 5 ≤ Q := by
      have : Q ^ 2 ≤ 1 := by nlinarith only [hQ0, hQ1]
      nlinarith only [this, pow_nonneg hQ0 3, mul_nonneg (pow_nonneg hQ0 3) hQ0]
    have : B * (Q - Q ^ 3 / 3 + Q ^ 5 / 5) ≤ Q * B := by
      nlinarith only [mul_le_mul_of_nonneg_left hpu hB0.le]
    have h : (a2tM D wa wb s : ℝ) < 2 ^ 260 := by
      obtain ⟨-, a2⟩ := abs_le.1 hm
      linarith only [a2, this, hXu]
    exact_mod_cast h

end

/-- `f = arctan(Q)/π`, `Q = P·2^-d`: what the tiny path approximates. -/
noncomputable def a2tF (wa wb s : ℕ) : ℝ :=
  arctan ((arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s) / π

/-- `N = ⌊M/2^j⌋` in `[2^256, 2^257)` puts `F` within `24·c` of `N·c`, `c = 2^(j - 260 - d)`. -/
private theorem out_core {M j d : ℕ} {F : ℝ} (hMT : |(M : ℝ) - F * 2 ^ (260 + d)| ≤ 45) (hj : 1 ≤ j)
    (hlo : 2 ^ (256 + j) ≤ M) (hhi : M < 2 ^ (257 + j)) :
    2 ^ 256 + M / 2 ^ j % 2 ^ 256 = M / 2 ^ j ∧
      |F - ((M / 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ ((j : ℤ) - 260 - d)| < 64 * (2 : ℝ) ^ ((j : ℤ) - 260 - d) := by
  have h1 : 2 ^ 256 ≤ M / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact hlo
  have h2 : M / 2 ^ j < 2 ^ 257 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hhi
  refine ⟨by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
  have l1 := nd_le2 M j
  have l2 := nd_gt2 M j
  set N := ((M / 2 ^ j : ℕ) : ℝ)
  have hc : (2 : ℝ) ^ ((j : ℤ) - 260 - d) = 2 ^ j / 2 ^ (260 + d) := by
    rw [show ((j : ℤ) - 260 - d) = (j : ℤ) - ((260 + d : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [hc]
  have hp : (0 : ℝ) < 2 ^ (260 + d) := by positivity
  have hj2 : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have e : F - N * (2 ^ j / 2 ^ (260 + d)) = (F * 2 ^ (260 + d) - N * 2 ^ j) / 2 ^ (260 + d) := by
    field_simp
  rw [e, abs_div, abs_of_pos hp, mul_div_assoc', div_lt_div_iff_of_pos_right hp]
  obtain ⟨a1, a2⟩ := abs_le.1 hMT
  rw [abs_lt]; constructor <;> linarith only [a1, a2, l1, l2, hj2]

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- **The tiny path's output**: `N = 2^256 + a2tRr` within `64·c` of `f`, `c = 2^(ie' - 2304)`, when
`ie' > 0`; `0 < f < 2^-1100` when `ie' = 0`. -/
theorem t_main (wa wb s : ℕ) (hd : 55 ≤ a2tD wa wb s) :
    a2tRr D wa wb s < 2 ^ 256 ∧
      (0 < a2tIE D wa wb s →
        |a2tF wa wb s - ((2 ^ 256 + a2tRr D wa wb s : ℕ) : ℝ) * (2 : ℝ) ^ ((a2tIE D wa wb s : ℤ) - 2304)| <
          64 * (2 : ℝ) ^ ((a2tIE D wa wb s : ℤ) - 2304)) ∧
      (a2tIE D wa wb s = 0 → 0 < a2tF wa wb s ∧ a2tF wa wb s < (2 : ℝ) ^ (-1100 : ℤ)) := by
  obtain ⟨hMT, hM1, hM2⟩ := t_M hD wa wb s hd
  have hMT' : |(a2tM D wa wb s : ℝ) - a2tF wa wb s * 2 ^ (260 + a2tD wa wb s)| ≤ 45 := hMT
  set M := a2tM D wa wb s with hMd
  set d := a2tD wa wb s with hdd
  have hRr : a2tRr D wa wb s < 2 ^ 256 := by
    unfold a2tRr; split_ifs <;> exact Nat.mod_lt _ (by positivity)
  refine ⟨hRr, ?_, ?_⟩
  · intro hIE
    have hH : a2tH D wa wb s = M / 2 ^ 256 := by
      show M / 2 ^ (32 * 8) % 2 ^ 32 = _
      exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    -- `j = 3 - k`
    obtain ⟨j, hj1, hlo, hhi, hR, hk⟩ : ∃ j, 1 ≤ j ∧ 2 ^ (256 + j) ≤ M ∧ M < 2 ^ (257 + j) ∧
        a2tRr D wa wb s = M / 2 ^ j % 2 ^ 256 ∧ a2tK D wa wb s + j = 3 := by
      have hR' : a2tRr D wa wb s = if M / 2 ^ 256 < 4 then M / 2 ^ 1 % 2 ^ 256
          else if M / 2 ^ 256 < 8 then M / 2 ^ 2 % 2 ^ 256 else M / 2 ^ 3 % 2 ^ 256 := by
        unfold a2tRr; rw [hH]
      have hK' : a2tK D wa wb s = (if M / 2 ^ 256 < 8 then 1 else 0) + (if M / 2 ^ 256 < 4 then 1 else 0) := by
        unfold a2tK; rw [hH]
      rw [hR', hK']
      by_cases h4 : M < 2 ^ 258
      · have a : M / 2 ^ 256 < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        have b : M / 2 ^ 256 < 8 := by omega
        refine ⟨1, le_rfl, by omega, by omega, ?_, ?_⟩ <;> simp only [a, b, ↓reduceIte, pow_one]
      by_cases h8 : M < 2 ^ 259
      · have a : ¬ M / 2 ^ 256 < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        have b : M / 2 ^ 256 < 8 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        refine ⟨2, by norm_num, by omega, by omega, ?_, ?_⟩ <;> simp only [a, b, ↓reduceIte]
      · have a : ¬ M / 2 ^ 256 < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        have b : ¬ M / 2 ^ 256 < 8 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        refine ⟨3, by norm_num, by omega, by omega, ?_, ?_⟩ <;> simp only [a, b, ↓reduceIte]
    obtain ⟨e1, e2⟩ := out_core hMT' hj1 hlo hhi
    have hIE' : (a2tIE D wa wb s : ℤ) - 2304 = (j : ℤ) - 260 - d := by
      have : a2tIE D wa wb s + d + a2tK D wa wb s = 2047 := by
        have h0 := hIE
        unfold a2tIE at h0 ⊢; rw [hdd] at hd ⊢; unfold a2tD at hd ⊢; omega
      omega
    rw [hIE', hR, e1]
    exact e2
  · intro hIE
    have hk : a2tK D wa wb s ≤ 2 := by unfold a2tK; split_ifs <;> omega
    have hd2 : 2045 ≤ d := by
      have h0 := hIE
      unfold a2tIE at h0; rw [hdd] at hd ⊢; unfold a2tD at hd ⊢; omega
    obtain ⟨a1, a2⟩ := abs_le.1 hMT'
    have hM1' : (2 : ℝ) ^ 257 < M := by exact_mod_cast hM1
    have hM2' : (M : ℝ) < 2 ^ 260 := by exact_mod_cast hM2
    have hp : (0 : ℝ) < 2 ^ (260 + d) := by positivity
    constructor
    · have : 0 < a2tF wa wb s * 2 ^ (260 + d) := by linarith only [a2, hM1']
      exact pos_of_mul_pos_left this hp.le
    · have h3 : a2tF wa wb s * 2 ^ (260 + d) < 2 ^ 261 := by linarith only [a1, hM2']
      have h4 : (2 : ℝ) ^ (-1100 : ℤ) * 2 ^ (260 + d) ≥ 2 ^ 261 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        calc (2 : ℝ) ^ (261 : ℤ) ≤ 2 ^ (-1100 + ((260 + d : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
          _ = _ := by norm_num
      exact lt_of_mul_lt_mul_right (h3.trans_le h4) hp.le

end

end Mathri.Atanpi
