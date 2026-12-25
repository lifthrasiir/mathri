/-
How small `|sin x·cos x|` can be against `|x|` for a binary64 `1 ≤ |x| < 2^30`: at least
`19/32·2^-83·|x|` (`sc_lower_rel`), the distance of `2x` to the nonzero multiples of π taken binade by
binade, where `d1_sin_lower` and `d1_cos_lower` take one absolute bound for all binades. The
Cody–Waite reduction errs in proportion to `|x|`, so this bounds its error relatively. Below `2^20` the
bound is `15/32·2^-73·|x|` (`sc_lower_rel20`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.PiDistHCert
import Mathri.F32.PiDist
import Mathri.Real.PiBounds
-- for the private `dist_of_binade`, the bound of one binade, whose module has too many dependents
-- to change
import all Mathri.F64.PiDist

@[expose] public section

namespace Mathri.Sin

open Mathri.F64

set_option exponentiation.threshold 2000

private def relRow (i : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ := PiDistHCert.rows.getD i (0, 0, 0, 0, 0)

set_option maxRecDepth 100000 in
private theorem relRows_ok : (List.range 30).all (fun i => decide ((relRow i).1 = (i : ℤ) + 1) &&
    binadeOK Mathri.Real.piLo270 Mathri.Real.piHi270
      (31 / 32 * Mathri.F32.pow2Q ((i : ℤ) + 1 - 82)) (relRow i)) = true := by
  decide +kernel

/-- `|y - kπ| ≥ 31/32·2^-83·|y|` for `k ≠ 0` and `2 ≤ |y| < 2^31`. -/
private theorem dist_rel {y : ℝ} (hy : OnGrid y) (hlo : 2 ≤ |y|) (hhi : |y| < 2 ^ 31) (k : ℤ)
    (hk : k ≠ 0) : 31 / 32 / 2 ^ 83 * |y| ≤ |y - k * Real.pi| := by
  have h0 : 0 < |y| := by linarith only [hlo]
  obtain ⟨E, hE, hE1⟩ : ∃ E : ℤ, (2 : ℝ) ^ E ≤ |y| ∧ |y| < 2 ^ (E + 1) :=
    ⟨Int.log 2 |y|, by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) h0,
      by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |y|⟩
  have h1 : 1 ≤ E := by
    have : (2 : ℝ) ^ (1 : ℤ) < 2 ^ (E + 1) := by rw [zpow_one]; exact lt_of_le_of_lt hlo hE1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have h2 : E < 31 := by
    have : (2 : ℝ) ^ E < 2 ^ (31 : ℤ) := lt_of_le_of_lt hE (by exact_mod_cast hhi)
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨i, hi⟩ : ∃ i : ℕ, E = (i : ℤ) + 1 := ⟨(E - 1).toNat, by omega⟩
  have hrow := List.all_eq_true.1 relRows_ok i (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hr1, hr2⟩ := hrow
  have h := dist_of_binade Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 hr2 hy (by rw [hr1, ← hi]; exact hE)
    (by rw [hr1, ← hi]; exact hE1) k hk
  refine le_trans ?_ h
  push_cast
  rw [Mathri.F32.pow2Q_cast, ← hi, show E - 82 = (E + 1) - 83 by ring, zpow_sub₀ (by norm_num) (E + 1)]
  rw [show (2 : ℝ) ^ (83 : ℤ) = 2 ^ 83 by norm_num]
  have := hE1.le
  linarith only [this]

/-- **`|sin x·cos x|` against `|x|`.** -/
theorem sc_lower_rel {x : ℝ} (hx : OnGrid x) (hlo : 1 ≤ |x|) (hhi : |x| < 2 ^ 30) :
    19 / 32 / 2 ^ 83 * |x| ≤ |Real.sin x| * |Real.cos x| := by
  have hpi := Real.pi_pos
  have hy : OnGrid (2 * x) := by
    obtain ⟨m, e, rfl, hm, he⟩ := hx
    exact ⟨m, e + 1, by rw [zpow_add₀ (by norm_num), zpow_one]; ring, hm, by omega⟩
  have hya : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
  -- the nearest multiple
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |2 * x - k * Real.pi| ≤ Real.pi / 2 := by
    refine ⟨round (2 * x / Real.pi), ?_⟩
    have h := abs_sub_round (2 * x / Real.pi)
    have e : 2 * x - round (2 * x / Real.pi) * Real.pi =
        (2 * x / Real.pi - round (2 * x / Real.pi)) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    linarith only [mul_le_mul_of_nonneg_right h hpi.le]
  have hd : 31 / 32 / 2 ^ 83 * |2 * x| ≤ |2 * x - k * Real.pi| := by
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul, sub_zero]
      have := abs_nonneg (2 * x); linarith only [this]
    · exact dist_rel hy (by rw [hya]; linarith only [hlo]) (by rw [hya]; linarith only [hhi]) k hk0
  have hj := Real.mul_abs_le_abs_sin hk
  have hs : |Real.sin (2 * x - k * Real.pi)| = |Real.sin (2 * x)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs, Real.sin_two_mul, abs_mul, abs_mul, abs_two] at hj
  rw [hya] at hd
  have h2p : 63 / 100 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hpi]; linarith only [Real.pi_lt_d2]
  have h3 := mul_le_mul h2p hd (by positivity) (by positivity)
  linarith only [hj, h3, abs_nonneg x]

/-! ## Below `2^20` -/

set_option maxRecDepth 100000 in
private theorem relRows20_ok : (List.range 20).all (fun i => decide ((relRow i).1 = (i : ℤ) + 1) &&
    binadeOK Mathri.Real.piLo270 Mathri.Real.piHi270
      (3 / 4 * Mathri.F32.pow2Q ((i : ℤ) + 1 - 72)) (relRow i)) = true := by
  decide +kernel

/-- `|y - kπ| ≥ 3/4·2^-73·|y|` for `k ≠ 0` and `2 ≤ |y| < 2^21`. -/
private theorem dist_rel20 {y : ℝ} (hy : OnGrid y) (hlo : 2 ≤ |y|) (hhi : |y| < 2 ^ 21) (k : ℤ)
    (hk : k ≠ 0) : 3 / 4 / 2 ^ 73 * |y| ≤ |y - k * Real.pi| := by
  have h0 : 0 < |y| := by linarith only [hlo]
  obtain ⟨E, hE, hE1⟩ : ∃ E : ℤ, (2 : ℝ) ^ E ≤ |y| ∧ |y| < 2 ^ (E + 1) :=
    ⟨Int.log 2 |y|, by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) h0,
      by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |y|⟩
  have h1 : 1 ≤ E := by
    have : (2 : ℝ) ^ (1 : ℤ) < 2 ^ (E + 1) := by rw [zpow_one]; exact lt_of_le_of_lt hlo hE1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have h2 : E < 21 := by
    have : (2 : ℝ) ^ E < 2 ^ (21 : ℤ) := lt_of_le_of_lt hE (by exact_mod_cast hhi)
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨i, hi⟩ : ∃ i : ℕ, E = (i : ℤ) + 1 := ⟨(E - 1).toNat, by omega⟩
  have hrow := List.all_eq_true.1 relRows20_ok i (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hr1, hr2⟩ := hrow
  have h := dist_of_binade Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 hr2 hy (by rw [hr1, ← hi]; exact hE)
    (by rw [hr1, ← hi]; exact hE1) k hk
  refine le_trans ?_ h
  push_cast
  rw [Mathri.F32.pow2Q_cast, ← hi, show E - 72 = (E + 1) - 73 by ring, zpow_sub₀ (by norm_num) (E + 1)]
  rw [show (2 : ℝ) ^ (73 : ℤ) = 2 ^ 73 by norm_num]
  have := hE1.le
  linarith only [this]

/-- **`|sin x·cos x|` against `|x|`** below `2^20`. -/
theorem sc_lower_rel20 {x : ℝ} (hx : OnGrid x) (hlo : 1 ≤ |x|) (hhi : |x| < 2 ^ 20) :
    15 / 32 / 2 ^ 73 * |x| ≤ |Real.sin x| * |Real.cos x| := by
  have hpi := Real.pi_pos
  have hy : OnGrid (2 * x) := by
    obtain ⟨m, e, rfl, hm, he⟩ := hx
    exact ⟨m, e + 1, by rw [zpow_add₀ (by norm_num), zpow_one]; ring, hm, by omega⟩
  have hya : |2 * x| = 2 * |x| := by rw [abs_mul, abs_two]
  -- the nearest multiple
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |2 * x - k * Real.pi| ≤ Real.pi / 2 := by
    refine ⟨round (2 * x / Real.pi), ?_⟩
    have h := abs_sub_round (2 * x / Real.pi)
    have e : 2 * x - round (2 * x / Real.pi) * Real.pi =
        (2 * x / Real.pi - round (2 * x / Real.pi)) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    linarith only [mul_le_mul_of_nonneg_right h hpi.le]
  have hd : 3 / 4 / 2 ^ 73 * |2 * x| ≤ |2 * x - k * Real.pi| := by
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul, sub_zero]
      have := abs_nonneg (2 * x); linarith only [this]
    · exact dist_rel20 hy (by rw [hya]; linarith only [hlo]) (by rw [hya]; linarith only [hhi]) k hk0
  have hj := Real.mul_abs_le_abs_sin hk
  have hs : |Real.sin (2 * x - k * Real.pi)| = |Real.sin (2 * x)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs, Real.sin_two_mul, abs_mul, abs_mul, abs_two] at hj
  rw [hya] at hd
  have h2p : 63 / 100 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hpi]; linarith only [Real.pi_lt_d2]
  have h3 := mul_le_mul h2p hd (by positivity) (by positivity)
  linarith only [hj, h3, abs_nonneg x]

end Mathri.Sin
