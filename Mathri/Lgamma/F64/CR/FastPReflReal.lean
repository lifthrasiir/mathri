/-
The real-analysis facts of the reflection path of the lgamma fast model: the reflection formula for
`log |Γ|` and how far `log |Γ(-y)|` is from zero.
-/
module

public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastPStirTop
import Mathri.Tgamma.F64.NegLog

@[expose] public section

namespace Mathri.Lgamma

/-- **The reflection for `log |Γ|`**: `-y = n + t`. -/
theorem lgam_reflY {y t : ℝ} {n : ℤ} (hx : -y = n + t) (ht0 : t ≠ 0) (ht : |t| ≤ 1 / 2)
    (hy : 0 < y) :
    lgam (-y) = Real.log (Real.Gamma (1 + t)) + Real.log (Real.Gamma (1 - t)) - Real.log |t| -
      Real.log y - Real.log (Real.Gamma y) := by
  have tb := abs_le.1 ht
  have p1 : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith only [tb.1])
  have p2 : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos (by linarith only [tb.2])
  have p3 : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have h := Mathri.Tgamma.gamma_refl hx ht0 (lt_of_le_of_lt ht (by norm_num)) hy
  unfold lgam
  have a0 : 0 < |t| := abs_pos.2 ht0
  have e : |Real.Gamma (-y)| =
      Real.Gamma (1 + t) * Real.Gamma (1 - t) / (|t| * (y * Real.Gamma y)) := by
    rw [h, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (mul_pos p1 p2), abs_mul, abs_of_pos (mul_pos hy p3)]
  rw [e, Real.log_div (mul_pos p1 p2).ne' (mul_pos a0 (mul_pos hy p3)).ne',
    Real.log_mul p1.ne' p2.ne', Real.log_mul a0.ne' (mul_pos hy p3).ne',
    Real.log_mul hy.ne' p3.ne']
  ring

private theorem gamma_half_range {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 3 / 2) :
    Real.Gamma s ≤ 2 := by
  have pi2 : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_four
    linarith only [this]
  have g1 : Real.Gamma (1 / 2) ≤ 2 := by rw [Real.Gamma_one_half_eq]; exact pi2
  have g3 : Real.Gamma (3 / 2) ≤ 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have := Real.sqrt_nonneg Real.pi
    linarith only [this, pi2]
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1 / 2) (y := 3 / 2) (z := s)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) ⟨h1, h2⟩
  exact h.trans (max_le g1 g3)

private theorem cells_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.log (Real.Gamma (1 + t)) + Real.log (Real.Gamma (1 - t)) ≤ 139 / 100 := by
  have tb := abs_le.1 ht
  have l : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ 3 / 2 → Real.log (Real.Gamma s) ≤ Real.log 2 :=
    fun s h1 h2 => Real.log_le_log (Real.Gamma_pos_of_pos (lt_of_lt_of_le (by norm_num) h1))
      (gamma_half_range h1 h2)
  have a := l (1 + t) (by linarith only [tb.1]) (by linarith only [tb.2])
  have b := l (1 - t) (by linarith only [tb.2]) (by linarith only [tb.1])
  have := Real.log_two_lt_d9
  linarith only [a, b, this]

private theorem lg17 {y : ℝ} (hy : 17 ≤ y) : 30 ≤ Real.log (Real.Gamma y) := by
  have e : Real.Gamma 17 = 20922789888000 := by
    rw [show (17 : ℝ) = ((16 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have m : Real.Gamma 17 ≤ Real.Gamma y :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2 : ℝ) ≤ 17)
      (by linarith only [hy] : (2 : ℝ) ≤ y) hy
  rw [e] at m
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) m)]
  refine le_trans ?_ m
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 30 = Real.exp 1 ^ 30 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 30
  exact h3.trans (by norm_num)

private theorem lg_stir {y : ℝ} (hy : 2 ≤ y) :
    (y - 1 / 2) * Real.log y - y + 61 / 100 ≤ Real.log (Real.Gamma y) ∧
      Real.log (Real.Gamma y) ≤ (y - 1 / 2) * Real.log y - y + 3 := by
  have h := abs_le.1 (stir_near hy)
  unfold Mathri.Real.stirMain at h
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have lo : 1 ≤ Real.log (2 * Real.pi) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith only [this, p3]
  have l6 : Real.log 6 ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith only [p3])
  have l6' : 172 / 100 ≤ Real.log 6 := by
    have b : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have c : Real.log (4 / 3) = Real.log 8 - Real.log 6 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have d := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have e := Real.log_two_gt_d9
    linarith only [b, c, d, e]
  have hi : Real.log (2 * Real.pi) ≤ 3 := by
    have a : Real.log (2 * Real.pi) ≤ Real.log (2 ^ 3) :=
      Real.log_le_log (by positivity) (by norm_num; linarith only [p4])
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, this]
  exact ⟨by linarith only [h.1, l6, l6'], by linarith only [h.2, hi]⟩

/-- `0 ≤ log Γ(y) ≤ 37y` for `17 ≤ y < 2^52`. -/
theorem lg_range {y : ℝ} (hy : 17 ≤ y) (hy2 : y ≤ 2 ^ 52) :
    0 ≤ Real.log (Real.Gamma y) ∧ Real.log (Real.Gamma y) ≤ 37 * y := by
  refine ⟨le_trans (by norm_num) (lg17 hy), ?_⟩
  have y0 : 0 < y := by linarith only [hy]
  have h := (lg_stir (le_trans (by norm_num) hy)).2
  have ly : Real.log y ≤ 37 := by
    have a := Real.log_le_log y0 hy2
    rw [Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, this]
  have ly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have m := mul_le_mul (show y - 1 / 2 ≤ y by linarith only []) ly ly0 y0.le
  linarith only [h, m, hy]

/-- Away from the zeros: with `|t| ≥ y·2^-53`, `log |Γ(-y)| ≤ -3/5`, and `≤ -y/2` from `y = 80`. -/
theorem lgam_refl_far {y t : ℝ} {n : ℤ} (hx : -y = n + t) (ht : |t| ≤ 1 / 2) (hy : 35 / 2 ≤ y)
    (htl : y / 2 ^ 53 ≤ |t|)
    (hn : |t| < 1 / 2 ^ 20 → 18 - 1 / 2 ^ 20 ≤ y) :
    lgam (-y) ≤ -(3 / 5) ∧ (80 ≤ y → lgam (-y) ≤ -(y / 2)) := by
  have y0 : 0 < y := by linarith only [hy]
  have a0 : 0 < |t| := lt_of_lt_of_le (div_pos y0 (by positivity)) htl
  have e := lgam_reflY hx (abs_pos.1 a0) ht y0
  have c := cells_le ht
  have lt : Real.log y - 53 * Real.log 2 ≤ Real.log |t| := by
    have a := Real.log_le_log (div_pos y0 (by positivity)) htl
    rw [Real.log_div y0.ne' (by positivity), Real.log_pow] at a
    push_cast at a
    exact a
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have g := lg17 (show (17 : ℝ) ≤ y by linarith only [hy])
  have s := (lg_stir (show (2 : ℝ) ≤ y by linarith only [hy])).1
  have l16 : 4 * Real.log 2 ≤ Real.log y := by
    have a := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show 16 ≤ y by linarith only [hy])
    rwa [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at a
  constructor
  · rcases le_or_gt (1 / 2 ^ 20) |t| with big | small
    · have a := Real.log_le_log (by positivity) big
      rw [one_div, Real.log_inv, Real.log_pow] at a
      push_cast at a
      linarith only [e, c, a, g, l16, l2, l2']
    · have y18 := hn small
      have l18 : 2883 / 1000 ≤ Real.log y := by
        have a := Real.log_le_log (by norm_num : (0 : ℝ) < 17999 / 1000)
          (show 17999 / 1000 ≤ y by
            refine le_trans ?_ y18; norm_num)
        have b : Real.log (17999 / 1000) = 4 * Real.log 2 + Real.log (17999 / 16000) := by
          rw [show (17999 / 1000 : ℝ) = 2 ^ 4 * (17999 / 16000) by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          norm_num
        have d := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 17999 / 16000 by norm_num)
        norm_num at d
        linarith only [a, b, d, l2']
      have m := mul_le_mul_of_nonneg_left l18 (show (0 : ℝ) ≤ y + 3 / 2 by linarith only [hy])
      have y9 : 17999 / 1000 ≤ y := le_trans (by norm_num) y18
      linarith only [e, c, lt, s, m, y9, l2]
  · intro h80
    have l64 : 6 * Real.log 2 ≤ Real.log y := by
      have a := Real.log_le_log (by norm_num : (0 : ℝ) < 64) (show 64 ≤ y by linarith only [h80])
      rwa [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow] at a
    have m := mul_le_mul_of_nonneg_left l64 (show (0 : ℝ) ≤ y + 3 / 2 by linarith only [hy])
    have m' := mul_le_mul_of_nonneg_left l2'.le (show (0 : ℝ) ≤ 6 * (y + 3 / 2) by
      linarith only [hy])
    linarith only [e, c, lt, s, m, m', h80, l2]

end Mathri.Lgamma
