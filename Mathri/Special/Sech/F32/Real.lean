/-
Facts about `sech`, `csch` and `coth` that `Mathri.Special.Sech.F32.Kernel` uses: parity and sign, the ranges
next to `0` and at the ends, and a reciprocal computed from an approximation.
-/
module

public import Mathri.Special.Sech.Spec
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathri.Real.Exp2
import Mathri.Real.HypTiny
import Mathri.Real.Tanh
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Special.Sech

/-! ## Parity and sign -/

theorem sechR_abs (v : ℝ) : |sechR v| = sechR |v| := by
  unfold sechR; rw [Real.cosh_abs, abs_of_pos (inv_pos.2 (Real.cosh_pos v))]

theorem sechR_pos (v : ℝ) : 0 < sechR v := inv_pos.2 (Real.cosh_pos v)

/-- What an odd function, positive on the positive reals, gives. -/
theorem odd_facts {F : ℝ → ℝ} (ho : ∀ v, F (-v) = -F v) (hp : ∀ v, 0 < v → 0 < F v) {v : ℝ}
    (h0 : v ≠ 0) : |F v| = F |v| ∧ (F v < 0 ↔ v < 0) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have := hp (-v) (by linarith only [h])
    rw [ho] at this
    rw [abs_of_neg h, ho, abs_of_neg (by linarith only [this])]
    exact ⟨rfl, fun _ => h, fun _ => by linarith only [this]⟩
  · have := hp v h
    rw [abs_of_pos h, abs_of_pos this]
    exact ⟨rfl, fun h' => absurd h' (not_lt.2 this.le), fun h' => absurd h' (not_lt.2 h.le)⟩

theorem cschR_neg (v : ℝ) : cschR (-v) = -cschR v := by
  unfold cschR; rw [Real.sinh_neg, inv_neg]

theorem cothR_neg (v : ℝ) : cothR (-v) = -cothR v := by
  unfold cothR; rw [Real.tanh_neg, inv_neg]

theorem cschR_pos {v : ℝ} (h : 0 < v) : 0 < cschR v := inv_pos.2 (Real.sinh_pos_iff.2 h)

theorem tanh_pos' {v : ℝ} (h : 0 < v) : 0 < Real.tanh v := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos v)

theorem cothR_pos {v : ℝ} (h : 0 < v) : 0 < cothR v := inv_pos.2 (tanh_pos' h)

theorem tanh_lt_one' (v : ℝ) : Real.tanh v < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos v)]; exact Real.sinh_lt_cosh v

/-! ## Next to `0` -/

/-- `sech a` for `0 < a < 2^-13`. -/
theorem sech_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 13) :
    1 - 1 / 2 ^ 25 < sechR a ∧ sechR a < 1 := by
  have hc : 1 < Real.cosh a := Real.one_lt_cosh.2 h0.ne'
  have hs := Real.cosh_le_exp_half_sq a
  have h2 : a ^ 2 / 2 < 1 / 2 ^ 27 := by nlinarith only [h0, h1]
  have he : Real.exp (a ^ 2 / 2) ≤ 1 / (1 - a ^ 2 / 2) := by
    have := Real.add_one_le_exp (-(a ^ 2 / 2))
    rw [Real.exp_neg] at this
    have hp := Real.exp_pos (a ^ 2 / 2)
    rw [le_div_iff₀ (by linarith only [h2])]
    calc _ ≤ Real.exp (a ^ 2 / 2) * (Real.exp (a ^ 2 / 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith only [this]) hp.le
      _ = 1 := mul_inv_cancel₀ hp.ne'
  unfold sechR
  refine ⟨?_, inv_lt_one_of_one_lt₀ hc⟩
  have : 1 - a ^ 2 / 2 ≤ (Real.cosh a)⁻¹ := by
    rw [le_inv_comm₀ (by linarith only [h2]) (by linarith only [hc]), ← one_div]
    exact hs.trans he
  linarith only [this, h2]

/-- `csch a` lies just below `1/a` for `0 < a < 2^-26`. -/
theorem csch_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 26) :
    a⁻¹ * (1 - 1 / 2 ^ 50) < cschR a ∧ cschR a < a⁻¹ := by
  obtain ⟨s1, s2⟩ := Mathri.Real.sinh_tiny h0 (h1.trans (by norm_num))
  have hS : 0 < Real.sinh a := h0.trans s1
  unfold cschR
  refine ⟨?_, (inv_lt_inv₀ hS h0).2 s1⟩
  have h2 : a ^ 2 < 1 / 2 ^ 52 := by nlinarith only [h0, h1]
  have h3 : Real.sinh a ≤ a * (1 + 1 / 2 ^ 53) := by
    have : a ^ 3 / 2 = a * (a ^ 2 / 2) := by ring
    rw [this] at s2
    have := mul_le_mul_of_nonneg_left h2.le h0.le
    linarith only [s2, this]
  rw [inv_mul_eq_div, div_lt_iff₀ h0, ← div_eq_inv_mul, lt_div_iff₀ hS]
  calc (1 - 1 / 2 ^ 50) * Real.sinh a ≤ (1 - 1 / 2 ^ 50) * (a * (1 + 1 / 2 ^ 53)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = a * ((1 - 1 / 2 ^ 50) * (1 + 1 / 2 ^ 53)) := by ring
    _ < a := mul_lt_of_lt_one_right h0 (by norm_num)

/-- `tanh a < a` for `a > 0`, from `cosh a = 1 + 2·sinh²(a/2) > 1 + a²/2`. -/
theorem tanh_lt_self {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 4096) : Real.tanh a < a := by
  have hc : 1 + a ^ 2 / 2 < Real.cosh a := by
    have e : Real.cosh a = 1 + 2 * Real.sinh (a / 2) ^ 2 := by
      have := Real.cosh_two_mul (a / 2)
      rw [mul_div_cancel₀ a two_ne_zero, Real.cosh_sq] at this
      rw [this]; ring
    have hs := Real.self_lt_sinh_iff.2 (half_pos h0)
    have := pow_lt_pow_left₀ hs (half_pos h0).le two_ne_zero
    rw [e]; linarith only [this, show (a / 2) ^ 2 = a ^ 2 / 4 by ring]
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos a)]
  have h2 := (Mathri.Real.sinh_tiny h0 h1).2
  have h3 := mul_lt_mul_of_pos_left hc h0
  linarith only [h2, h3, show a * (1 + a ^ 2 / 2) = a + a ^ 3 / 2 by ring]

/-- `coth a` lies just above `1/a` for `0 < a < 2^-26`. -/
theorem coth_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 26) :
    a⁻¹ < cothR a ∧ cothR a < a⁻¹ * (1 + 1 / 2 ^ 50) := by
  have hT := tanh_pos' h0
  have ht : Real.tanh a < a := tanh_lt_self h0 (h1.trans (by norm_num))
  have t2 := (abs_le.1 (Mathri.Sinh.tanh_tiny (x := a)
    (by rw [abs_of_pos h0]; exact h1.le.trans (by norm_num)))).1
  rw [abs_of_pos h0] at t2
  unfold cothR
  refine ⟨(inv_lt_inv₀ h0 hT).2 ht, ?_⟩
  have h2 : a ^ 2 < 1 / 2 ^ 52 := by nlinarith only [h0, h1]
  have h3 : a * (1 - 1 / 2 ^ 53) ≤ Real.tanh a := by
    have : a ^ 3 / 2 = a * (a ^ 2 / 2) := by ring
    rw [this] at t2
    have := mul_le_mul_of_nonneg_left h2.le h0.le
    linarith only [t2, this]
  rw [inv_mul_eq_div, lt_div_iff₀ h0, ← div_eq_inv_mul, div_lt_iff₀ hT]
  calc a < a * ((1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 53)) := lt_mul_of_one_lt_right h0 (by norm_num)
    _ = (1 + 1 / 2 ^ 50) * (a * (1 - 1 / 2 ^ 53)) := by ring
    _ ≤ (1 + 1 / 2 ^ 50) * Real.tanh a := mul_le_mul_of_nonneg_left h3 (by norm_num)

/-! ## At the ends -/

set_option maxRecDepth 8000

private theorem exp_pow (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

/-- `sinh a > 2^150` for `a ≥ 105`. -/
theorem sinh_big {a : ℝ} (h : 105 ≤ a) : 2 ^ 150 < Real.sinh a := by
  have h1 := (exp_pow 105).trans (Real.exp_le_exp.2 (by push_cast; exact h))
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  rw [Real.sinh_eq]
  have h3 : (2 : ℝ) ^ 151 + 1 < 2.7182818283 ^ 105 := by norm_num
  have h4 := h3.trans_le h1
  rw [show (2 : ℝ) ^ 151 = 2 * 2 ^ 150 by norm_num] at h4
  clear h1 h3
  generalize (2 : ℝ) ^ 150 = c at *
  linarith only [h4, h2]

/-- `1 < coth a < 1 + 2^-24` for `a ≥ 9`. -/
theorem coth_big {a : ℝ} (h : 9 ≤ a) : 1 < cothR a ∧ cothR a < 1 + 1 / 2 ^ 24 := by
  have hT := tanh_pos' (v := a) (by linarith only [h])
  unfold cothR
  refine ⟨(one_lt_inv₀ hT).2 (tanh_lt_one' a), ?_⟩
  rw [inv_lt_comm₀ hT (by norm_num)]
  have h1 := (exp_pow 9).trans (Real.exp_le_exp.2 (by push_cast; exact h))
  have hE := Real.exp_pos a
  have hm : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hN := Real.exp_pos (-a)
  have h2 : (8100 : ℝ) < Real.exp a := lt_of_lt_of_le (by norm_num) h1
  have h3 : Real.exp (-a) < 1 / 8100 := by
    rw [lt_div_iff₀ (by norm_num)]
    calc Real.exp (-a) * 8100 < Real.exp (-a) * Real.exp a := mul_lt_mul_of_pos_left h2 hN
      _ = 1 := by rw [mul_comm]; exact hm
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos a), Real.sinh_eq, Real.cosh_eq]
  have e : (1 + 1 / 2 ^ 24 : ℝ)⁻¹ = 2 ^ 24 / (2 ^ 24 + 1) := by norm_num
  rw [e, div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
  have h4 : (2 ^ 25 + 1) * Real.exp (-a) < Real.exp a := by linarith only [h2, h3]
  linarith only [h4]

private theorem exp_shift (a : ℝ) :
    Real.exp a = 2 * 2 ^ 149 * Real.exp (a - 150 * Real.log 2) := by
  rw [Real.exp_sub, show 150 * Real.log 2 = ((150 : ℕ) : ℝ) * Real.log 2 by norm_num,
    Real.exp_nat_mul, Real.exp_log (by norm_num), show (2 : ℝ) ^ 150 = 2 * 2 ^ 149 by norm_num,
    mul_div_cancel₀ _ (by positivity)]

/-- `sinh a > 2^149` from the word `wMin` on. -/
theorem sinh_min {a : ℝ} (h : 13627829 / 131072 ≤ a) : 2 ^ 149 < Real.sinh a := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Hi : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Hi; push_cast; ring
  rw [hL] at l2
  have h1 := Real.add_one_le_exp (a - 150 * Real.log 2)
  have h2 : 1 / 2 ^ 20 ≤ a - 150 * Real.log 2 := by
    norm_num at l2 ⊢; linarith only [l2, h]
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h4 : 2 * 2 ^ 149 * (1 + 1 / 2 ^ 20) ≤ Real.exp a := by
    rw [exp_shift a]; exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
  have h5 : (2 : ℝ) ^ 20 < 2 ^ 149 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [Real.sinh_eq]
  clear h1 h2 l2 hL
  generalize (2 : ℝ) ^ 149 = c at *
  norm_num at h4 h5; linarith only [h4, h3, h5]

/-- `cosh a ≤ 2^149` below the word `wMin`. -/
theorem cosh_min {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 3406957 / 32768) : Real.cosh a ≤ 2 ^ 149 := by
  obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Lo; push_cast; ring
  rw [hL] at l1
  rw [← Real.cosh_abs]
  have hm : Real.cosh |a| ≤ Real.cosh (3406957 / 32768) := by
    rw [Real.cosh_abs]
    exact Real.cosh_le_cosh.2 (by rw [abs_of_nonneg h0, abs_of_pos (by norm_num)]; exact h)
  refine hm.trans ?_
  set b : ℝ := 3406957 / 32768 with hb
  have h2 : b - 150 * Real.log 2 ≤ -(1 / 2 ^ 21) := by
    rw [hb]; norm_num at l1 ⊢; linarith only [l1]
  have h1 : Real.exp (b - 150 * Real.log 2) ≤ 1 - 1 / 2 ^ 22 := by
    refine (Real.exp_le_exp.2 h2).trans ?_
    have := Real.add_one_le_exp (1 / 2 ^ 21 : ℝ)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) this).trans (by norm_num)
  have h3 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hb]; norm_num)
  have h4 : Real.exp b ≤ 2 * 2 ^ 149 * (1 - 1 / 2 ^ 22) := by
    rw [exp_shift b]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (2 : ℝ) ^ 22 < 2 ^ 149 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [Real.cosh_eq]
  clear h1 h2 l1 hL
  generalize (2 : ℝ) ^ 149 = c at *
  norm_num at h4 h5; linarith only [h4, h3, h5]

/-- `tanh a ≥ 2^-30` for `a ≥ 2^-28`. -/
theorem tanh_ge' {a : ℝ} (h : 1 / 2 ^ 28 ≤ a) : 1 / 2 ^ 30 ≤ Real.tanh a := by
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  have hs : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 h0.le
  have hc : Real.cosh a ≤ 1 + Real.sinh a := by
    rw [← sub_le_iff_le_add, Real.cosh_sub_sinh]
    exact Real.exp_le_one_iff.2 (by linarith only [h0])
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos a)]
  norm_num at h ⊢; linarith only [h, hs, hc]

/-- `tanh a ≥ 2^-30` for `a ≥ 2^-26`. -/
theorem tanh_ge {a : ℝ} (h : 1 / 2 ^ 26 ≤ a) : 1 / 2 ^ 30 ≤ Real.tanh a :=
  tanh_ge' (le_trans (by norm_num) h)

/-! ## The reciprocal of an approximation -/

/-- `y ≈ 1/S`, `S ≈ s`, each within `2^-52` relatively: `y` is within `2^-50/|s|` of `1/s`. -/
theorem recip_err {s S y : ℝ} (hs : s ≠ 0) (h1 : |S - s| ≤ 1 / 2 ^ 52 * |s|)
    (h2 : |y - 1 / S| ≤ 1 / 2 ^ 52 * |1 / S|) : S ≠ 0 ∧ |y - s⁻¹| ≤ 1 / 2 ^ 50 * |s⁻¹| := by
  have hs0 : 0 < |s| := abs_pos.2 hs
  have h3 : |s| * (1 - 1 / 2 ^ 52) ≤ |S| := by
    have := abs_sub_abs_le_abs_sub s S
    rw [abs_sub_comm] at this; linarith only [this, h1]
  have hS0 : 0 < |S| := lt_of_lt_of_le (mul_pos hs0 (by norm_num)) h3
  have hS : S ≠ 0 := abs_pos.1 hS0
  refine ⟨hS, ?_⟩
  have hi : |1 / S| ≤ |s⁻¹| * (1 + 1 / 2 ^ 51) := by
    rw [abs_div, abs_one, abs_inv, div_le_iff₀ hS0]
    calc (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) * (1 - 1 / 2 ^ 52) := by norm_num
      _ = |s|⁻¹ * (1 + 1 / 2 ^ 51) * (|s| * (1 - 1 / 2 ^ 52)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hd : |1 / S - s⁻¹| ≤ 1 / 2 ^ 52 * |1 / S| := by
    have e : 1 / S - s⁻¹ = -((S - s) * (1 / S) * s⁻¹) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_mul]
    calc |S - s| * |1 / S| * |s⁻¹| ≤ 1 / 2 ^ 52 * |s| * |1 / S| * |s⁻¹| := by gcongr
      _ = 1 / 2 ^ 52 * |1 / S| * (|s| * |s⁻¹|) := by ring
      _ = 1 / 2 ^ 52 * |1 / S| := by rw [abs_inv, mul_inv_cancel₀ hs0.ne', mul_one]
  have ht := abs_sub_le y (1 / S) s⁻¹
  have hp : 0 ≤ |s⁻¹| := abs_nonneg _
  linarith only [ht, h2, hd, hi, hp]

end Mathri.Special.Sech
