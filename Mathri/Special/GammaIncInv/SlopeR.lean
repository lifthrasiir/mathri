/-
**The slope against the factor**: `|slp| = c(a)/M` for `M = F·exp(a·φ(x/a))`, `c(a) = x·p(x)·exp(a·φ(x/a)) = √a/(√(2π)·Γ*(a))`, which is at least
`0.367·√a` from `a = 1` on.
-/
module

public import Mathri.Special.GammaIncInv.Flow
public import Mathri.Special.GammaInc.Cmp
import Mathri.Real.Stirling
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Real FloatLib.Numerics

/-- `√a/(√(2π)·Γ*(a))`. -/
noncomputable def cof (a : ℝ) : ℝ := √a / √(2 * Real.pi) * Real.exp (-lnG a)

theorem cof_pos {a : ℝ} (ha : 0 < a) : 0 < cof a :=
  mul_pos (div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity))) (Real.exp_pos _)

theorem xdens_cof {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : x * dens a x = cof a * Real.exp (-(a * phi (x / a))) := by
  have h := dens_eq ha (div_pos hx ha)
  rw [show a * (x / a) = x by field_simp] at h
  have s := Real.sqrt_pos.2 ha
  have p := Real.sqrt_pos.2 (show 0 < 2 * Real.pi by have := Real.pi_pos; positivity)
  have q : a = √a * √a := (Real.mul_self_sqrt ha.le).symm
  rw [h]; unfold cof ee
  rw [Real.sqrt_mul (by have := Real.pi_pos; positivity)]
  field_simp
  rw [Real.sq_sqrt ha.le]

private theorem lnG_low {a : ℝ} (ha : 1 ≤ a) : 92 / 100 ≤ Real.exp (-lnG a) := by
  have a0 : 0 < a := by linarith only [ha]
  have h := (abs_le.1 (abs_stirE_le a0)).2
  have hD : stirD ≤ 1 / 100 := by
    unfold stirD
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have i0 : 0 < 1 / a ^ 3 := by positivity
  have p5 : 1 / a ^ 5 ≤ 1 / a ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha (by norm_num))
  have p7 : 1 / a ^ 7 ≤ 1 / a ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ha (by norm_num))
  have h2 : stirD / (7 * a ^ 7) = stirD / 7 * (1 / a ^ 7) := by field_simp
  have h2' : stirD / 7 * (1 / a ^ 7) ≤ 1 / 700 * (1 / a ^ 7) := mul_le_mul_of_nonneg_right (by linarith only [hD]) (by positivity)
  have h3 : 1 / (12 * a) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])
  have h4 : 1 / (1260 * a ^ 5) = 1 / 1260 * (1 / a ^ 5) := by field_simp
  have h5 : 0 ≤ 1 / (1680 * a ^ 7) := by positivity
  have h6 : 1 / (360 * a ^ 3) = 1 / 360 * (1 / a ^ 3) := by field_simp
  have e : lnG a = stirCorr a + stirE a := by unfold lnG stirE; ring
  have u : lnG a ≤ 1 / 12 := by rw [e]; unfold stirCorr; linarith only [h, h2, h2', h3, h4, h5, h6, p5, p7, i0]
  have k : (92 / 100 : ℝ) ^ 12 ≤ Real.exp (-lnG a) ^ 12 := by
    rw [← Real.exp_nat_mul]
    have := Real.exp_le_exp.2 (show (-1 : ℝ) ≤ ((12 : ℕ) : ℝ) * -lnG a by push_cast; linarith only [u])
    refine le_trans ?_ this
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le (by positivity : (0 : ℝ) ≤ (92 / 100) ^ 12)
    exact this.trans (by norm_num)
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le k

/-- `c(a) ≥ 0.367·√a`. -/
theorem cof_ge {a : ℝ} (ha : 1 ≤ a) : 367 / 1000 * √a ≤ cof a := by
  have s0 := Real.sqrt_nonneg a
  have p := Real.sqrt_pos.2 (show 0 < 2 * Real.pi by have := Real.pi_pos; positivity)
  have b2 : √(2 * Real.pi) ≤ 25067 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩
  have h := lnG_low ha
  unfold cof
  rw [show √a / √(2 * Real.pi) * Real.exp (-lnG a) = √a * Real.exp (-lnG a) / √(2 * Real.pi) by ring, le_div_iff₀ p]
  have k := mul_le_mul_of_nonneg_left b2 s0
  have k2 := mul_le_mul_of_nonneg_left h s0
  linarith only [k, k2, s0]

theorem abs_slp (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : |slp c a x| = x * dens a x / pqR c a x := by
  have P := pqR_pos c ha hx
  have D := mul_pos hx (dens_pos ha hx)
  unfold slp
  rw [abs_div, abs_of_pos P, abs_mul, abs_of_pos D]
  cases c <;> simp

theorem slp_cof (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : |slp c a x| * (Real.exp (a * phi (x / a)) * pqR c a x) = cof a := by
  have P := pqR_pos c ha hx
  rw [abs_slp c ha hx, xdens_cof ha hx, Real.exp_neg]
  have := Real.exp_pos (a * phi (x / a))
  field_simp

end Mathri.Special.GammaIncInv
