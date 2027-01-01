/-
`1 + H = v ∏_{i<8} (1 + a/(b+i)) = (1 + e)(1 + P)` of the logarithmic form in real numbers: `P ≤ 7 a` (`pr7_le`), and what an error of `H` is relative to
`a (1 + H)` (`eta_le`).
-/
module

public import Mathri.Special.BetaincInv.LogForm
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

set_option exponentiation.threshold 2000

variable {a b : ℝ}

private theorem fac_step {A c a t i : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (h1 : 1 ≤ A) (h : A ≤ 1 + c * a) (c0 : 0 ≤ c) (i0 : 0 < i) (ht : i ≤ t) :
    1 ≤ A * (1 + a / t) ∧ A * (1 + a / t) ≤ 1 + (c + (1 + c) / i) * a := by
  have q0 : 0 ≤ a / t := div_nonneg a0 (i0.le.trans ht)
  have q1 : a / t ≤ a / i := div_le_div_of_nonneg_left a0 i0 ht
  refine ⟨one_le_mul_of_one_le_of_one_le h1 (by linarith only [q0]), ?_⟩
  have ca := mul_nonneg c0 a0
  have m := mul_le_mul h (by linarith only [q1] : 1 + a / t ≤ 1 + a / i) (by linarith only [q0]) (by linarith only [ca])
  refine m.trans ?_
  have k : c * a * (a / i) ≤ c * (a / i) := by
    have : a * (c * (a / i)) ≤ 1 * (c * (a / i)) := mul_le_mul_of_nonneg_right a1 (by positivity)
    linarith only [this]
  have e : (1 + c) / i * a = a / i + c * (a / i) := by ring
  linarith only [k, e]

/-- `P` is of the size of `a`. -/
theorem pr7_le (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) : 0 ≤ (1 + a / b)⁻¹ * prS a b 8 - 1 ∧ (1 + a / b)⁻¹ * prS a b 8 - 1 ≤ 7 * a := by
  have h : (1 + a / b)⁻¹ * (1 + a / b) = 1 := inv_mul_cancel₀ (by positivity)
  have e : prS a b 8 = (1 + a / b) * (1 * (1 + a / (b + 1)) * (1 + a / (b + 2)) * (1 + a / (b + 3)) * (1 + a / (b + 4)) * (1 + a / (b + 5)) *
      (1 + a / (b + 6)) * (1 + a / (b + 7))) := by
    simp only [prS]; push_cast; ring
  rw [e, ← mul_assoc, h, one_mul]
  obtain ⟨l1, u1⟩ := fac_step (A := 1) (c := 0) (t := b + 1) (i := 1) a0.le a1 le_rfl (by linarith only) le_rfl (by norm_num) (by linarith only [b0])
  obtain ⟨l2, u2⟩ := fac_step (t := b + 2) (i := 2) a0.le a1 l1 u1 (by norm_num) (by norm_num) (by linarith only [b0])
  obtain ⟨l3, u3⟩ := fac_step (t := b + 3) (i := 3) a0.le a1 l2 u2 (by norm_num) (by norm_num) (by linarith only [b0])
  obtain ⟨l4, u4⟩ := fac_step (t := b + 4) (i := 4) a0.le a1 l3 u3 (by norm_num) (by norm_num) (by linarith only [b0])
  obtain ⟨l5, u5⟩ := fac_step (t := b + 5) (i := 5) a0.le a1 l4 u4 (by norm_num) (by norm_num) (by linarith only [b0])
  obtain ⟨l6, u6⟩ := fac_step (t := b + 6) (i := 6) a0.le a1 l5 u5 (by norm_num) (by norm_num) (by linarith only [b0])
  obtain ⟨l7, u7⟩ := fac_step (t := b + 7) (i := 7) a0.le a1 l6 u6 (by norm_num) (by norm_num) (by linarith only [b0])
  norm_num at u7
  exact ⟨by linarith only [l7], by linarith only [u7]⟩

/-- `log` against the argument, on both sides of 1. -/
private theorem e_log {e : ℝ} (h : 0 < 1 + e) : 0 ≤ e ∧ e / (1 + e) ≤ Real.log (1 + e) ∨ e < 0 ∧ -e ≤ -Real.log (1 + e) := by
  rcases le_or_gt 0 e with c | c
  · refine .inl ⟨c, ?_⟩
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h)
    rw [Real.log_inv] at this
    have k : (1 + e)⁻¹ - 1 = -(e / (1 + e)) := by field_simp; ring
    linarith only [this, k]
  · exact .inr ⟨c, by linarith only [Real.log_le_sub_one_of_pos h]⟩

/-- **The error of `H`** relative to `1 + H`: `e = a v/b - w`, its error `ε`. -/
theorem eta_le {v e P ε Δ X κ : ℝ} (a0 : 1 / 2 ^ 330 ≤ a) (a1 : a ≤ 1) (b0 : 1 / 2 ^ 330 ≤ b) (v0 : 0 < v) (v1 : v ≤ 1) (ab : 1 / 2 ^ 422 ≤ a * b) (he : e = (a * v - b * (1 - v)) / b)
    (P0 : 0 ≤ P) (P1 : P ≤ 7 * a) (hX : X = (1 + e) * (1 + P)) (X0 : 12 / 25 ≤ X) (hκ : κ = 1 / (a + b))
    (hε : ε ≤ 1 / 2 ^ 95 * |e| + 11 / 10 / 2 ^ 155 * ((a * v + b * (1 - v)) / b) + 1 / 2 ^ 488 / b)
    (hΔ : Δ ≤ (1 + P) * ε + 1 / 2 ^ 92 * ((1 + |e|) * P + |e|) + 1 / 2 ^ 500) :
    Δ ≤ a * X * (1 / 2 ^ 153 * κ + 1 / 2 ^ 60 + 1 / 2 ^ 84 * (|Real.log X| / a)) := by
  have A0 : 0 < a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < b := lt_of_lt_of_le (by positivity) b0
  have w0 : 0 ≤ 1 - v := by linarith only [v1]
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + e := ⟨_, rfl⟩
  have hs2 : s = v * (a + b) / b := by rw [hs, he]; field_simp; ring
  have s0 : 0 < s := by rw [hs2]; positivity
  have X0' : 0 < X := by linarith only [X0]
  have hX' : X = s * (1 + P) := by rw [hX, hs]
  have sX : s ≤ X := by rw [hX']; exact le_mul_of_one_le_right s0.le (by linarith only [P0])
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κa : κ * a ≤ 1 := by rw [hκ, one_div, ← div_eq_inv_mul, div_le_one (by positivity)]; linarith only [B0]
  have κb : κ * b ≤ 1 := by rw [hκ, one_div, ← div_eq_inv_mul, div_le_one (by positivity)]; linarith only [A0]
  obtain ⟨z, hz⟩ : ∃ z, z = |Real.log X| / a := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have za : z * a = |Real.log X| := by rw [hz, div_mul_cancel₀ _ A0.ne']
  rw [← hz]
  obtain ⟨u, hu⟩ : ∃ u, u = a * s := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  -- `1 ≤ s (2.1 + 15 a)`
  have s1 : 1 ≤ s * (21 / 10 + 15 * a) := by
    have := mul_le_mul_of_nonneg_left (show 1 + P ≤ 1 + 7 * a by linarith only [P1]) s0.le
    have sa := mul_pos s0 A0
    linarith only [this, hX', X0, sa, s0]
  have s2 : 1 ≤ s * 18 := s1.trans (by have := mul_le_mul_of_nonneg_left a1 s0.le; linarith only [this, s0])
  have LX : Real.log X = Real.log s + Real.log (1 + P) := by rw [hX', Real.log_mul s0.ne' (by linarith only [P0])]
  have lP : Real.log (1 + P) ≤ 7 * a := by have := Real.log_le_sub_one_of_pos (show 0 < 1 + P by linarith only [P0]); linarith only [this, P1]
  have lP0 : 0 ≤ Real.log (1 + P) := Real.log_nonneg (by linarith only [P0])
  have E : |e| ≤ u * (18 * z + 126) := by
    have eu : u * (18 * z + 126) = s * 18 * (z * a + 7 * a) := by rw [hu]; ring
    rw [eu, za]
    have k : 0 ≤ |Real.log X| + 7 * a := by positivity
    rcases e_log (e := e) (by rw [← hs]; exact s0) with ⟨c, h⟩ | ⟨c, h⟩
    · rw [abs_of_nonneg c]
      rw [← hs, div_le_iff₀ s0] at h
      have := le_abs_self (Real.log X)
      have m := mul_le_mul_of_nonneg_right (show Real.log s ≤ |Real.log X| + 7 * a by linarith only [this, LX, lP0, A0]) s0.le
      have := mul_nonneg s0.le k
      linarith only [h, m, this]
    · rw [abs_of_neg c]
      rw [← hs] at h
      have := neg_abs_le (Real.log X)
      have m := mul_le_mul_of_nonneg_right s2 k
      linarith only [h, m, this, LX, lP]
  have e0 := abs_nonneg e
  -- `(a v + b w)/b`
  have Mb : (a * v + b * (1 - v)) / b ≤ u * (31 / 10 * κ + 15) + |e| := by
    have h1 : (a * v + b * (1 - v)) / b = u * κ + (κ * a - κ * b * e) := by rw [hu, hκ, hs2, he]; field_simp; ring
    have h2 : -(κ * b * e) ≤ |e| := by
      have := mul_le_mul_of_nonneg_right κb e0
      have q := neg_abs_le (κ * b * e)
      rw [abs_mul, abs_of_pos (mul_pos κ0 B0)] at q
      linarith only [this, q]
    have h3 := mul_le_mul_of_nonneg_left s1 (mul_pos κ0 A0).le
    have h4 := mul_le_mul_of_nonneg_right κa (mul_pos s0 A0).le
    have h5 : κ * a * (s * (21 / 10 + 15 * a)) = u * (21 / 10 * κ) + 15 * (κ * a * (s * a)) := by rw [hu]; ring
    rw [h5] at h3
    rw [h1]
    linarith only [h2, h3, h4, hu]
  have T1 : 1 / 2 ^ 488 / b ≤ u * (18 / 2 ^ 66) := by
    rw [div_le_iff₀ B0]
    have m := mul_le_mul ab s2 (by norm_num) (by positivity)
    have : u * (18 / 2 ^ 66) * b = 1 / 2 ^ 66 * (a * b * (s * 18)) := by rw [hu]; ring
    rw [this]
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left m (by positivity))
  have T2 : (1 : ℝ) / 2 ^ 500 ≤ u * (1 / 2 ^ 160) := by
    have m := mul_le_mul a0 s2 (by norm_num) A0.le
    have : u * (1 / 2 ^ 160) = 1 / 2 ^ 160 / 18 * (a * (s * 18)) := by rw [hu]; ring
    rw [this]
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left m (by positivity))
  have uz := mul_nonneg u0.le z0
  have uκ := mul_nonneg u0.le κ0.le
  have eps : ε ≤ u * (1 / 2 ^ 153 * κ + 1 / 2 ^ 61 + 1 / 2 ^ 86 * z) - u * (1 / 2 ^ 157 * κ) := by linarith only [hε, E, Mb, T1, uz, uκ, u0]
  have rest : 1 / 2 ^ 92 * ((1 + |e|) * P + |e|) ≤ u * (1 / 2 ^ 78 + 144 / 2 ^ 92 * z) := by
    have m1 := mul_le_mul_of_nonneg_left P1 (by linarith only [e0] : 0 ≤ 1 + |e|)
    have m2 := mul_le_mul_of_nonneg_left a1 e0
    have m3 := mul_le_mul_of_nonneg_left s2 A0.le
    linarith only [m1, m2, m3, E, hu, uz, u0]
  have m := mul_le_mul_of_nonneg_left (eps.trans (sub_le_self _ (by positivity))) (by linarith only [P0] : 0 ≤ 1 + P)
  have uX : a * X = (1 + P) * u := by rw [hX', hu]; ring
  have Pu := mul_nonneg P0 u0.le
  have Puz := mul_nonneg P0 uz
  rw [uX]
  linarith only [hΔ, m, rest, T2, Pu, Puz, uz, u0]

end Mathri.Special.BetaincInv
