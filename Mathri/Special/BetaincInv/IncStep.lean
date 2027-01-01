/-
The step in `log(x/(1-x))` from `I` itself (`inc_step`), and the slope against the smaller of `I` and `1 - I` (`slope_n`).
-/
module

public import Mathri.Special.BetaincInv.Root2
public import Mathri.Special.BetaincInv.Near
import Mathri.Special.BetaincInv.LogStep
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics

variable {a b x : ℝ}

/-- `|n|` times the side of the mean that is the smaller one is at most the slope. -/
theorem slope_n (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {E k d : ℝ} (k0 : 0 ≤ k) (hi : E ≤ k * betainc a b x + d) (hj : E ≤ k * (1 - betainc a b x) + d) :
    |a - (a + b) * x| * E ≤ k * dn a b x + |a - (a + b) * x| * d := by
  have D := dn_pos ha hb h0 h1
  have A := abs_nonneg (a - (a + b) * x)
  have s : |a - (a + b) * x| * betainc a b x ≤ dn a b x ∨ |a - (a + b) * x| * (1 - betainc a b x) ≤ dn a b x := by
    rcases lt_trichotomy 0 (a - (a + b) * x) with c | c | c
    · left
      have := le_inv ha hb h0 h1 c
      rw [abs_of_pos c, mul_comm, ← le_div_iff₀ c]; rwa [mul_one_div] at this
    · left; rw [← c, abs_zero, zero_mul]; exact D.le
    · right
      have c' : 0 < b - (b + a) * (1 - x) := by linarith only [c]
      have := le_inv hb ha (x := 1 - x) (by linarith only [h1]) (by linarith only [h0]) c'
      rw [dn_symm, mul_one_div, le_div_iff₀ c'] at this
      have co := betainc_add_betainc ha hb h0.le h1.le
      rw [abs_of_neg c, show 1 - betainc a b x = betainc b a (1 - x) by linarith only [co]]
      linarith only [this]
  rcases s with s | s
  · have := mul_le_mul_of_nonneg_left hi A
    linarith only [this, mul_le_mul_of_nonneg_left s k0]
  · have := mul_le_mul_of_nonneg_left hj A
    linarith only [this, mul_le_mul_of_nonneg_left s k0]

/-- **The step**: `e` the residual over the slope, `t` within `σ` of the second order; `m` the scale. -/
theorem inc_step (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1 / 2) {p X e t σ m κ : ℝ} (r : Root a b p X)
    (he : p = betainc a b x + dn a b x * e) (e1 : |e| ≤ 1 / 2 ^ 30) (m0 : 0 ≤ m) (m1 : |a - (a + b) * x| ≤ m) (m2 : (a + b) * (x * (1 - x)) ≤ m ^ 2)
    (u1 : |e| * m ≤ 1 / 30) (u2 : (|e| * m) ^ 2 * |e| ≤ κ) (ht : |t - (e - (a - (a + b) * x) * e ^ 2 / 2)| ≤ σ) (σ1 : σ ≤ 1 / 2 ^ 40) :
    |t| ≤ 1 / 2 ^ 29 ∧ |X - mv x t| ≤ x * (1 - x) * (1 + 1 / 2 ^ 17) * (σ + 201 / 100 * κ) := by
  have h1 : x < 1 := by linarith only [hx]
  have ab : 0 < a + b := by linarith only [ha, hb]
  have p0 := mul_pos h0 (by linarith only [h1] : 0 < 1 - x)
  have A := abs_nonneg e
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * |e| := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have D1 : D ≤ 1 / 2 ^ 18 := by rw [hD]; linarith only [e1]
  have W := (flow ha hb h0 h1 D).exp2 (M := 1001 / 1000 * m ^ 2) (fun s hs => by
    have q := mul_le_mul_of_nonneg_left ((mv_slope h0 h1 s).trans (mul_le_mul_of_nonneg_left (exp_small (hs.trans D1)) p0.le)) ab.le
    have q2 := mul_le_mul_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 17)
    unfold mI; linarith only [q, q2, sq_nonneg m])
  have N0 : nI a b x 0 = a - (a + b) * x := by unfold nI; rw [mv_zero]
  have um : 0 ≤ |e| * m := mul_nonneg A m0
  have u3 : (|e| * m) ^ 2 ≤ (1 / 30) ^ 2 := pow_le_pow_left₀ um u1 2
  have mD : m ^ 2 * D ^ 2 = 4 * (|e| * m) ^ 2 := by rw [hD]; ring
  obtain ⟨T, t1, t2, t3⟩ := step2 W (by positivity) (K := m) (by rw [N0]; exact m1) (by
    rw [show (m + 1001 / 1000 * m ^ 2 * D) * D = 2 * (|e| * m) + 1001 / 1000 * (m ^ 2 * D ^ 2) by rw [hD]; ring, mD]; linarith only [u1, u3])
    (e := e) hD.ge (by rw [mul_assoc, mD]; linarith only [u3])
  rw [N0] at t3
  have i := betainc_pos ha hb (mv_pos h0 h1 T) (mv_lt h0 h1 T).le
  have i0 := betainc_pos ha hb h0 h1.le
  have t2 : betainc a b (mv x T) = betainc a b x + dn a b x * e := by
    have g : Real.exp (fI a b x 0) * gI a b x 0 = dn a b x := by
      unfold fI gI; rw [mv_zero, Real.exp_log i0]; field_simp
    have t2 : Real.exp (fI a b x T) = Real.exp (fI a b x 0) + Real.exp (fI a b x 0) * gI a b x 0 * e := t2
    rw [g] at t2
    unfold fI at t2
    rwa [mv_zero, Real.exp_log i, Real.exp_log i0] at t2
  obtain ⟨r0, r1, r2⟩ := r
  have XT : X = mv x T := by
    have h : betainc a b X = betainc a b (mv x T) := by rw [r2, he, t2]
    rcases lt_trichotomy X (mv x T) with c | c | c
    · exact absurd h (inc_strict ha hb r0 (mv_lt h0 h1 T) c).ne
    · exact c
    · exact absurd h (inc_strict ha hb (mv_pos h0 h1 T) r1 c).ne'
  have d : |T - t| ≤ σ + 201 / 100 * κ := by
    refine (abs_sub_le T (e - (a - (a + b) * x) * e ^ 2 / 2) t).trans ?_
    rw [abs_sub_comm _ t]
    have : (m ^ 2 + 1001 / 1000 * m ^ 2) * |e| ^ 3 = 2001 / 1000 * ((|e| * m) ^ 2 * |e|) := by ring
    rw [this] at t3
    linarith only [t3, ht, u2, mul_nonneg (sq_nonneg (|e| * m)) A]
  have s1 : |(a - (a + b) * x) * e ^ 2 / 2| ≤ |e| / 60 := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg e), ← sq_abs e]
    have h1 := mul_le_mul_of_nonneg_right m1 (sq_nonneg |e|)
    have h2 := mul_le_mul_of_nonneg_right u1 A
    linarith only [h1, h2]
  have tb : |t| ≤ 1 / 2 ^ 29 := by
    have a1 := abs_le.1 ht; have a2 := abs_le.1 (s1.trans (div_le_div_of_nonneg_right e1 (by norm_num))); have a3 := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, σ1]
  refine ⟨tb, ?_⟩
  rw [XT]
  exact (mv_close h0 h1 (tb.trans (by norm_num)) (t1.trans D1)).trans (mul_le_mul_of_nonneg_left d (by positivity))

end Mathri.Special.BetaincInv
