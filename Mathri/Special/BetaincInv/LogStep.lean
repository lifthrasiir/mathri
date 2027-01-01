/-
The step in `log(x/(1-x))` from `log I`, for `a ≤ 1` and `x (a + b)` about 1 or less, with constants close to 1.
-/
module

public import Mathri.Special.BetaincInv.Root2
public import Mathri.Special.BetaincInv.Near
public import Mathri.Special.BetaincInv.SReal
import Mathri.Special.BetaincInv.LogR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics

variable {a b x : ℝ}

/-- The slope of the point moves by at most `e^|t|`. -/
theorem mv_slope (h0 : 0 < x) (h1 : x < 1) (t : ℝ) : mv x t * (1 - mv x t) ≤ x * (1 - x) * Real.exp |t| := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have E0 := Real.exp_pos t
  have p := mul_pos h0 y0
  have d0 : 0 < 1 - x + x * Real.exp t := by positivity
  have e : mv x t * (1 - mv x t) = x * (1 - x) * (Real.exp t / (1 - x + x * Real.exp t) ^ 2) := by unfold mv; field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 0 t with c | c
  · rw [abs_of_nonneg c]
    have k : 1 ≤ Real.exp t := Real.one_le_exp c
    have : 1 ≤ 1 - x + x * Real.exp t := by linarith only [mul_le_mul_of_nonneg_left k h0.le]
    exact le_mul_of_one_le_right E0.le (one_le_pow₀ this)
  · rw [abs_of_nonpos c, Real.exp_neg]
    have k : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 c
    have : Real.exp t ≤ 1 - x + x * Real.exp t := by linarith only [mul_le_mul_of_nonneg_left k y0.le]
    have := pow_le_pow_left₀ E0.le this 2
    rw [inv_mul_eq_div, le_div_iff₀ E0]; linarith only [this]

theorem exp_small {t : ℝ} (h : |t| ≤ 1 / 2 ^ 18) : Real.exp |t| ≤ 1 + 1 / 2 ^ 17 := by
  have := Real.abs_exp_sub_one_le (x := |t|) (by rw [abs_abs]; exact h.trans (by norm_num))
  rw [abs_abs] at this
  have := (abs_le.1 this).2
  linarith only [this, h]

/-- Close steps, close points. -/
theorem mv_close (h0 : 0 < x) (h1 : x < 1) {t T : ℝ} (ht : |t| ≤ 1 / 2 ^ 18) (hT : |T| ≤ 1 / 2 ^ 18) :
    |mv x T - mv x t| ≤ x * (1 - x) * (1 + 1 / 2 ^ 17) * |T - t| := by
  have p := mul_pos h0 (by linarith only [h1] : 0 < 1 - x)
  have := (convex_Icc (-(1 / 2 ^ 18) : ℝ) (1 / 2 ^ 18)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := mv x) (f' := fun s => mv x s * (1 - mv x s))
    (C := x * (1 - x) * (1 + 1 / 2 ^ 17)) (fun s _ => (mv_der h0 h1 s).hasDerivWithinAt) (fun s hs => by
      have q := mul_pos (mv_pos h0 h1 s) (by linarith only [mv_lt h0 h1 s] : 0 < 1 - mv x s)
      rw [Real.norm_of_nonneg q.le]
      exact (mv_slope h0 h1 s).trans (mul_le_mul_of_nonneg_left (exp_small (abs_le.2 hs)) p.le)) (abs_le.1 ht) (abs_le.1 hT)
  exact this

/-- **The step**: `e` the residual over the slope `a/qr`, `t` within `σ` of the second order. -/
theorem log_step (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (a1 : a ≤ 1) (hx : x ≤ 1 / 2) (hr : x * (a + b) ≤ 1 + 1 / 2 ^ 20) {p X e t σ : ℝ} (r : Root a b p X)
    (he : Real.log p = Real.log (betainc a b x) + a / qr a b x * e) (e1 : |e| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 10))
    (ht : |t - (e - (a - (a + b) * x - a / qr a b x) * e ^ 2 / 2)| ≤ σ) (σ1 : σ ≤ 1 / 2 ^ 30) :
    |t| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 7) ∧ |X - mv x t| ≤ x * (1 - x) * (1 + 1 / 2 ^ 17) * (σ + 15 / 2 ^ 63) := by
  have h1 : x < 1 := by linarith only [hx]
  have ab : 0 < a + b := by linarith only [ha, hb]
  have p0 := mul_pos h0 (by linarith only [h1] : 0 < 1 - x)
  have G : ∀ s, gI a b x s = a / qr a b (mv x s) := fun s => by
    have i := betainc_pos ha hb (mv_pos h0 h1 s) (mv_lt h0 h1 s).le
    have j := dn_pos ha hb (mv_pos h0 h1 s) (mv_lt h0 h1 s)
    unfold gI qr; field_simp
  have mvb : ∀ s, |s| ≤ 1 / 2 ^ 18 → mv x s ≤ x * (1 + 1 / 2 ^ 17) := fun s hs => by
    have := (abs_le.1 (mv_close h0 h1 (t := 0) (by norm_num) hs)).2
    rw [mv_zero, sub_zero] at this
    have k := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x * (1 - x) * (1 + 1 / 2 ^ 17))
    have k2 : x * (1 - x) ≤ x := by linarith only [mul_pos h0 h0]
    linarith only [this, k, k2, h0]
  have g1 : ∀ s, |s| ≤ 1 / 2 ^ 18 → 0 < gI a b x s ∧ gI a b x s ≤ 1 := fun s hs => by
    have m := mvb s hs
    have q := (qr_bd ha hb (mv_pos h0 h1 s) (by linarith only [m, hx]) (by
      have := mul_le_mul_of_nonneg_right m (by linarith only [ab] : 0 ≤ a + b + 2); linarith only [this, hr, hx])).1
    rw [G]; exact ⟨by positivity, (div_le_one (by linarith only [q])).2 (a1.trans q)⟩
  have n1 : ∀ s, |s| ≤ 1 / 2 ^ 18 → |nI a b x s| ≤ 9 / 8 := fun s hs => by
    have m := mul_le_mul_of_nonneg_right (mvb s hs) ab.le
    have m0 := mul_pos (mv_pos h0 h1 s) ab
    unfold nI; exact abs_le.2 ⟨by linarith only [m, hr, ha], by linarith only [m0, a1]⟩
  have W := (flow ha hb h0 h1 (1 / 2 ^ 18)).log2 (M := 2) (N := 3) (fun s hs => by
      have q := mul_le_mul_of_nonneg_left ((mv_slope h0 h1 s).trans (mul_le_mul_of_nonneg_left (exp_small hs) p0.le)) ab.le
      have : 0 < x * x * (a + b) := by positivity
      unfold mI; linarith only [q, hr, this]) (fun s hs => by
      obtain ⟨u, v⟩ := g1 s hs
      have w := (abs_sub (nI a b x s) (gI a b x s)).trans (add_le_add (n1 s hs) ((abs_of_pos u).trans_le v))
      have := mul_le_mul v w (abs_nonneg _) one_pos.le
      linarith only [this])
  have z0 : |(0 : ℝ)| ≤ 1 / 2 ^ 18 := by norm_num
  have H0 : nI a b x 0 - gI a b x 0 = a - (a + b) * x - a / qr a b x := by rw [G]; unfold nI; rw [mv_zero]
  have hK : |nI a b x 0 - gI a b x 0| ≤ 3 := by
    obtain ⟨u, v⟩ := g1 0 z0
    exact ((abs_sub _ _).trans (add_le_add (n1 0 z0) ((abs_of_pos u).trans_le v))).trans (by norm_num)
  obtain ⟨T, t1, t2, t3⟩ := step2 W (by norm_num) hK (by norm_num) (e := e) (by linarith only [e1]) (by norm_num)
  rw [H0] at t3 hK
  obtain ⟨r0, r1, r2⟩ := r
  have XT : X = mv x T := by
    have i := betainc_pos ha hb (mv_pos h0 h1 T) (mv_lt h0 h1 T).le
    have pp : 0 < p := r2 ▸ betainc_pos ha hb r0 r1.le
    have ii : betainc a b X = betainc a b (mv x T) → X = mv x T := fun h => by
      rcases lt_trichotomy X (mv x T) with c | c | c
      · exact absurd h (inc_strict ha hb r0 (mv_lt h0 h1 T) c).ne
      · exact c
      · exact absurd h (inc_strict ha hb (mv_pos h0 h1 T) r1 c).ne'
    refine ii ?_
    rw [r2]
    refine Real.log_injOn_pos pp i ?_
    rw [he]; unfold fI at t2; rw [t2, G, mv_zero]
  have e3 : |e| ^ 3 ≤ (1 / 2 ^ 21 * (1 + 1 / 2 ^ 10)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) e1 3
  have d : |T - t| ≤ σ + 15 / 2 ^ 63 := by
    refine (abs_sub_le T (e - (a - (a + b) * x - a / qr a b x) * e ^ 2 / 2) t).trans ?_
    rw [abs_sub_comm _ t]
    linarith only [t3, ht, e3, show (3 ^ 2 + (2 + 3)) * (1 / 2 ^ 21 * (1 + 1 / 2 ^ 10)) ^ 3 ≤ (15 : ℝ) / 2 ^ 63 by norm_num]
  have s1 : |(a - (a + b) * x - a / qr a b x) * e ^ 2 / 2| ≤ 1 / 2 ^ 40 := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg e), ← sq_abs e]
    have := mul_le_mul hK (pow_le_pow_left₀ (abs_nonneg _) e1 2) (by positivity) (by norm_num)
    exact (div_le_div_of_nonneg_right this two_pos.le).trans (by norm_num)
  have tb : |t| ≤ 1 / 2 ^ 21 * (1 + 1 / 2 ^ 7) := by
    have a1 := abs_le.1 ht; have a2 := abs_le.1 s1; have a3 := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, σ1]
  refine ⟨tb, ?_⟩
  rw [XT]
  exact (mv_close h0 h1 (tb.trans (by norm_num)) t1).trans (mul_le_mul_of_nonneg_left d (by positivity))

end Mathri.Special.BetaincInv
