/-
The step from a residual over a density, over the reals: the error of the quotient (`quo_err`), and of the second order (`ord2_err`).
-/
module

public import Mathri.Special.BetaincInv.IncStep
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics

/-- **The quotient** `e = R/d` against `(T - V)/Δ`: `R` the difference from the computed `v`, `d` the computed density, `E` the error of `v`, `w = 1 - x`. -/
theorem quo_err {T V v E Δ R d e w : ℝ} (w0 : 1 / 2 ≤ w) (Δ0 : 0 < Δ) (T0 : 1 / 2 ^ 1075 ≤ T) (V0 : 0 ≤ V) (E0 : 0 ≤ E)
    (sl : E * w ≤ 695 / 100 / 2 ^ 53 * Δ + 1 / 2 ^ 1479) (tn : V * w ≤ 16 * Δ + 1 / 2 ^ 1479) (hv : |v - V| ≤ E)
    (hR : |R - (T - v)| ≤ 5 / 2 / 2 ^ 53 * |T - v| + 1 / 2 ^ 98 * (T + |v|) + 1 / 2 ^ 1900) (hd : |d - Δ| ≤ 1 / 2 ^ 27 * Δ)
    (he : |e - R / d| ≤ 1 / 2 ^ 53 * |R / d| + 1 / 2 ^ 1000) (e1 : |e| ≤ 1 / 2 ^ 32) :
    1 / 2 ^ 1081 ≤ Δ ∧ |e * Δ - (T - V)| ≤ (1 + 1 / 2 ^ 90) * E + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * (|e| * Δ) + 1 / 2 ^ 96 * V + 1 / 2 ^ 390 * Δ := by
  have hd' := abs_le.1 hd
  have d0 : 0 < d := by norm_num at hd'; linarith only [hd'.1, Δ0]
  have A := abs_nonneg e
  have AΔ := mul_nonneg A Δ0.le
  -- `R` from the quotient
  have q : |e * d - R| ≤ 1 / 2 ^ 53 * |R| + 1 / 2 ^ 1000 * d := by
    have := mul_le_mul_of_nonneg_right he d0.le
    rw [← abs_of_pos d0, ← abs_mul, abs_of_pos d0, sub_mul, div_mul_cancel₀ _ d0.ne', add_mul, mul_assoc, abs_div, abs_of_pos d0, div_mul_cancel₀ _ d0.ne'] at this
    exact this
  have ed : |e * d| ≤ (1 + 1 / 2 ^ 27) * (|e| * Δ) := by
    rw [abs_mul, abs_of_pos d0]
    have := mul_le_mul_of_nonneg_left (show d ≤ (1 + 1 / 2 ^ 27) * Δ by linarith only [hd'.2]) A
    linarith only [this]
  have eΔ : |e| * Δ ≤ 1 / 2 ^ 32 * Δ := mul_le_mul_of_nonneg_right e1 Δ0.le
  have dΔ : d ≤ 2 * Δ := by norm_num at hd'; linarith only [hd'.2, Δ0]
  have r0 := abs_nonneg R
  have rb : |R| ≤ (1 + 1 / 2 ^ 26) * (|e| * Δ) + 1 / 2 ^ 998 * Δ := by
    have a := abs_sub_abs_le_abs_sub R (e * d)
    rw [abs_sub_comm] at a
    have m := mul_le_mul_of_nonneg_left dΔ (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    have t : (1 : ℝ) / 2 ^ 998 = 4 * (1 / 2 ^ 1000) := by norm_num
    rw [t]
    have u0 : (0 : ℝ) < 1 / 2 ^ 1000 * Δ := by positivity
    rw [mul_assoc 4]
    rw [show 1 / 2 ^ 1000 * (2 * Δ) = 2 * (1 / 2 ^ 1000 * Δ) by ring] at m
    generalize (1 : ℝ) / 2 ^ 1000 * Δ = U at *
    generalize (1 : ℝ) / 2 ^ 1000 * d = U' at *
    have a' : |R| ≤ |e * d| + 1 / 2 ^ 53 * |R| + U' := by linarith only [a, q]
    norm_num at a' ed ⊢; linarith only [a', ed, m, u0, AΔ]
  -- the computed value
  have hv' := abs_le.1 hv
  have vb : |v| ≤ V + E := abs_le.2 ⟨by linarith only [hv'.1, V0, E0], by linarith only [hv'.2]⟩
  have v0 := abs_nonneg v
  have tv := abs_nonneg (T - v)
  have T00 : 0 < T := lt_of_lt_of_le (by positivity) T0
  have TV : T ≤ |v| + |T - v| := by have := abs_add_le v (T - v); rw [add_sub_cancel, abs_of_pos T00] at this; exact this
  have b : |T - v| ≤ (1 + 1 / 2 ^ 51) * |R| + 1 / 2 ^ 96 * |v| + 2 * (1 / 2 ^ 1900) := by
    have a := abs_sub_abs_le_abs_sub (T - v) R
    rw [abs_sub_comm (T - v) R] at a
    have p : (0 : ℝ) < 1 / 2 ^ 1900 := by positivity
    generalize (1 : ℝ) / 2 ^ 1900 = U at *
    norm_num at hR ⊢; linarith only [a, hR, TV, p, v0, tv, r0]
  have t14 : (1 : ℝ) / 2 ^ 1479 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 1075) := by norm_num
  have t19 : (1 : ℝ) / 2 ^ 1900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 1075) := by norm_num
  have t99 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t81 : (1 : ℝ) / 2 ^ 1081 = 1 / 64 * (1 / 2 ^ 1075) := by norm_num
  have t40 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p40 : (0 : ℝ) < 1 / 2 ^ 400 := by positivity
  have p75 : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
  have E2 : E ≤ 2 * (E * w) := by have := mul_le_mul_of_nonneg_left w0 E0; linarith only [this]
  have V2 : V ≤ 2 * (V * w) := by have := mul_le_mul_of_nonneg_left w0 V0; linarith only [this]
  have m99 := mul_le_mul_of_nonneg_right t99 Δ0.le
  have m40 := mul_le_mul_of_nonneg_right t40 Δ0.le
  have n40 := mul_le_mul_of_nonneg_right t40 p75.le
  have lo : 1 / 2 ^ 1081 ≤ Δ := by
    rw [t81]
    generalize (1 : ℝ) / 2 ^ 1479 = U1 at *
    generalize (1 : ℝ) / 2 ^ 1900 = U2 at *
    generalize (1 : ℝ) / 2 ^ 1075 = U3 at *
    generalize (1 : ℝ) / 2 ^ 998 * Δ = U4 at *
    generalize (1 : ℝ) / 2 ^ 400 * Δ = U5 at *
    generalize (1 : ℝ) / 2 ^ 400 * U3 = U6 at *
    norm_num at b rb sl eΔ vb m40 n40
    linarith only [b, rb, sl, eΔ, vb, m40, n40, m99, t14, t19, T0, TV, E2, V2, tn, p75, Δ0, v0, r0]
  refine ⟨lo, ?_⟩
  -- the identity
  have i : e * Δ - (T - V) = (e * d - R) - e * (d - Δ) + (R - (T - v)) - (v - V) := by ring
  have c1 : |e * (d - Δ)| ≤ 1 / 2 ^ 27 * (|e| * Δ) := by rw [abs_mul]; have := mul_le_mul_of_nonneg_left hd A; linarith only [this]
  have tr : |e * Δ - (T - V)| ≤ |e * d - R| + |e * (d - Δ)| + |R - (T - v)| + |v - V| := by
    rw [i]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have t10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have m10 := mul_le_mul t10 dΔ d0.le p40.le
  have t19' : (1 : ℝ) / 2 ^ 1900 ≤ 1 / 2 ^ 400 * Δ := by
    have m := mul_le_mul_of_nonneg_left lo p40.le
    have n : (1 : ℝ) / 2 ^ 1900 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 1081) := by norm_num
    exact le_trans n m
  have t39 : (1 : ℝ) / 2 ^ 390 * Δ = 1024 * (1 / 2 ^ 400 * Δ) := by
    have n : (1 : ℝ) / 2 ^ 390 = 1024 * (1 / 2 ^ 400) := by norm_num
    rw [n, mul_assoc]
  rw [t39]
  have m10' : 1 / 2 ^ 1000 * d ≤ 2 * (1 / 2 ^ 400 * Δ) := m10.trans (le_of_eq (by ring))
  have p5 : 0 < 1 / 2 ^ 400 * Δ := by positivity
  generalize (1 : ℝ) / 2 ^ 1900 = U2 at *
  generalize (1 : ℝ) / 2 ^ 998 * Δ = U4 at *
  generalize (1 : ℝ) / 2 ^ 1000 * d = U7 at *
  generalize (1 : ℝ) / 2 ^ 400 * Δ = U5 at *
  norm_num at tr c1 hR hv q b rb vb ⊢
  linarith only [tr, c1, hR, hv, q, b, rb, vb, TV, m99, m10', t19', p5, AΔ, V0, E0, v0, r0, tv]

/-- The standard deviation times the smaller side is at most three times the slope, unless it is small itself. -/
theorem slope_s {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {E k d : ℝ} (k0 : 0 ≤ k) (hi : E ≤ k * betainc a b x + d)
    (hj : E ≤ k * (1 - betainc a b x) + d) :
    (a + b) * (x * (1 - x)) ≤ 2 ^ 46 ∨ √((a + b) * (x * (1 - x))) * E ≤ 3 * k * dn a b x + √((a + b) * (x * (1 - x))) * d := by
  have key : ∀ {s J D : ℝ}, 0 ≤ s → 0 < J → 0 < D → s ^ 2 ≤ 9 * (D / J) ^ 2 → E ≤ k * J + d → s * E ≤ 3 * k * D + s * d := fun {s J D} s0 J0 D0 h e => by
    have q : s ≤ 3 * (D / J) := by
      refine (pow_le_pow_iff_left₀ s0 (by positivity) two_ne_zero).1 (h.trans (le_of_eq (by ring)))
    have q' : s * J ≤ 3 * D := by
      have := mul_le_mul_of_nonneg_right q J0.le
      rwa [mul_assoc, div_mul_cancel₀ _ J0.ne'] at this
    have a := mul_le_mul_of_nonneg_left e s0
    have b := mul_le_mul_of_nonneg_left q' k0
    linarith only [a, b]
  have p0 : 0 ≤ (a + b) * (x * (1 - x)) := by have : 0 < 1 - x := by linarith only [h1]
                                              positivity
  have D := dn_pos ha hb h0 h1
  have co := betainc_add_betainc ha hb h0.le h1.le
  rcases le_total 0 (a - (a + b) * x) with c | c
  · rcases m_slope ha hb h0 h1 (le_trans (by norm_num) c) with h | h
    · exact .inl h
    · exact .inr (key (Real.sqrt_nonneg _) (betainc_pos ha hb h0 h1.le) D (by rwa [Real.sq_sqrt p0]) hi)
  · have w0 : 0 < 1 - x := by linarith only [h1]
    have e1 : (b + a) * ((1 - x) * (1 - (1 - x))) = (a + b) * (x * (1 - x)) := by ring
    have := m_slope hb ha w0 (by linarith only [h0]) (le_trans (by norm_num) (show 0 ≤ b - (b + a) * (1 - x) by linarith only [c]))
    rw [e1, dn_symm] at this
    rcases this with h | h
    · exact .inl h
    · have J0 := betainc_pos hb ha w0 (by linarith only [h0] : 1 - x ≤ 1)
      rw [show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at h J0
      exact .inr (key (Real.sqrt_nonneg _) J0 D (by rwa [Real.sq_sqrt p0]) hj)

/-- From a bound on `y^2 q`. -/
private theorem root_le {y q c Q Y : ℝ} (Y0 : 0 ≤ Y) (Q0 : 0 < Q) (h : y ^ 2 * q ≤ c) (hq : Q ≤ q) (hc : c ≤ Y ^ 2 * Q) : y ≤ Y := by
  by_contra k
  have a : Y ^ 2 < y ^ 2 := pow_lt_pow_left₀ (not_le.1 k) Y0 two_ne_zero
  have b := mul_lt_mul_of_pos_right a Q0
  have d := mul_le_mul_of_nonneg_left hq (sq_nonneg y)
  linarith only [a, b, d, h, hc]

/-- The sum of the small terms, by the size `q` of the step: `y = m q`, `v = |u|`, `g = m v`, `H = w η`, `A = w η |N| q`. -/
private theorem small_sum {q y η v g H A w : ℝ} (q0 : 0 ≤ q) (y0 : 0 ≤ y) (η0 : 0 ≤ η) (v0 : 0 ≤ v) (g0 : 0 ≤ g) (w0 : 1 / 2 ≤ w) (w1 : w ≤ 1) (hH : H = w * η)
    (q1 : q ≤ 1 / 2 ^ 32) (y1 : y ≤ 1382 / 1000 / 2 ^ 6) (y2 : y ^ 2 * q ≤ 191 / 100 / 2 ^ 64) (hv : v ≤ q + η) (hg : g ≤ y + 11 / 10 / 2 ^ 11) (gv : g * q = y * v)
    (H1 : H ≤ 69501 / 10000 / 2 ^ 53 + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 19) * q) (A1 : A ≤ q * (1001 / 1000 / 2 ^ 13)) (A2 : A ≤ H * y) :
    1 / 2 ^ 80 + (151 / 100 * y ^ 2 + 201 / 100 * (y * q)) / 2 ^ 53 + H * (1 + 1001 / 1000 / 2 ^ 14) + A + 201 / 100 * (w * (g ^ 2 * v)) ≤ 6974 / 1000 / 2 ^ 53 := by
  have yy : y ^ 2 ≤ 1 / 2000 := by
    have := pow_le_pow_left₀ y0 y1 2
    exact this.trans (by norm_num)
  have yq : y * q ≤ 1 / 2 ^ 37 := (mul_le_mul y1 q1 q0 (by norm_num)).trans (by norm_num)
  have η2 : η ≤ 2 * H := by rw [hH]; have := mul_le_mul_of_nonneg_right w0 η0; linarith only [this]
  rcases le_total q (1 / 2 ^ 46) with c | c
  · -- small steps
    have part : ∀ {Y Q : ℝ}, 0 ≤ Y → y ≤ Y → q ≤ Q → 0 ≤ Q → (Y + 11 / 10 / 2 ^ 11) ^ 2 * (6951 / 1000 / 2 ^ 53 + 1 / 2 ^ 26 * Q) + 2 * (191 / 100 / 2 ^ 64) + 2 * (11 / 10 / 2 ^ 11) ^ 2 * Q + 0 ≤
        1 / 2 ^ 53 * (54 / 10000) → w * (g ^ 2 * v) ≤ 1 / 2 ^ 53 * (54 / 10000) := fun {Y Q} Y0 h1 h2 Q0 h3 => by
      have gY : g ^ 2 ≤ (Y + 11 / 10 / 2 ^ 11) ^ 2 := pow_le_pow_left₀ g0 (by linarith only [hg, h1]) 2
      have g2 : g ^ 2 ≤ 2 * y ^ 2 + 2 * (11 / 10 / 2 ^ 11) ^ 2 := by
        have := pow_le_pow_left₀ g0 hg 2
        linarith only [this, sq_nonneg (y - 11 / 10 / 2 ^ 11)]
      have a : w * (g ^ 2 * v) ≤ g ^ 2 * q + g ^ 2 * H := by
        rw [hH]
        have i := mul_le_mul_of_nonneg_left hv (mul_nonneg (by linarith only [w0] : 0 ≤ w) (sq_nonneg g))
        have j := mul_le_mul_of_nonneg_right w1 (mul_nonneg (sq_nonneg g) q0)
        linarith only [i, j]
      have b := mul_le_mul_of_nonneg_right g2 q0
      have H2 : H ≤ 6951 / 1000 / 2 ^ 53 + 1 / 2 ^ 26 * Q := by norm_num at H1 ⊢; linarith only [H1, h2, Q0, q0]
      have H0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by linarith only [w0]) η0
      have d := mul_le_mul gY H2 H0 (sq_nonneg _)
      have e := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (11 / 10 / 2 ^ 11) ^ 2 by positivity)
      linarith only [a, b, d, e, h3, y2]
    rcases le_total q (1 / 2 ^ 48) with c' | c'
    · have k := part (by norm_num) y1 c' (by norm_num) (by norm_num)
      norm_num at H1 A1 k yy yq c' ⊢; linarith only [H1, A1, k, yy, yq, c']
    · have y3 : y ≤ 1383 / 1000 / 2 ^ 8 := root_le (by norm_num) (by norm_num) y2 c' (by norm_num)
      have gY : g ^ 2 ≤ (1383 / 1000 / 2 ^ 8 + 11 / 10 / 2 ^ 11) ^ 2 := pow_le_pow_left₀ g0 (by linarith only [hg, y3]) 2
      have g2 : g ^ 2 ≤ 2 * y ^ 2 + 2 * (11 / 10 / 2 ^ 11) ^ 2 := by
        have := pow_le_pow_left₀ g0 hg 2
        linarith only [this, sq_nonneg (y - 11 / 10 / 2 ^ 11)]
      have a : w * (g ^ 2 * v) ≤ g ^ 2 * q + g ^ 2 * H := by
        rw [hH]
        have i := mul_le_mul_of_nonneg_left hv (mul_nonneg (by linarith only [w0] : 0 ≤ w) (sq_nonneg g))
        have j := mul_le_mul_of_nonneg_right w1 (mul_nonneg (sq_nonneg g) q0)
        linarith only [i, j]
      have b := mul_le_mul_of_nonneg_right g2 q0
      have H2 : H ≤ 6951 / 1000 / 2 ^ 53 := by norm_num at H1 c ⊢; linarith only [H1, c]
      have H0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by linarith only [w0]) η0
      have d := mul_le_mul gY H2 H0 (sq_nonneg _)
      have y4 := pow_le_pow_left₀ y0 y3 2
      norm_num at H1 A1 a b d y2 y4 yq c ⊢; linarith only [H1, A1, a, b, d, y2, y4, yq, c]
  · -- large ones: the error is an eighth of the step at most
    have q3 : 0 < q := lt_of_lt_of_le (by norm_num) c
    have v1 : v ≤ 9 / 8 * q := by norm_num at H1 c ⊢; linarith only [hv, η2, H1, c, q0]
    have g1 : g ≤ 9 / 8 * y := by
      have a : g * q ≤ 9 / 8 * y * q := by rw [gv]; have := mul_le_mul_of_nonneg_left v1 y0; linarith only [this]
      exact le_of_mul_le_mul_right a q3
    have k : w * (g ^ 2 * v) ≤ (9 / 8) ^ 3 * (y ^ 2 * q) := by
      have a := mul_le_mul (pow_le_pow_left₀ g0 g1 2) v1 v0 (by positivity)
      have b := mul_le_mul_of_nonneg_right w1 (mul_nonneg (sq_nonneg g) v0)
      linarith only [a, b]
    have H0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by linarith only [w0]) η0
    rcases le_total q (1 / 2 ^ 36) with c' | c'
    · have y3 : y ≤ 1383 / 1000 / 2 ^ 9 := root_le (by norm_num) (by norm_num) y2 c (by norm_num)
      have A3 := A2.trans (mul_le_mul_of_nonneg_left y3 H0)
      have y4 := pow_le_pow_left₀ y0 y3 2
      norm_num at H1 A3 k y2 y4 yq c' ⊢; linarith only [H1, A3, k, y2, y4, yq, c']
    · have y3 : y ≤ 1383 / 1000 / 2 ^ 14 := root_le (by norm_num) (by norm_num) y2 c' (by norm_num)
      have A3 := A2.trans (mul_le_mul_of_nonneg_left y3 H0)
      have y4 := pow_le_pow_left₀ y0 y3 2
      norm_num at H1 A3 k y2 y4 yq q1 ⊢; linarith only [H1, A3, k, y2, y4, yq, q1]

/-- **The second order**: `e` the computed quotient, `u` the true one, `W` the error of the value over the slope, `w = 1 - x`. -/
theorem ord2_err {e u N m W n t w ζ : ℝ} (w0 : 1 / 2 ≤ w) (w1 : w ≤ 1) (W0 : 0 ≤ W) (W1 : W * w ≤ 69500001 / 10000000 / 2 ^ 53) (NW : |N| * W ≤ 10001 / 10000 / 2 ^ 13)
    (mW : m * W ≤ 1 / 2 ^ 11) (ζ0 : 0 ≤ ζ) (ζ1 : ζ ≤ 1 / 2 ^ 80) (mζ : m * ζ ≤ 1 / 2 ^ 36) (he : |e - u| ≤ (1 + 1 / 2 ^ 90) * W + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * |e| + ζ)
    (e1 : |e| ≤ 1 / 2 ^ 32) (Nm : |N| ≤ m) (y1 : m * |e| ≤ 1382 / 1000 / 2 ^ 6) (y2 : (m * |e|) ^ 2 * |e| ≤ 191 / 100 / 2 ^ 64)
    (hn : |n - N| ≤ (302 / 100 * m ^ 2 + 402 / 100 * m) / 2 ^ 53) (ht : |t - (e - n * e ^ 2 / 2)| ≤ 1 / 2 ^ 80) :
    |u| ≤ 1 / 2 ^ 30 ∧ |u| * m ≤ 1 / 30 ∧ ∃ σ, |t - (u - N * u ^ 2 / 2)| ≤ σ ∧ σ ≤ 1 / 2 ^ 40 ∧ w * (σ + 201 / 100 * ((|u| * m) ^ 2 * |u|)) ≤ 6974 / 1000 / 2 ^ 53 := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans Nm
  have q0 := abs_nonneg e
  have v0 := abs_nonneg u
  have N0 := abs_nonneg N
  have η0 := abs_nonneg (e - u)
  obtain ⟨y, hy⟩ : ∃ y, y = m * |e| := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have sq_e : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
  have W2 : W ≤ 14 / 2 ^ 53 := by have := mul_le_mul_of_nonneg_left w0 W0; linarith only [this, W1]
  have hv : |u| ≤ |e| + |e - u| := by have := abs_sub e (e - u); rwa [sub_sub_cancel] at this
  have mη : m * |e - u| ≤ 11 / 10 / 2 ^ 11 := by
    have := mul_le_mul_of_nonneg_left he m0
    rw [show m * ((1 + 1 / 2 ^ 90) * W + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * |e| + ζ) = (1 + 1 / 2 ^ 90) * (m * W) + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * (m * |e|) + m * ζ by ring] at this
    norm_num at this mW y1 mζ ⊢; linarith only [this, mW, y1, mζ]
  have Nη : |N| * |e - u| ≤ 1001 / 1000 / 2 ^ 13 := by
    have a := mul_le_mul_of_nonneg_left he N0
    have b := mul_le_mul_of_nonneg_right Nm q0
    have c := mul_le_mul_of_nonneg_right Nm ζ0
    rw [show |N| * ((1 + 1 / 2 ^ 90) * W + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * |e| + ζ) = (1 + 1 / 2 ^ 90) * (|N| * W) + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * (|N| * |e|) + |N| * ζ by ring] at a
    norm_num at a NW b c y1 mζ ⊢; linarith only [a, NW, b, c, y1, mζ]
  have η1 : |e - u| ≤ 1 / 2 ^ 48 + 1 / 2 ^ 58 := by norm_num at he W2 e1 ζ1 ⊢; linarith only [he, W2, e1, ζ1]
  have hg : |u| * m ≤ y + 11 / 10 / 2 ^ 11 := by have := mul_le_mul_of_nonneg_right hv m0; rw [hy]; linarith only [this, mη]
  rw [← hy] at y1 y2
  refine ⟨by norm_num at e1 η1 ⊢; linarith only [hv, e1, η1], by norm_num at hg y1 ⊢; linarith only [hg, y1], _, le_rfl, ?_⟩
  -- the error of `t`
  have tr : |t - (u - N * u ^ 2 / 2)| ≤ 1 / 2 ^ 80 + (151 / 100 * y ^ 2 + 201 / 100 * (y * |e|)) / 2 ^ 53 + |e - u| * (1 + 1001 / 1000 / 2 ^ 14) + |e - u| * (|N| * |e|) := by
    have i : t - (u - N * u ^ 2 / 2) = (t - (e - n * e ^ 2 / 2)) - (n - N) * (e ^ 2 / 2) + (e - u) * (1 - (N * e - N * (e - u) / 2)) := by ring
    have a : |(n - N) * (e ^ 2 / 2)| ≤ (151 / 100 * y ^ 2 + 201 / 100 * (y * |e|)) / 2 ^ 53 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 / 2)]
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq ?_)
      rw [hy, sq_e]; ring
    have b : |1 - (N * e - N * (e - u) / 2)| ≤ 1 + 1001 / 1000 / 2 ^ 14 + |N| * |e| := by
      have c : |N * (e - u) / 2| ≤ 1001 / 1000 / 2 ^ 14 := by rw [abs_div, abs_mul, abs_two]; linarith only [Nη]
      refine (abs_sub _ _).trans ?_
      have d := abs_sub (N * e) (N * (e - u) / 2)
      rw [abs_mul N e] at d; rw [abs_one]; linarith only [c, d]
    rw [i]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (e - u)]
    have c := mul_le_mul_of_nonneg_left b η0
    have d := abs_sub (t - (e - n * e ^ 2 / 2)) ((n - N) * (e ^ 2 / 2))
    linarith only [a, c, d, ht]
  have Ne : |N| * |e| ≤ y := by rw [hy]; exact mul_le_mul_of_nonneg_right Nm q0
  have w9 : 0 ≤ w := by linarith only [w0]
  obtain ⟨H, hH⟩ : ∃ H, H = w * |e - u| := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have H1 : H ≤ 69501 / 10000 / 2 ^ 53 + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 19) * |e| := by
    have a := mul_le_mul_of_nonneg_left he w9
    have b := mul_le_mul_of_nonneg_right w1 q0
    have c := mul_le_mul_of_nonneg_right w1 ζ0
    rw [← hH, show w * ((1 + 1 / 2 ^ 90) * W + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * |e| + ζ) = (1 + 1 / 2 ^ 90) * (W * w) + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * (w * |e|) + w * ζ by ring] at a
    norm_num at a W1 b c ζ1 ⊢; linarith only [a, W1, b, c, ζ1, q0]
  have sm := small_sum (q := |e|) (y := y) (η := |e - u|) (v := |u|) (g := |u| * m) (H := H) (A := H * (|N| * |e|)) (w := w) q0 y0 η0 v0 (by positivity) w0 w1 hH e1 y1 y2 hv hg
    (by rw [hy]; ring) H1 (by
      rw [hH, show w * |e - u| * (|N| * |e|) = w * (|e| * (|N| * |e - u|)) by ring]
      have a := mul_le_mul_of_nonneg_left Nη q0
      have b := mul_le_mul_of_nonneg_right w1 (mul_nonneg q0 (mul_nonneg N0 η0))
      linarith only [a, b]) (mul_le_mul_of_nonneg_left Ne H0)
  have yy : y ^ 2 ≤ 1 := by have := pow_le_pow_left₀ y0 y1 2; exact this.trans (by norm_num)
  have yq : y * |e| ≤ 1 := (mul_le_mul y1 e1 q0 (by norm_num)).trans (by norm_num)
  constructor
  · have a := mul_le_mul η1 (Ne.trans y1) (by positivity) (by norm_num)
    norm_num at tr a η1 ⊢; linarith only [tr, a, η1, yy, yq]
  · have a := mul_le_mul_of_nonneg_left tr w9
    have P0 : 0 ≤ 1 / 2 ^ 80 + (151 / 100 * y ^ 2 + 201 / 100 * (y * |e|)) / 2 ^ 53 := by positivity
    have b := mul_le_mul_of_nonneg_right w1 P0
    rw [hH] at sm
    linarith only [a, b, sm]

/-- A value against the slope, times the scale `m` of the step. -/
theorem scale_m {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {E k j m : ℝ} (hm : m = max |a - (a + b) * x| √((a + b) * (x * (1 - x))))
    (m1 : m ≤ 2 ^ 130) (lo : 1 / 2 ^ 1081 ≤ dn a b x) (k0 : 0 ≤ k) (E0 : 0 ≤ E) (hi : E ≤ k * betainc a b x + 1 / 2 ^ 1479) (hj : E ≤ k * (1 - betainc a b x) + 1 / 2 ^ 1479)
    (ej : E / dn a b x ≤ j) :
    |a - (a + b) * x| * (E / dn a b x) ≤ k + 1 / 2 ^ 200 ∧ m * (E / dn a b x) ≤ 3 * k + 2 ^ 23 * j + 1 / 2 ^ 200 := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = dn a b x := ⟨_, rfl⟩
  have sn := slope_n ha hb h0 h1 k0 hi hj
  have ss := slope_s ha hb h0 h1 k0 hi hj
  rw [← hΔ] at sn ss lo ej ⊢
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) lo
  have j0 : 0 ≤ j := le_trans (by positivity) ej
  have tail : ∀ {s : ℝ}, s ≤ m → s * (1 / 2 ^ 1479) ≤ 1 / 2 ^ 200 * Δ := fun {s} h => by
    have a := mul_le_mul_of_nonneg_right (h.trans m1) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1479)
    have b := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    have c : (2 : ℝ) ^ 130 * (1 / 2 ^ 1479) ≤ 1 / 2 ^ 200 * (1 / 2 ^ 1081) := by norm_num
    exact a.trans (c.trans b)
  have N1 := tail (show |a - (a + b) * x| ≤ m by rw [hm]; exact le_max_left _ _)
  have S1 := tail (show √((a + b) * (x * (1 - x))) ≤ m by rw [hm]; exact le_max_right _ _)
  have p2 : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
  have n : |a - (a + b) * x| * (E / Δ) ≤ k + 1 / 2 ^ 200 := by
    rw [← mul_div_assoc, div_le_iff₀ Δ0]; linarith only [sn, N1]
  refine ⟨n, ?_⟩
  rw [hm, max_mul_of_nonneg _ _ (by positivity)]
  refine max_le (by linarith only [n, k0, j0]) ?_
  rcases ss with h | h
  · have q : √((a + b) * (x * (1 - x))) ≤ 2 ^ 23 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by norm_num)⟩
    have := mul_le_mul q ej (by positivity) (by positivity)
    linarith only [this, k0, p2]
  · rw [← mul_div_assoc, div_le_iff₀ Δ0]
    have := mul_nonneg j0 Δ0.le
    linarith only [h, S1, this]

end Mathri.Special.BetaincInv
