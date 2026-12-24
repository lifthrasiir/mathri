/-
Lower bounds of `|log |Γ(x)||` for the accurate path of `lgamma`, outside the neighbourhoods of its
zeros:

* `lgam_ge_self`: `x ≤ log Γ(x)` from `32` on;
* `lgam_cell_lb`: `1/1024` on `[1/2, 32]` farther than `1/32` from `1` and `2`;
* `lgam_small_lb`: `1/2` on `|x| < 1/2`;
* `lgam_neg_lb`: `1/64` for `x ≤ -1/2` (grid of `2^-48` below `-16`) outside p0's zero cells, which
  the zero cells of the accurate path cover (`zc_cover`).
-/
module

public import Mathri.Lgamma.F64.CR.AccLn
public import Mathri.Lgamma.Spec
public import Mathri.Lgamma.F64.Cert.Low
import Mathri.Lgamma.F64.Convex
import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Set Finset FloatLib.Numerics
open Mathri.Erf (dq)

set_option exponentiation.threshold 2000

/-! ## Convexity facts -/

private theorem lgam_pos_eq {x : ℝ} (hx : 0 < x) : lgam x = Real.log (Real.Gamma x) := by
  rw [lgam, abs_of_pos (Real.Gamma_pos_of_pos hx)]

private theorem lgam_one : lgam 1 = 0 := by
  rw [lgam_pos_eq one_pos, Real.Gamma_one, Real.log_one]

private theorem lgam_two : lgam 2 = 0 := by
  rw [lgam_pos_eq two_pos, Real.Gamma_two, Real.log_one]

/-- The slopes of `log Γ` on `(0, ∞)` increase. -/
private theorem slope3 {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (lgam b - lgam a) * (c - b) ≤ (lgam c - lgam b) * (b - a) := by
  have h := lgam_convex_pos.slope_mono_adjacent (show a ∈ Ioi (0 : ℝ) from ha)
    (show c ∈ Ioi (0 : ℝ) from ha.trans (hab.trans hbc)) hab hbc
  exact (div_le_div_iff₀ (by linarith only [hab]) (by linarith only [hbc])).1 h

/-! ## From `32` on -/

/-- **From `32` on**, `x ≤ log Γ(x)`. -/
theorem lgam_ge_self {x : ℝ} (hx : 32 ≤ x) : x ≤ lgam x := by
  have h32 : lgam 32 = Real.log (31 : ℕ).factorial := by
    rw [lgam_pos_eq (by norm_num), show (32 : ℝ) = (31 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
  have h31 : lgam 31 = Real.log (30 : ℕ).factorial := by
    rw [lgam_pos_eq (by norm_num), show (31 : ℝ) = (30 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
  have hd : lgam 32 - lgam 31 = Real.log 31 := by
    rw [h32, h31, Nat.factorial_succ 30, Nat.cast_mul, Real.log_mul (by positivity)
      (by positivity)]
    norm_num
  have l31 : (1 : ℝ) ≤ Real.log 31 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith only [this]
  have big : (32 : ℝ) ≤ lgam 32 := by
    rw [h32, Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 32 = Real.exp 1 ^ 32 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 32 ≤ 3 ^ 32 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by
        have := Real.exp_one_lt_d9; linarith only [this]) 32
    rw [h1]
    refine h2.trans ?_
    norm_num [Nat.factorial]
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; exact big
  · have s := slope3 (a := 31) (b := 32) (c := x) (by norm_num) (by norm_num) h
    rw [hd] at s
    have h1 : (32 : ℝ) - 31 = 1 := by norm_num
    rw [h1, mul_one] at s
    have h2 := mul_le_mul_of_nonneg_right l31 (by linarith only [h] : (0 : ℝ) ≤ x - 32)
    linarith only [s, h2, big]

/-! ## Small arguments -/

/-- **`|x| < 1/2`**: `|log |Γ(x)|| ≥ 1/2`. -/
theorem lgam_small_lb {x : ℝ} (hx : |x| < 1 / 2) (h0 : x ≠ 0) : 1 / 2 ≤ |lgam x| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have half : (1 : ℝ) / 2 ≤ lgam (1 / 2) := by
    rw [lgam_pos_eq (by norm_num), Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
    have h3 : (1 : ℝ) ≤ Real.log Real.pi := by
      rw [Real.le_log_iff_exp_le Real.pi_pos]
      have := Real.exp_one_lt_d9
      linarith only [this, Real.pi_gt_three]
    linarith only [h3]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · -- `Γ(1 + x) ≥ 1`, `|Γ(x)| = Γ(1 + x)/(-x)`
    have y0 : (0 : ℝ) < x + 1 := by linarith only [h1]
    have hy : 0 ≤ lgam (x + 1) := by
      have s := slope3 (a := x + 1) (b := 1) (c := 2) y0 (by linarith only [hn]) (by norm_num)
      rw [lgam_one, lgam_two, sub_zero, zero_mul] at s
      have h3 : (0 - lgam (x + 1)) * (2 - 1) = -lgam (x + 1) := by ring
      linarith only [s, h3]
    have hG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos y0
    have e : lgam x = lgam (x + 1) - Real.log (-x) := by
      have h3 := Real.Gamma_add_one (s := x) h0
      have h4 : |Real.Gamma x| = Real.Gamma (x + 1) / (-x) := by
        rw [eq_div_iff (by linarith only [hn] : (-x : ℝ) ≠ 0), ← abs_of_pos hG, h3, abs_mul,
          abs_of_neg hn, mul_comm]
      rw [lgam, h4, Real.log_div hG.ne' (by linarith only [hn]), lgam_pos_eq y0]
    have h5 : Real.log (-x) ≤ -(1 / 2) := by
      have h6 := Real.log_le_log (by linarith only [hn]) (show -x ≤ 1 / 2 by linarith only [h1])
      have h7 : Real.log (1 / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have h8 := Real.log_two_gt_d9
      linarith only [h6, h7, h8]
    exact le_trans (by linarith only [e, hy, h5]) (le_abs_self _)
  · have s := slope3 (a := x) (b := 1 / 2) (c := 1) hp (by linarith only [h2]) (by norm_num)
    rw [lgam_one] at s
    have h3 : lgam (1 / 2) ≤ lgam x := by
      by_contra hc
      have h4 : lgam (1 / 2) - lgam x > 0 := by linarith only [not_le.1 hc]
      have h5 := mul_pos h4 (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
      have h6 := mul_nonneg (show (0 : ℝ) ≤ lgam (1 / 2) by linarith only [half])
        (show (0 : ℝ) ≤ 1 / 2 - x by linarith only [h2])
      linarith only [s, h5, h6]
    exact (half.trans h3).trans (le_abs_self _)

/-! ## The cells -/

private theorem vals :
    (decide ((Enclosure.lgamma (5 / 4) 64).hi ≤ -(1 / 64 : ℚ)) &&
      decide ((Enclosure.lgamma (3 / 2) 64).hi ≤ -(1 / 64 : ℚ)) &&
      decide ((Enclosure.lgamma (7 / 4) 64).hi ≤ -(1 / 64 : ℚ))) = true := by
  decide +kernel

private theorem lgam_le_of_enc {p : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ))
    (h : (Enclosure.lgamma p 64).hi ≤ -(1 / 64 : ℚ)) : lgam p ≤ -(1 / 64) := by
  have h2 := (Enclosure.lgamma_spec hp 64).1.2
  rw [lgamma_eq_log_abs] at h2
  have h3 : ((Enclosure.lgamma p 64).hi : ℝ) ≤ ((-(1 / 64) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h3
  exact h2.trans h3

private theorem nopole_pos {p : ℚ} (hp : 0 < p) : ∀ m : ℕ, p ≠ -(m : ℚ) := by
  intro m e
  have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  linarith only [hp, e, this]

private theorem three_vals :
    lgam (5 / 4) ≤ -(1 / 64) ∧ lgam (3 / 2) ≤ -(1 / 64) ∧ lgam (7 / 4) ≤ -(1 / 64) := by
  have h := vals
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a := lgam_le_of_enc (nopole_pos (by norm_num)) h1
  have b := lgam_le_of_enc (nopole_pos (by norm_num)) h2
  have c := lgam_le_of_enc (nopole_pos (by norm_num)) h3
  push_cast at a b c
  exact ⟨a, b, c⟩

/-- **The cells**: `|log Γ(x)| ≥ 1/1024` on `[1/2, 32]` away from `1` and `2`. -/
theorem lgam_cell_lb {x : ℝ} (h1 : 1 / 2 ≤ x) (hx1 : 1 / 32 < |x - 1|) (hx2 : 1 / 32 < |x - 2|) :
    1 / 1024 ≤ |lgam x| := by
  obtain ⟨v5, v3, v7⟩ := three_vals
  have x0 : (0 : ℝ) < x := by linarith only [h1]
  rcases lt_abs.1 hx1 with a | a
  swap
  · -- left of `1`
    have s := slope3 (a := x) (b := 1) (c := 5 / 4) x0 (by linarith only [a]) (by norm_num)
    rw [lgam_one] at s
    have h2 : 1 / 1024 ≤ lgam x := by
      have h3 : (1 : ℝ) / 32 ≤ 1 - x := by linarith only [a]
      have h4 : (0 - lgam x) * (5 / 4 - 1) ≤ (lgam (5 / 4) - 0) * (1 - x) := s
      have h5 := mul_le_mul_of_nonneg_right v5 (by linarith only [a] : (0 : ℝ) ≤ 1 - x)
      linarith only [h3, h4, h5]
    exact h2.trans (le_abs_self _)
  rcases lt_abs.1 hx2 with b | b
  · -- right of `2`
    have s := slope3 (a := 7 / 4) (b := 2) (c := x) (by norm_num) (by norm_num)
      (by linarith only [b])
    rw [lgam_two] at s
    have h2 : 1 / 1024 ≤ lgam x := by
      have h5 := mul_le_mul_of_nonneg_right v7 (by linarith only [b] : (0 : ℝ) ≤ x - 2)
      have h4 : (0 - lgam (7 / 4)) * (x - 2) ≤ (lgam x - 0) * (2 - 7 / 4) := s
      linarith only [b, h4, h5]
    exact h2.trans (le_abs_self _)
  -- between `1` and `2`
  have l1 : (1 : ℝ) < x := by linarith only [a]
  have l2 : x < 2 := by linarith only [b]
  -- the chords to `3/2`
  have chord : ∀ e t : ℝ, lgam e = 0 → 0 < e → 0 ≤ t → t ≤ 1 → x = (1 - t) * e + t * (3 / 2) →
      lgam x ≤ t * lgam (3 / 2) := by
    intro e t he e0 t0 t1 hx
    have h := lgam_convex_pos.2 (show e ∈ Ioi (0 : ℝ) from e0)
      (show (3 / 2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num) (by linarith only [t1] : (0 : ℝ) ≤ 1 - t) t0
      (by ring)
    simp only [smul_eq_mul] at h
    rw [← hx, he, mul_zero, zero_add] at h
    exact h
  have h2 : lgam x ≤ -(1 / 1024) := by
    rcases le_or_gt x (3 / 2) with c | c
    · have h3 := chord 1 (2 * (x - 1)) lgam_one one_pos (by linarith only [l1])
        (by linarith only [c]) (by ring)
      have h4 := mul_le_mul_of_nonneg_left v3 (by linarith only [l1] : (0 : ℝ) ≤ 2 * (x - 1))
      linarith only [h3, h4, a]
    · have h3 := chord 2 (2 * (2 - x)) lgam_two two_pos (by linarith only [l2])
        (by linarith only [c]) (by ring)
      have h4 := mul_le_mul_of_nonneg_left v3 (by linarith only [l2] : (0 : ℝ) ≤ 2 * (2 - x))
      linarith only [h3, h4, b]
  have h3 : 1 / 1024 ≤ -lgam x := by linarith only [h2]
  exact h3.trans (neg_le_abs _)

/-! ## Negative arguments -/

private theorem zc_first :
    ((F64.Data.zc.take 2).all fun z => decide (dq z.rw < dq z.ch)) = true := by
  decide +kernel

/-- **Far left**: on the grid of `2^-48`, `log |Γ(x)| ≤ -1/64` for `x ≤ -35/2`. -/
private theorem lgam_far {x : ℝ} (hx : x ≤ -35 / 2) (hnp : ∀ n : ℕ, x ≠ -n)
    {N : ℤ} (hN : x = N * 2 ^ (-48 : ℤ)) : 1 / 64 ≤ |lgam x| := by
  have hr := Real.Gamma_mul_Gamma_one_sub x
  set t : ℝ := x - round x with ht
  have ht2 : |t| ≤ 1 / 2 := abs_sub_round x
  have htlo : (1 : ℝ) / 2 ^ 48 ≤ |t| := by
    have e : t = ((N - round x * 2 ^ 48 : ℤ) : ℝ) / 2 ^ 48 := by
      have h48 : (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 := by norm_num
      rw [ht, show x - (round x : ℝ) = N * (1 / 2 ^ 48) - (round x : ℝ) by rw [← h48, ← hN]]
      push_cast; ring
    have ht0 : t ≠ 0 := by
      intro h0
      have h1 : x = (round x : ℝ) := by linarith only [ht, h0]
      have h2 : (round x : ℝ) < 0 := by linarith only [h1, hx]
      have h3 : round x < 0 := by exact_mod_cast h2
      refine hnp (-round x).toNat ?_
      have h4 : (((-round x).toNat : ℕ) : ℤ) = -round x := Int.toNat_of_nonneg (by omega)
      have h5 : (((-round x).toNat : ℕ) : ℝ) = -(round x : ℝ) := by exact_mod_cast h4
      rw [h5, neg_neg]; exact h1
    have hz : N - round x * 2 ^ 48 ≠ 0 := by
      intro h0; rw [e, h0] at ht0; simp at ht0
    have h1 : (1 : ℤ) ≤ |N - round x * 2 ^ 48| := Int.one_le_abs hz
    have h2 : (1 : ℝ) ≤ |((N - round x * 2 ^ 48 : ℤ) : ℝ)| := by exact_mod_cast h1
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hsin : 2 * |t| ≤ |Real.sin (Real.pi * x)| := by
    have e : Real.pi * x = Real.pi * t + round x * Real.pi := by rw [ht]; ring
    rw [e, Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |((-1 : ℝ)) ^ round x| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [h1, one_mul]
    have h2 : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      have hb : Real.pi * |t| ≤ Real.pi :=
        mul_le_of_le_one_right Real.pi_pos.le (by linarith only [ht2])
      have hn := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (abs_nonneg t)) hb
      rcases abs_cases t with ⟨a, -⟩ | ⟨a, -⟩
      · rw [a] at hn ⊢; rw [abs_of_nonneg hn]
      · rw [a, mul_neg, Real.sin_neg] at hn ⊢
        rw [abs_of_nonpos (by linarith only [hn])]
    rw [h2]
    have h3 := Real.mul_le_sin (x := Real.pi * |t|)
      (mul_nonneg Real.pi_pos.le (abs_nonneg t)) (by
        have := mul_le_mul_of_nonneg_left ht2 Real.pi_pos.le
        linarith only [this])
    have e2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
      field_simp
    linarith only [h3, e2]
  have h1x : (37 : ℝ) / 2 ≤ 1 - x := by linarith only [hx]
  have hG : (((17 : ℕ).factorial : ℝ)) * 4 ≤ Real.Gamma (1 - x) := by
    have g17 : lgam 17 = Real.log (16 : ℕ).factorial := by
      rw [lgam_pos_eq (by norm_num), show (17 : ℝ) = (16 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
    have g18 : lgam 18 = Real.log (17 : ℕ).factorial := by
      rw [lgam_pos_eq (by norm_num), show (18 : ℝ) = (17 : ℕ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
    have hd : lgam 18 - lgam 17 = Real.log 17 := by
      rw [g17, g18, Nat.factorial_succ 16, Nat.cast_mul, Real.log_mul (by positivity)
        (by positivity)]
      norm_num
    have s := slope3 (a := 17) (b := 18) (c := 1 - x) (by norm_num) (by norm_num)
      (by linarith only [h1x])
    rw [hd] at s
    have h2 : (18 : ℝ) - 17 = 1 := by norm_num
    rw [h2, mul_one] at s
    have l17 : 2 * Real.log 4 ≤ Real.log 17 := by
      have e : 2 * Real.log 4 = Real.log 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [e]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ 1 - x - 18 by linarith only [h1x])
      (show 0 ≤ Real.log 17 by linarith only [l17, l4])
    have h4 : Real.log (((17 : ℕ).factorial : ℝ) * 4) ≤ lgam (1 - x) := by
      rw [Real.log_mul (by positivity) (by norm_num), ← g18]
      linarith only [s, h3, l17]
    rw [lgam_pos_eq (by linarith only [h1x])] at h4
    exact (Real.log_le_log_iff (by positivity) (Real.Gamma_pos_of_pos (by linarith only [h1x]))).1
      h4
  have hG0 : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith only [h1x])
  have hs0 : 0 < |Real.sin (Real.pi * x)| :=
    lt_of_lt_of_le (by have := lt_of_lt_of_le (by positivity) htlo; linarith only [this]) hsin
  have hGx : |Real.Gamma x| ≤ 1 / 2 := by
    have e : |Real.Gamma x| = Real.pi / (|Real.sin (Real.pi * x)| * Real.Gamma (1 - x)) := by
      have h1 := congrArg abs hr
      rw [abs_mul, abs_of_pos hG0, abs_div, abs_of_pos Real.pi_pos] at h1
      rw [← div_div, ← h1, mul_div_cancel_right₀ _ hG0.ne']
    rw [e, div_le_iff₀ (mul_pos hs0 hG0)]
    have h2 : 2 * (1 / 2 ^ 48) ≤ |Real.sin (Real.pi * x)| :=
      (mul_le_mul_of_nonneg_left htlo (by norm_num)).trans hsin
    have h3 := mul_le_mul h2 hG (by positivity) hs0.le
    have h4 : (4 : ℝ) ≤ 2 * (1 / 2 ^ 48) * ((17 : ℕ).factorial * 4) / 2 := by
      norm_num [Nat.factorial]
    linarith only [h3, h4, Real.pi_le_four]
  have hGx0 : 0 < |Real.Gamma x| := by
    have := congrArg abs hr
    rw [abs_mul, abs_of_pos hG0, abs_div, abs_of_pos Real.pi_pos] at this
    refine (abs_nonneg _).lt_of_ne fun h => ?_
    rw [← h, zero_mul] at this
    exact (div_pos Real.pi_pos hs0).ne this
  have h5 : lgam x ≤ -(1 / 2) := by
    have h6 := Real.log_le_log hGx0 hGx
    have h7 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h8 := Real.log_two_gt_d9
    rw [lgam]; linarith only [h6, h7, h8]
  exact le_trans (by linarith only [h5]) (neg_le_abs _)

/-- **Negative arguments** outside p0's zero cells: `|log |Γ(x)|| ≥ 1/64`. -/
theorem lgam_neg_lb {x : ℝ} (hx : x ≤ -1 / 2) (hnp : ∀ n : ℕ, x ≠ -n)
    (hgrid : x ≤ -16 → ∃ N : ℤ, x = N * 2 ^ (-48 : ℤ))
    (hcell : ∀ z ∈ F64.Data.zc.drop 2, (dq z.rw : ℝ) < |x - dq z.ch|) :
    1 / 64 ≤ |lgam x| := by
  have hz : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
  rcases lt_or_ge (-16) x with h1 | h1
  · rw [← hz]
    refine lower_real F64.Cert.Low.ok h1 (by linarith only [hx]) hnp fun z hzm => ?_
    rw [← List.take_append_drop 2 F64.Data.zc, List.mem_append] at hzm
    rcases hzm with h | h
    · have h2 := zc_first
      rw [List.all_eq_true] at h2
      have h3 := h2 z h
      rw [decide_eq_true_eq] at h3
      have h4 : (dq z.rw : ℝ) < (dq z.ch : ℝ) := by exact_mod_cast h3
      have h5 := neg_le_abs (x - (dq z.ch : ℝ))
      linarith only [h4, h5, hx]
    · exact hcell z h
  obtain ⟨N, hN⟩ := hgrid h1
  rcases lt_or_ge (-35 / 2) x with h2 | h2
  · rw [← hz]
    have h16 : x < -16 := lt_of_le_of_ne h1 (by simpa using hnp 16)
    exact lower_grid hN h2 h16 (by simpa using hnp 17)
  · exact lgam_far h2 hnp hN

end Mathri.Lgamma
