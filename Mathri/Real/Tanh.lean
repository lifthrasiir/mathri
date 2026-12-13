/-
Real facts behind the binary64 `tanh` (`Mathri.Sinh.tanhF64`):

* `tanh_poly`: on `[0, 1/8]`, `tanh a` is within `a·2^-58` of `a·(1 + s·P(s))`, `s = a²`, with `P`
  the binary64 Taylor coefficients `C3 … C15` (`thP`);
* `tanh_tiny`: on `[-1/8, 1/8]`, `|tanh x - x| ≤ |x|³/2`;
* `tanh_exp`: `tanh a = (1/2 - A)/(1/2 + A)` with `A = e^(-2a)/2`;
* `tanh_big`: from `19` up, `tanh a` is within `2^-53` below `1`.

The bounds near `0` write `sinh a - p·cosh a` with Taylor's polynomials of `e^±a` to degree 13
(`Real.exp_bound`), and the polynomial part as `a·s·R(s)`, `|R(s)| ≤ Σ|r_i|/64^i` (`hb_abs_le`).
-/
module

public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Finset

/-! ## Polynomials from coefficient lists -/

/-- `c₀ + x·(c₁ + x·(…))`. -/
noncomputable def hb : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * hb cs x

/-- `|c₀| + b·(|c₁| + b·(…))`. -/
def hbAbs : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, b => |c| + b * hbAbs cs b

private theorem hbAbs_nonneg (cs : List ℚ) {b : ℚ} (hb0 : 0 ≤ b) : 0 ≤ hbAbs cs b := by
  induction cs with
  | nil => simp [hbAbs]
  | cons c cs ih => simp only [hbAbs]; have := abs_nonneg c; positivity

theorem hb_abs_le (cs : List ℚ) {x : ℝ} {b : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ b) :
    |hb cs x| ≤ hbAbs cs b := by
  induction cs with
  | nil => simp [hb, hbAbs]
  | cons c cs ih =>
    simp only [hb, hbAbs]; push_cast
    have hB : (0 : ℝ) ≤ (hbAbs cs b : ℝ) := by
      exact_mod_cast hbAbs_nonneg cs (by exact_mod_cast h0.trans h1)
    calc |(c : ℝ) + x * hb cs x| ≤ |(c : ℝ)| + x * |hb cs x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |(c : ℝ)| + b * (hbAbs cs b : ℝ) := by
          have := mul_le_mul h1 ih (abs_nonneg _) (h0.trans h1); linarith only [this]

/-! ## `tanh` near `0` -/

/-- The even part of Taylor's polynomial of `e^a` to degree 13, in `s = a²`. -/
noncomputable def expCs (s : ℝ) : ℝ :=
  1 + s * (1 / 2 + s * (1 / 24 + s * (1 / 720 + s * (1 / 40320 + s * (1 / 3628800 +
    s * (1 / 479001600))))))

/-- The odd part of Taylor's polynomial of `e^a` to degree 13, over `a`, in `s = a²`. -/
noncomputable def expSd (s : ℝ) : ℝ :=
  1 + s * (1 / 6 + s * (1 / 120 + s * (1 / 5040 + s * (1 / 362880 + s * (1 / 39916800 +
    s * (1 / 6227020800))))))

private theorem exp_taylor13 {x : ℝ} (h : |x| ≤ 1) :
    |Real.exp x - (expCs (x ^ 2) + x * expSd (x ^ 2))| ≤ |x| ^ 14 / 2 ^ 32 := by
  have e := Real.exp_bound h (n := 14) (by norm_num)
  have s1 : ∑ i ∈ range 14, x ^ i / (i.factorial : ℝ) = expCs (x ^ 2) + x * expSd (x ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, expCs, expSd]; push_cast; ring
  rw [s1] at e
  refine e.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 14 := by positivity
  simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast
  nlinarith

/-- `|tanh a - p| ≤ |sinh a - p·cosh a|` for `|p| ≤ 1`, and that from the Taylor polynomials. -/
theorem tanh_poly_gen {a p : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hp : |p| ≤ 1) :
    |Real.tanh a - p| ≤ |a * expSd (a ^ 2) - p * expCs (a ^ 2)| + a ^ 14 / 2 ^ 32 := by
  have e1 := exp_taylor13 (x := a) (by rw [abs_of_nonneg h0]; exact h1)
  have e2 := exp_taylor13 (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at e1
  rw [abs_neg, abs_of_nonneg h0, neg_sq] at e2
  have hc : 1 ≤ Real.cosh a := by
    have q1 := Real.add_one_le_exp a
    have q2 := Real.add_one_le_exp (-a)
    rw [Real.cosh_eq]; linarith only [q1, q2]
  have hc0 : 0 < Real.cosh a := by linarith only [hc]
  have key : Real.tanh a - p = (Real.sinh a - p * Real.cosh a) / Real.cosh a := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hs : Real.sinh a - p * Real.cosh a = (a * expSd (a ^ 2) - p * expCs (a ^ 2)) +
      ((1 - p) * (Real.exp a - (expCs (a ^ 2) + a * expSd (a ^ 2))) -
        (1 + p) * (Real.exp (-a) - (expCs (a ^ 2) + -a * expSd (a ^ 2)))) / 2 := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hp' := abs_le.1 hp
  have b1 : |(1 - p) * (Real.exp a - (expCs (a ^ 2) + a * expSd (a ^ 2)))| ≤
      (1 - p) * (a ^ 14 / 2 ^ 32) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hp'.2])]
    exact mul_le_mul_of_nonneg_left e1 (by linarith only [hp'.2])
  have b2 : |(1 + p) * (Real.exp (-a) - (expCs (a ^ 2) + -a * expSd (a ^ 2)))| ≤
      (1 + p) * (a ^ 14 / 2 ^ 32) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hp'.1])]
    exact mul_le_mul_of_nonneg_left e2 (by linarith only [hp'.1])
  have hsb : |Real.sinh a - p * Real.cosh a| ≤
      |a * expSd (a ^ 2) - p * expCs (a ^ 2)| + a ^ 14 / 2 ^ 32 := by
    rw [hs]
    have b1' := abs_le.1 b1
    have b2' := abs_le.1 b2
    have q := abs_le.1 (le_refl |a * expSd (a ^ 2) - p * expCs (a ^ 2)|)
    rw [abs_le]; constructor <;> linarith only [b1'.1, b1'.2, b2'.1, b2'.2, q.1, q.2]
  rw [key, abs_div, abs_of_pos hc0]
  refine (div_le_self (abs_nonneg _) hc).trans hsb

/-- A bound of `tanh a - p` on `[0, 1/8]` from the coefficients of
`(a·Sd - p·Cs)/(a·s)` as a polynomial in `s`. -/
theorem tanh_poly_hb {a p : ℝ} (R : List ℚ) {B : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 8) (hp : |p| ≤ 1)
    (hR : a * expSd (a ^ 2) - p * expCs (a ^ 2) = a * a ^ 2 * hb R (a ^ 2))
    (hB : hbAbs R (1 / 64) ≤ B) :
    |Real.tanh a - p| ≤ a * a ^ 2 * B + a ^ 14 / 2 ^ 32 := by
  have g := tanh_poly_gen h0 (h1.trans (by norm_num)) hp
  rw [hR] at g
  have hs1 : a ^ 2 ≤ ((1 / 64 : ℚ) : ℝ) := by push_cast; nlinarith only [h0, h1]
  have hh := hb_abs_le R (sq_nonneg a) hs1
  have hBr : ((hbAbs R (1 / 64) : ℚ) : ℝ) ≤ B := by exact_mod_cast hB
  have ha3 : 0 ≤ a * a ^ 2 := by positivity
  refine g.trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_nonneg ha3]
  exact mul_le_mul_of_nonneg_left (hh.trans hBr) ha3

/-- The binary64 Taylor coefficients `C3 … C15` of `tanh`, as a polynomial in `s = a²`. -/
noncomputable def thP (s : ℝ) : ℝ :=
  -6004799503160661 / 2 ^ 54 + s * (4803839602528529 / 2 ^ 55 + s * (-1944411267690119 / 2 ^ 55 +
    s * (3151725453510781 / 2 ^ 57 + s * (-5109307421409853 / 2 ^ 59 + s * (258840103791599 / 2 ^ 56 +
    s * (-6713851087910371 / 2 ^ 62))))))

/-- The coefficients of `(Sd - (1 + s·P)·Cs)/s`. -/
def thR : List ℚ :=
  [1 / 6 - 1 / 2 - (-6004799503160661 / 2 ^ 54),
   1 / 120 - 1 / 24 - (-6004799503160661 / 2 ^ 54) / 2 - 4803839602528529 / 2 ^ 55,
   1 / 5040 - 1 / 720 - (-6004799503160661 / 2 ^ 54) / 24 - (4803839602528529 / 2 ^ 55) / 2 -
     (-1944411267690119 / 2 ^ 55),
   1 / 362880 - 1 / 40320 - (-6004799503160661 / 2 ^ 54) / 720 - (4803839602528529 / 2 ^ 55) / 24 -
     (-1944411267690119 / 2 ^ 55) / 2 - 3151725453510781 / 2 ^ 57,
   1 / 39916800 - 1 / 3628800 - (-6004799503160661 / 2 ^ 54) / 40320 -
     (4803839602528529 / 2 ^ 55) / 720 - (-1944411267690119 / 2 ^ 55) / 24 -
     (3151725453510781 / 2 ^ 57) / 2 - (-5109307421409853 / 2 ^ 59),
   1 / 6227020800 - 1 / 479001600 - (-6004799503160661 / 2 ^ 54) / 3628800 -
     (4803839602528529 / 2 ^ 55) / 40320 - (-1944411267690119 / 2 ^ 55) / 720 -
     (3151725453510781 / 2 ^ 57) / 24 - (-5109307421409853 / 2 ^ 59) / 2 - 258840103791599 / 2 ^ 56,
   -(-6004799503160661 / 2 ^ 54) / 479001600 - (4803839602528529 / 2 ^ 55) / 3628800 -
     (-1944411267690119 / 2 ^ 55) / 40320 - (3151725453510781 / 2 ^ 57) / 720 -
     (-5109307421409853 / 2 ^ 59) / 24 - (258840103791599 / 2 ^ 56) / 2 -
     (-6713851087910371 / 2 ^ 62),
   -(4803839602528529 / 2 ^ 55) / 479001600 - (-1944411267690119 / 2 ^ 55) / 3628800 -
     (3151725453510781 / 2 ^ 57) / 40320 - (-5109307421409853 / 2 ^ 59) / 720 -
     (258840103791599 / 2 ^ 56) / 24 - (-6713851087910371 / 2 ^ 62) / 2,
   -(-1944411267690119 / 2 ^ 55) / 479001600 - (3151725453510781 / 2 ^ 57) / 3628800 -
     (-5109307421409853 / 2 ^ 59) / 40320 - (258840103791599 / 2 ^ 56) / 720 -
     (-6713851087910371 / 2 ^ 62) / 24,
   -(3151725453510781 / 2 ^ 57) / 479001600 - (-5109307421409853 / 2 ^ 59) / 3628800 -
     (258840103791599 / 2 ^ 56) / 40320 - (-6713851087910371 / 2 ^ 62) / 720,
   -(-5109307421409853 / 2 ^ 59) / 479001600 - (258840103791599 / 2 ^ 56) / 3628800 -
     (-6713851087910371 / 2 ^ 62) / 40320,
   -(258840103791599 / 2 ^ 56) / 479001600 - (-6713851087910371 / 2 ^ 62) / 3628800,
   -(-6713851087910371 / 2 ^ 62) / 479001600]

theorem thR_eq (s : ℝ) : expSd s - (1 + s * thP s) * expCs s = s * hb thR s := by
  simp only [thR, hb, expSd, expCs, thP]; push_cast; ring

theorem thR_abs : hbAbs thR (1 / 64) ≤ 3 / 2 ^ 54 := by
  simp only [thR, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos]

/-- `|s·P(s)| ≤ 1/188` on `[0, 1/64]`. -/
theorem thP_small {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 64) : |s * thP s| ≤ s * (1 / 2) := by
  have : |thP s| ≤ 1 / 2 := by
    have := hb_abs_le [-6004799503160661 / 2 ^ 54, 4803839602528529 / 2 ^ 55,
      -1944411267690119 / 2 ^ 55, 3151725453510781 / 2 ^ 57, -5109307421409853 / 2 ^ 59,
      258840103791599 / 2 ^ 56, -6713851087910371 / 2 ^ 62] (b := 1 / 64) h0
      (by push_cast; exact h1)
    have e : hb [-6004799503160661 / 2 ^ 54, 4803839602528529 / 2 ^ 55,
      -1944411267690119 / 2 ^ 55, 3151725453510781 / 2 ^ 57, -5109307421409853 / 2 ^ 59,
      258840103791599 / 2 ^ 56, -6713851087910371 / 2 ^ 62] s = thP s := by
      simp only [hb, thP]; push_cast; ring
    rw [e] at this
    refine this.trans ?_
    simp only [hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos]
  rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left this h0

/-- **`tanh` on `[0, 1/8]`**: within `a·2^-58` of `a·(1 + s·P(s))`. -/
theorem tanh_poly {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 8) :
    |Real.tanh a - a * (1 + a ^ 2 * thP (a ^ 2))| ≤ a / 2 ^ 58 := by
  have hs0 := sq_nonneg a
  have hs1 : a ^ 2 ≤ 1 / 64 := by nlinarith only [h0, h1]
  have hP := abs_le.1 (thP_small hs0 hs1)
  have hp : |a * (1 + a ^ 2 * thP (a ^ 2))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    have : |1 + a ^ 2 * thP (a ^ 2)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hs0]
    nlinarith only [this, h0, h1, abs_nonneg (1 + a ^ 2 * thP (a ^ 2))]
  have g := tanh_poly_hb thR h0 h1 hp (by
      rw [show a * expSd (a ^ 2) - a * (1 + a ^ 2 * thP (a ^ 2)) * expCs (a ^ 2) =
        a * (expSd (a ^ 2) - (1 + a ^ 2 * thP (a ^ 2)) * expCs (a ^ 2)) by ring, thR_eq]
      ring) thR_abs
  refine g.trans ?_
  push_cast
  have ha2 : a ^ 2 ≤ 1 / 64 := hs1
  have ha13 : a ^ 13 ≤ 1 / 8 ^ 13 := by
    calc a ^ 13 ≤ (1 / 8) ^ 13 := pow_le_pow_left₀ h0 h1 13
      _ = 1 / 8 ^ 13 := by norm_num
  have e14 : a ^ 14 = a * a ^ 13 := by ring
  have t1 : a * a ^ 2 * (3 / 2 ^ 54) ≤ a * (1 / 64) * (3 / 2 ^ 54) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 h0) (by norm_num)
  have t2 : a * a ^ 13 ≤ a * (1 / 8 ^ 13) := mul_le_mul_of_nonneg_left ha13 h0
  rw [e14]
  linarith only [t1, t2, h0]

/-- The coefficients of `(Sd - Cs)/s`. -/
def thR0 : List ℚ :=
  [1 / 6 - 1 / 2, 1 / 120 - 1 / 24, 1 / 5040 - 1 / 720, 1 / 362880 - 1 / 40320,
   1 / 39916800 - 1 / 3628800, 1 / 6227020800 - 1 / 479001600]

/-- `tanh a` within `a³/2` of `a` on `[0, 1/8]`. -/
theorem tanh_tiny_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 8) : |Real.tanh a - a| ≤ a ^ 3 / 2 := by
  have hp : |a| ≤ 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have g := tanh_poly_hb thR0 (B := 1 / 2 - 1 / 64) h0 h1 hp (by
      simp only [thR0, hb, expSd, expCs]; push_cast; ring)
    (by simp only [thR0, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos])
  refine g.trans ?_
  have ha11 : a ^ 11 ≤ 1 / 8 ^ 11 := by
    calc a ^ 11 ≤ (1 / 8) ^ 11 := pow_le_pow_left₀ h0 h1 11
      _ = 1 / 8 ^ 11 := by norm_num
  have e14 : a ^ 14 = a ^ 3 * a ^ 11 := by ring
  have h3 : 0 ≤ a ^ 3 := by positivity
  have t2 : a ^ 3 * a ^ 11 ≤ a ^ 3 * (1 / 8 ^ 11) := mul_le_mul_of_nonneg_left ha11 h3
  rw [e14, show a * a ^ 2 = a ^ 3 by ring]
  push_cast
  linarith only [t2, h3]

/-- **`tanh x` within `|x|³/2` of `x`** on `[-1/8, 1/8]`. -/
theorem tanh_tiny {x : ℝ} (h : |x| ≤ 1 / 8) : |Real.tanh x - x| ≤ |x| ^ 3 / 2 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢; exact tanh_tiny_nonneg hx h
  · rw [abs_of_neg hx] at h ⊢
    have := tanh_tiny_nonneg (a := -x) (by linarith only [hx]) h
    rwa [Real.tanh_neg, show -Real.tanh x - -x = -(Real.tanh x - x) by ring, abs_neg] at this

/-! ## `tanh` from `e^(-2a)` -/

/-- `tanh a = (1/2 - A)/(1/2 + A)` with `A = e^(-2a)/2`. -/
theorem tanh_exp (a : ℝ) :
    Real.tanh a = (1 / 2 - Real.exp (-2 * a) / 2) / (1 / 2 + Real.exp (-2 * a) / 2) := by
  have hA := Real.exp_pos a
  have hB := Real.exp_pos (-a)
  have hm : Real.exp (-2 * a) = Real.exp (-a) * Real.exp (-a) := by
    rw [← Real.exp_add]; ring_nf
  have hp : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hm]
  have h1 : 0 < 1 / 2 + Real.exp (-a) * Real.exp (-a) / 2 := by positivity
  rw [div_eq_div_iff (by positivity) h1.ne']
  linear_combination (Real.exp (-a) / 2) * hp

/-- `e^(-2a) ≤ 0.7806` from `a = 1/8` up. -/
theorem exp_m2a_le {a : ℝ} (h : 1 / 8 ≤ a) : Real.exp (-2 * a) ≤ 7806 / 10000 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 2 * a) (by linarith only [h])
  have hp : Real.exp (2 * a) * Real.exp (-2 * a) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos (-2 * a)
  have h2 : 1 + 1 / 4 + 1 / 32 ≤ Real.exp (2 * a) := by nlinarith only [h1, h]
  nlinarith only [h2, hp, h0]

/-- **From `19` up, `tanh a` is within `2^-53` below `1`.** -/
theorem tanh_big {a : ℝ} (h : 19 ≤ a) : 1 - 1 / 2 ^ 53 ≤ Real.tanh a ∧ Real.tanh a < 1 := by
  rw [tanh_exp]
  set E := Real.exp (-2 * a) with hE
  have h0 : 0 < E := Real.exp_pos _
  -- `e^38 ≥ 2^54`, from `log 2 < 0.6932`
  have hl := Real.log_two_lt_d9
  have h38 : Real.exp (54 * Real.log 2) ≤ Real.exp (2 * a) :=
    Real.exp_le_exp.2 (by linarith only [hl, h])
  rw [show (54 : ℝ) = ((54 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h38
  have hp : Real.exp (2 * a) * E = 1 := by rw [hE, ← Real.exp_add]; simp
  have hE55 : E * 2 ^ 54 ≤ 1 := by
    have := Real.exp_pos (2 * a)
    nlinarith only [h38, hp, h0]
  have hd : 0 < 1 / 2 + E / 2 := by positivity
  rw [le_div_iff₀ hd, div_lt_one hd]
  constructor
  · nlinarith only [hE55, h0]
  · linarith only [h0]

end Mathri.Sinh
