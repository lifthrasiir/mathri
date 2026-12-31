/-
What the residual `(R, g)` of the program has to satisfy (`RGood`), and what follows: the step is within 4 ulp where its test passes (`RGood.step`), and
the sign of `R` puts the root on the right side of `x` but for 3 ulp (`RGood.below`, `RGood.above`).
-/
module

public import Mathri.Special.GammaIncInv.Flow
public import Mathri.Special.GammaIncInv.F64.StepOk
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc FloatLib.Numerics

/-- `log(v/P)` or `log(v/Q)` at `x`. -/
noncomputable def resL (c : Bool) (a x v : ℝ) : ℝ := Real.log (v / pqR c a x)

/-- The residual `R` and the slope `g` at `x`, for the value `v` of `P` or `Q`; from `|log(v/F)|` of its own size on, only the sign of `R` counts. -/
structure RGood (c : Bool) (a x v : ℝ) (R g : Binary64) : Prop where
  fR : Fin64 R
  fg : Fin64 g
  eR : |val R - resL c a x v| ≤ 287 / 100 / 2 ^ 53 * |slp c a x| + 1 / 2 ^ 50 * |resL c a x v|
  eS : |val R - resL c a x v| * scS a x (slp c a x) ≤ 1 / 2 ^ 23 * |slp c a x| + 1 / 2 ^ 50 * |resL c a x v| * scS a x (slp c a x)
  eg : |val g - slp c a x| ≤ 1 / 2 ^ 46 * |slp c a x|
  G1 : 1 / 2 ^ 800 ≤ |slp c a x|
  L1 : |resL c a x v| ≤ 2 ^ 19

/-- What is left where `v` is far from `P` or `Q`: only the sign of `R` counts, and the step's test fails. -/
structure RFar (c : Bool) (a x v : ℝ) (R g : Binary64) : Prop where
  fR : Fin64 R
  fg : Fin64 g
  g0 : val g ≠ 0
  g1 : |val g| ≤ 1
  R1 : |val g| ≤ |val R|
  R2 : |val R| ≤ 2 ^ 480 * |val g|
  L0 : 0 < val R ∧ 0 < resL c a x v ∨ val R < 0 ∧ resL c a x v < 0

variable {c : Bool} {a x v X : ℝ} {R g : Binary64}

theorem scS_le {a x G : ℝ} {n : ℝ} (x0 : 0 < x) (h1 : |G| ≤ n) (h2 : |a| ≤ n) (h3 : x + 1 ≤ n) (n1 : 1 ≤ n) : scS a x G ≤ 3 * n := by
  refine max_le (max_le (by linarith only [h1, n1]) ?_) ?_
  · have := abs_sub (a - x) G
    have h := abs_sub a x
    rw [abs_of_pos x0] at h
    linarith only [this, h, h1, h2, h3]
  · refine (Real.sqrt_le_sqrt (show x + 1 ≤ n ^ 2 by have := mul_le_mul_of_nonneg_left n1 (by linarith only [n1] : 0 ≤ n); rw [sq]; linarith only [this, h3])).trans ?_
    rw [Real.sqrt_sq (by linarith only [n1])]; linarith only [n1]

/-- Where the test passes the residual is small. -/
theorem RGood.small {a x : Binary64} (H : RGood c (val a) (val x) v R g) (fa : Fin64 a) (fx : Fin64 x) (x0 : 0 < val x) (S2 : scS (val a) (val x) (slp c (val a) (val x)) ≤ 2 ^ 100)
    (hk : (stepT a x R g).2.1 < d64 4553139223271571456) :
    |resL c (val a) (val x) v| * scS (val a) (val x) (slp c (val a) (val x)) ≤ 1 / 3900 * |slp c (val a) (val x)| := by
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := val a) (G := slp c (val a) (val x)) x0
  obtain ⟨fR, fg, eR, eS, eg, G1, L1⟩ := H
  set G := slp c (val a) (val x) with hG
  set S := scS (val a) (val x) G with hS
  set L := resL c (val a) (val x) v with hL
  have S0 : 0 < S := by linarith only [S1]
  have G0 : 0 < |G| := lt_of_lt_of_le (by positivity) G1
  have eg' : |val g - G| ≤ 1 / 2 ^ 46 * S := eg.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
  have gl : (1 - 1 / 2 ^ 46) * |G| ≤ |val g| := by
    have := abs_sub_abs_le_abs_sub G (val g); rw [abs_sub_comm] at this; linarith only [this, eg]
  have gu : |val g| ≤ (1 + 1 / 2 ^ 46) * |G| := by
    have := abs_sub_abs_le_abs_sub (val g) G; linarith only [this, eg]
  have g0 : 0 < |val g| := lt_of_lt_of_le (mul_pos (by norm_num) G0) gl
  have gn : val g ≠ 0 := abs_pos.1 g0
  have L0 := abs_nonneg L
  have G2 : |G| ≤ 2 ^ 100 := s1.trans S2
  have iG : 1 / |G| ≤ 2 ^ 800 := by
    have := one_div_le_one_div_of_le (by positivity) G1; rwa [one_div_one_div] at this
  have ig : 1 / |val g| ≤ 2 * (1 / |G|) := by
    rw [mul_one_div, div_le_div_iff₀ g0 G0]; linarith only [gl, G0]
  have p20 : (2 : ℝ) ^ 19 * 2 ^ 800 = 2 ^ 819 := by rw [← pow_add]
  have p1 : (1 : ℝ) ≤ 2 ^ 819 := one_le_pow₀ (by norm_num)
  have rb : |val R| * (1 / |G|) ≤ 2 ^ 821 := by
    have h1 := abs_sub_abs_le_abs_sub (val R) L
    have h2 : |val R| ≤ 2 * |L| + 1 * |G| := by linarith only [h1, eR, L0, G0]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 / |G|)
    have h4 := mul_le_mul L1 iG (by positivity) (by positivity)
    have h5 : 1 * |G| * (1 / |G|) = 1 := by field_simp
    rw [add_mul, h5] at h3
    have h6 : (2 : ℝ) ^ 821 = 4 * 2 ^ 819 := by rw [show 821 = 819 + 2 by norm_num, pow_add]; ring
    linarith only [h3, h4, h6, p20, p1]
  have vb : |val R / val g| ≤ 2 ^ 822 := by
    rw [abs_div, div_eq_mul_one_div]
    have := mul_le_mul_of_nonneg_left ig (abs_nonneg (val R))
    have h6 : (2 : ℝ) ^ 822 = 2 * 2 ^ 821 := by rw [← pow_succ']
    linarith only [this, rb, h6]
  have fu : Fin64 (R / g) := div_fin fR fg gn (vb.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ue := roundAt_err (val R / val g)
  rw [← div_val fg fu, show (u : ℝ) = 1 / 2 ^ 53 from u_val] at ue
  have eta : (η : ℝ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; rfl]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 100) := by
    rw [div_mul_div_comm, one_mul, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (1 : ℝ) / 2 ^ 100 ≤ 1 := by norm_num
  have ub : |val (R / g)| ≤ 2 ^ 850 := by
    have h1 := abs_sub_abs_le_abs_sub (val (R / g)) (val R / val g)
    have h2 : (2 : ℝ) ^ 822 * 2 ≤ 2 ^ 850 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ≤ 2 ^ 822 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 822))
    linarith only [h1, h2, h4, vb, ue, eta, t1, t2]
  obtain ⟨wh, -, -⟩ := coefs S1 S2 fa fx fg s1 s2 x0.le s3 eg'
  have hs := scale_ok fx fg fu x0 S2 ub eg' wh hk
  rw [← hS] at hs
  -- the quotient times the scale
  have q1 : |val R / val g| * S ≤ 1 / 3990 := by
    have h1 := abs_sub_abs_le_abs_sub (val R / val g) (val (R / g))
    rw [abs_sub_comm] at h1
    have h2 : |val R / val g| ≤ (1 + 1 / 2 ^ 50) * |val (R / g)| + 1 / 2 ^ 29 * (1 / 2 ^ 100) := by linarith only [h1, ue, eta, t1, abs_nonneg (val (R / g))]
    have h3 := mul_le_mul_of_nonneg_right h2 S0.le
    have h4 : (1 : ℝ) / 2 ^ 100 * S ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact S2
    rw [add_mul, mul_assoc (1 + _ : ℝ), mul_assoc (1 / 2 ^ 29 : ℝ)] at h3
    generalize 1 / 2 ^ 100 * S = q at h3 h4
    linarith only [h3, h4, hs]
  have q2 : |val R| * S ≤ 1 / 3980 * |G| := by
    have h1 : |val R| = |val R / val g| * |val g| := by rw [← abs_mul, div_mul_cancel₀ _ gn]
    rw [h1, mul_right_comm]
    refine (mul_le_mul q1 gu (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [G0]
  have h1 := abs_sub_abs_le_abs_sub L (val R)
  rw [abs_sub_comm] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 S0.le
  have h3 : 0 ≤ |L| * S := mul_nonneg L0 S0.le
  linarith only [h2, eS, q2, h3, G0]

/-- **The step on a good residual.** `X` is the true value: `P(a, X) = v`, or `Q`. -/
theorem RGood.step {a x : Binary64} (H : RGood c (val a) (val x) v R g) (a0 : 0 < val a) (fa : Fin64 a) (fx : Fin64 x) (x1 : 1 / 2 ^ 1000 ≤ val x) (x2 : val x ≤ 2 ^ 200)
    (S2 : scS (val a) (val x) (slp c (val a) (val x)) ≤ 2 ^ 100) (X0 : 0 < X) (hX : pqR c (val a) X = v)
    (hk : (stepT a x R g).2.1 < d64 4553139223271571456) : Close64 (stepT a x R g).1 X 2 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) x1
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := val a) (G := slp c (val a) (val x)) x0
  have F := flow c a0 x0
  obtain ⟨r1, r2⟩ := flow_root c a0 x0 X0 hX
  have small := H.small fa fx x0 S2 hk
  have G0 := abs_nonneg (slp c (val a) (val x))
  have g0 : slp c (val a) (val x * Real.exp 0) = slp c (val a) (val x) := by rw [Real.exp_zero, mul_one]
  have L0 := abs_nonneg (resL c (val a) (val x) v)
  have Ls : |resL c (val a) (val x) v| ≤ 1 / 3900 * |slp c (val a) (val x)| := by
    have := mul_le_mul_of_nonneg_left S1 L0; linarith only [this, small]
  have := step_ok (ρ := 288 / 100) F r1 fa fx H.fR H.fg x1 x2 (by simp only [g0]; exact S2) (by simp only [g0]; exact H.G1)
    (H.L1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) le_rfl (by simp only [g0]; exact H.eR.trans (by linarith only [Ls, G0]))
    (by simp only [g0]; exact H.eS.trans (by linarith only [small, G0])) (by simp only [g0]; exact H.eg) hk
  rwa [r2] at this

/-- `log F` grows with `x` for `P` and falls for `Q`. -/
theorem flow_sgn (c : Bool) {a x X v : ℝ} (ha : 0 < a) (hx : 0 < x) (hX : 0 < X) (h : pqR c a X = v) :
    (0 < resL c a x v → if c then X < x else x < X) ∧ (resL c a x v < 0 → if c then x < X else X < x) := by
  have P1 := pqR_pos c ha hx
  have P2 := pqR_pos c ha hX
  have L : resL c a x v = Real.log (pqR c a X) - Real.log (pqR c a x) := by
    unfold resL; rw [← h, Real.log_div P2.ne' P1.ne']
  rw [L, sub_pos, sub_neg, Real.log_lt_log_iff P1 P2, Real.log_lt_log_iff P2 P1]
  have m : ∀ {y z : ℝ}, 0 < y → 0 < z → igamma a y < igamma a z → y < z := fun hy hz h => by
    by_contra k
    rcases (not_lt.1 k).lt_or_eq with k | k
    · exact absurd (igamma_strict ha hz k) (not_lt.2 h.le)
    · rw [k] at h; exact lt_irrefl _ h
  cases c
  · exact ⟨fun h => m hx hX h, fun h => m hX hx h⟩
  · have e : ∀ y, pqR true a y = 1 - igamma a y := fun _ => rfl
    rw [e, e]
    exact ⟨fun h => m hX hx (by linarith only [h]), fun h => m hx hX (by linarith only [h])⟩

/-- Where the sign of `R` is wrong, the root is within 3 ulp. -/
theorem RGood.near (H : RGood c a x v R g) (a0 : 0 < a) (x0 : 0 < x) (X0 : 0 < X) (hX : pqR c a X = v) (h : |resL c a x v| ≤ |val R - resL c a x v|) :
    |X - x| ≤ 29 / 10 / 2 ^ 53 * x := by
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := a) (G := slp c a x) x0
  have F := flow c a0 x0
  obtain ⟨r1, r2⟩ := flow_root c a0 x0 X0 hX
  have g0 : slp c a (x * Real.exp 0) = slp c a x := by rw [Real.exp_zero, mul_one]
  obtain ⟨-, -, eR, eS, -, G1, -⟩ := H
  change _ = _ + resL c a x v at r1
  set G := slp c a x with hG
  set S := scS a x G with hS
  set L := resL c a x v with hL
  have S0 : 0 < S := by linarith only [S1]
  have G0 : 0 < |G| := lt_of_lt_of_le (by positivity) G1
  have L0 := abs_nonneg L
  have w1 : |L / G| ≤ 2871 / 1000 / 2 ^ 53 := by
    rw [abs_div, div_le_iff₀ G0]; linarith only [h, eR, L0, G0]
  have w2 : |L / G| * S ≤ 1 / 3000 := by
    have h1 := mul_le_mul_of_nonneg_right h S0.le
    rw [abs_div, div_mul_eq_mul_div, div_le_iff₀ G0]
    have := mul_nonneg L0 S0.le
    linarith only [h1, eS, this, G0]
  have r3 := (F.series (u := L / G) (r := Real.log (X / x)) (S := S) s3 S0 (by simp only [g0]; exact s1) (by simp only [g0]; exact s2) w2
    (by simp only [g0]; rw [div_mul_cancel₀ _ (abs_pos.1 G0)]; exact r1)).1
  set r := Real.log (X / x) with hr
  have r4 : |r| ≤ 2885 / 1000 / 2 ^ 53 := by linarith only [r3, w1]
  have b := Real.abs_exp_sub_one_sub_id_le (x := r) (r4.trans (by norm_num))
  have c2 : r ^ 2 ≤ 1 / 10 ^ 5 * |r| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (r4.trans (by norm_num)) (abs_nonneg _)
  have d := abs_add_le (Real.exp r - 1 - r) r
  rw [sub_add_cancel] at d
  have e : X - x = (Real.exp r - 1) * x := by rw [sub_mul, one_mul, mul_comm, r2]
  rw [e, abs_mul, abs_of_pos x0]
  exact mul_le_mul_of_nonneg_right (by linarith only [b, c2, d, r4]) x0.le

/-- A residual whose sign says on which side the root is. -/
def RSgn (c : Bool) (x X : ℝ) (R : Binary64) : Prop :=
  (val R ≤ 0 → if c then x * (1 - 29 / 10 / 2 ^ 53) ≤ X else X ≤ x * (1 + 29 / 10 / 2 ^ 53)) ∧
    (0 ≤ val R → if c then X ≤ x * (1 + 29 / 10 / 2 ^ 53) else x * (1 - 29 / 10 / 2 ^ 53) ≤ X)

theorem RGood.sgn (H : RGood c a x v R g) (a0 : 0 < a) (x0 : 0 < x) (X0 : 0 < X) (hX : pqR c a X = v) : RSgn c x X R := by
  obtain ⟨s1, s2⟩ := flow_sgn c a0 x0 X0 hX
  have N := H.near a0 x0 X0 hX
  have k : 0 < 29 / 10 / 2 ^ 53 * x := by positivity
  constructor
  · intro h
    rcases lt_or_ge (resL c a x v) 0 with l | l
    · have := s2 l
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> linarith only [this, k]
    · have := abs_le.1 (N (by rw [abs_of_nonneg l, abs_of_nonpos (by linarith only [h, l])]; linarith only [h]))
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · linarith only [this.2]
      · linarith only [this.1]
  · intro h
    rcases lt_or_ge 0 (resL c a x v) with l | l
    · have := s1 l
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> linarith only [this, k]
    · have := abs_le.1 (N (by rw [abs_of_nonpos l, abs_of_nonneg (by linarith only [h, l])]; linarith only [h]))
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · linarith only [this.1]
      · linarith only [this.2]

theorem RFar.sgn (H : RFar c a x v R g) (a0 : 0 < a) (x0 : 0 < x) (X0 : 0 < X) (hX : pqR c a X = v) : RSgn c x X R := by
  have k : 0 < 29 / 10 / 2 ^ 53 * x := by positivity
  have F := flow_sgn c a0 x0 X0 hX
  rcases H.L0 with ⟨h0, h⟩ | ⟨h0, h⟩
  · have := F.1 h
    refine ⟨fun h => absurd h0 (by linarith only [h]), fun _ => ?_⟩
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> linarith only [this, k]
  · have := F.2 h
    refine ⟨fun _ => ?_, fun h => absurd h0 (by linarith only [h])⟩
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> linarith only [this, k]

end Mathri.Special.GammaIncInv.F64
