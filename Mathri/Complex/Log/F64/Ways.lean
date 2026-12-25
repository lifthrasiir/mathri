/-
The three ways of `Mathri.Complex.Log.F64.Re`, on arguments known to a few `2^-53`: `log(W)/(2L)`
away from 1 (`far_close`), `log1p(T)/(2L)` near it (`near_close`), and the shift by `600 log 2/L`
(`scaled_close`), each within 8 ulp.
-/
module

public import Mathri.Complex.Log.F64.Re
import Mathri.Complex.Log.Real
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 OnGrid fmt)

set_option exponentiation.threshold 2000

/-- Halving a binary64 value is exact but for half a subnormal. -/
private theorem half_grid {x : ℝ} (h : OnGrid x) :
    |Model.roundAt fmt (1 / 2 * x) - 1 / 2 * x| ≤ halfSub := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  have e1 : 1 / 2 * ((m : ℝ) * 2 ^ e) = m * 2 ^ (e - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  rw [e1]
  rcases eq_or_lt_of_le he with rfl | he'
  · by_cases h0 : (m : ℝ) * 2 ^ (-1074 - 1 : ℤ) = 0
    · rw [h0, F64.roundAt_of_onGrid F64.onGrid_zero, sub_self, abs_zero]; exact eta_pos.le
    · have hlt : |(m : ℝ) * 2 ^ (-1074 - 1 : ℤ)| < 2 ^ (-1021 : ℤ) := by
        rw [abs_mul, abs_of_pos (F64.two_zpow_pos _)]
        have : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
        have h2 := mul_lt_mul_of_pos_right this (F64.two_zpow_pos (-1074 - 1))
        refine h2.trans_le ?_
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have a := Model.abs_roundAt_sub_le fmt ((m : ℝ) * 2 ^ (-1074 - 1 : ℤ))
      have b := F64.ulp_le_of_lt h0 le_rfl hlt
      refine a.trans ?_
      have c : Model.halfUlpAt fmt ((m : ℝ) * 2 ^ (-1074 - 1 : ℤ)) =
          F64.ulp ((m : ℝ) * 2 ^ (-1074 - 1 : ℤ)) / 2 := by unfold Model.halfUlpAt F64.ulp; ring
      rw [c]
      have d : (2 : ℝ) ^ (-1021 - 53 : ℤ) = 2 * halfSub := by
        rw [← halfSub_facts.2.2]; norm_num
      rw [d] at b
      exact (div_le_div_of_nonneg_right b (by norm_num)).trans (le_of_eq (by ring))
  · rw [F64.roundAt_of_onGrid ⟨m, e - 1, rfl, hm, by omega⟩, sub_self, abs_zero]; exact eta_pos.le

/-- Half of a correctly rounded value of `z`, `z` near `w`. -/
private theorem half_near {R : Binary64} {z w a b : ℝ} (fR : Fin64 R)
    (hR : val R = Model.roundAt fmt z) (h : |z - w| ≤ a * |w| + b) :
    Fin64 (d64 wHalf * R) ∧ |val (d64 wHalf * R) - w / 2| ≤
      (a + 1 / 2 ^ 53 + 1 / 2 ^ 53 * a) * |w / 2| + (1 / 2 + 1 / 2 ^ 54) * b +
        3 / 2 * halfSub := by
  obtain ⟨fH, vH⟩ := wHalf_spec
  have bR : |val R| ≤ (Model.posMaxFinite fmt).toReal :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ fR
  have f := F64.mul_fin_max fH fR (by
    rw [vH, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith only [bR, abs_nonneg (val R)])
  refine ⟨f, ?_⟩
  have h1 := half_grid (F64.onGrid_val fR)
  rw [← vH, ← F64.mul_val f, vH] at h1
  have h2 := rn_err z
  rw [← hR] at h2
  have h3 := abs_sub_abs_le_abs_sub z w
  have h4 := abs_add_le (val (d64 wHalf * R) - 1 / 2 * val R) (1 / 2 * ((val R - z) + (z - w)))
  rw [show val (d64 wHalf * R) - 1 / 2 * val R + 1 / 2 * ((val R - z) + (z - w)) =
    val (d64 wHalf * R) - w / 2 by ring, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h4
  have h5 := abs_add_le (val R - z) (z - w)
  have e : |w / 2| = |w| / 2 := by rw [abs_div]; norm_num
  rw [e]
  linarith only [h, h1, h2, h3, h4, h5]

/-! ## `u² + y²` away from the ends of the range -/

/-- The computed sum of squares of `P`, `Q` near `p`, `q`. -/
theorem nF_near {P Q : Binary64} {p q : ℝ} (fP : Fin64 P) (fQ : Fin64 Q)
    (hP : |val P - p| ≤ 1 / 2 ^ 53 * |p| + 2 ^ (-1074 : ℤ))
    (hQ : |val Q - q| ≤ 1 / 2 ^ 53 * |q| + 2 ^ (-1074 : ℤ))
    (hp : |p| ≤ 2 ^ 505) (hq : |q| ≤ 2 ^ 505) (hV : 1 / 2 ^ 1002 ≤ p ^ 2 + q ^ 2) :
    Fin64 (nF P Q) ∧
      |val (nF P Q) - (p ^ 2 + q ^ 2)| ≤ 401 / 100 * (1 / 2 ^ 53) * (p ^ 2 + q ^ 2) := by
  have sq : ∀ {P : Binary64} {p : ℝ}, Fin64 P → |val P - p| ≤ 1 / 2 ^ 53 * |p| + 2 ^ (-1074 : ℤ) →
      |p| ≤ 2 ^ 505 → Fin64 (P * P) ∧ |val (P * P) - p ^ 2| ≤
        3001 / 1000 * (1 / 2 ^ 53) * p ^ 2 + 1 / 2 ^ 1070 := by
    intro P p fP hP hp
    have e0 : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by norm_num
    have e1 : halfSub = 1 / 2 ^ 1075 := by
      show (2 : ℝ) ^ (-1075 : ℤ) = _; norm_num
    rw [e0] at hP
    have p0 := abs_nonneg p
    have hs : |p| * |p| = p ^ 2 := by rw [← sq_abs, pow_two]
    -- the error of the square
    have h1 : |val P * val P - p ^ 2| ≤ 20001 / 10000 * (1 / 2 ^ 53) * p ^ 2 + 1 / 2 ^ 1073 := by
      have e : val P * val P - p ^ 2 = (val P - p) * ((val P - p) + 2 * p) := by ring
      have a := abs_add_le (val P - p) (2 * p)
      rw [abs_mul, abs_two] at a
      rw [e, abs_mul]
      have b := mul_le_mul hP a (abs_nonneg _) (by positivity)
      have c := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 1 / 2 ^ 53 * |p| + 1 / 2 ^ 1074)
      -- `2^-1074 |p|` is below a tiny part of `p²`, or tiny itself
      have d : 1 / 2 ^ 1074 * |p| ≤ 1 / 2 ^ 100 * (|p| * |p|) + 1 / 2 ^ 1080 := by
        by_cases h : 1 / 2 ^ 900 ≤ |p|
        · have := mul_le_mul_of_nonneg_right h p0
          have t : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := by norm_num
          have t' := mul_le_mul_of_nonneg_right t p0
          have t2 : (0 : ℝ) ≤ 1 / 2 ^ 1080 := by positivity
          linarith only [this, t', t2]
        · have t' := mul_le_mul_of_nonneg_left (not_le.1 h).le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1074)
          have t : (1 : ℝ) / 2 ^ 1074 * (1 / 2 ^ 900) ≤ 1 / 2 ^ 1080 := by norm_num
          have t2 := mul_nonneg p0 p0
          linarith only [t, t', t2]
      have t3 : (1 : ℝ) / 2 ^ 1074 * (1 / 2 ^ 1074) ≤ 1 / 2 ^ 1080 := by norm_num
      have t4 : (0 : ℝ) < 1 / 2 ^ 1080 := by positivity
      have t5 : (1 : ℝ) / 2 ^ 1073 = 2 ^ 7 * (1 / 2 ^ 1080) := by norm_num
      have t6 := mul_nonneg p0 p0
      rw [← hs, t5]
      generalize (1 : ℝ) / 2 ^ 1074 * (1 / 2 ^ 1074) = g at *
      linarith only [b, c, d, t3, t4, t6]
    have h2 : p ^ 2 ≤ 2 ^ 1010 := by
      rw [← hs, show (2 : ℝ) ^ 1010 = 2 ^ 505 * 2 ^ 505 by norm_num]
      exact mul_le_mul hp hp p0 (by positivity)
    have h3 := abs_sub_abs_le_abs_sub (val P * val P) (p ^ 2)
    rw [abs_of_nonneg (sq_nonneg p)] at h3
    have f := F64.mul_fin fP fP (by
      have t : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 13 * 2 ^ 1010 := by norm_num
      have t2 : (1 : ℝ) ≤ 2 ^ 1010 := one_le_pow₀ (by norm_num)
      have t3 : (1 : ℝ) / 2 ^ 1073 ≤ 1 := by norm_num
      rw [t]; linarith only [h1, h2, h3, t2, t3, sq_nonneg p])
    refine ⟨f, ?_⟩
    have h4 := rn_err (val P * val P)
    rw [← F64.mul_val f, e1] at h4
    have h5 := abs_sub_le (val (P * P)) (val P * val P) (p ^ 2)
    have t1 : (1 : ℝ) / 2 ^ 1073 = 4 * (1 / 2 ^ 1075) := by norm_num
    have t2 : (1 : ℝ) / 2 ^ 1070 = 32 * (1 / 2 ^ 1075) := by norm_num
    have t3 : (0 : ℝ) < 1 / 2 ^ 1075 := by positivity
    rw [t1] at h1
    rw [t2]
    linarith only [h1, h3, h4, h5, t3, sq_nonneg p]
  obtain ⟨f1, h1⟩ := sq fP hP hp
  obtain ⟨f2, h2⟩ := sq fQ hQ hq
  have t0 : (1 : ℝ) / 2 ^ 1070 = 1 / 2 ^ 68 * (1 / 2 ^ 1002) := by norm_num
  rw [t0] at h1 h2
  have p2 := sq_nonneg p
  have q2 := sq_nonneg q
  have b : ∀ {p : ℝ}, |p| ≤ 2 ^ 505 → p ^ 2 ≤ 2 ^ 1010 := by
    intro p hp
    rw [← sq_abs, show (2 : ℝ) ^ 1010 = (2 ^ 505) ^ 2 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have b1 := b hp
  have b2 := b hq
  have e : val (P * P) + val (Q * Q) - (p ^ 2 + q ^ 2) =
      (val (P * P) - p ^ 2) + (val (Q * Q) - q ^ 2) := by ring
  have h3 : |val (P * P) + val (Q * Q) - (p ^ 2 + q ^ 2)| ≤
      3002 / 1000 * (1 / 2 ^ 53) * (p ^ 2 + q ^ 2) := by
    rw [e]
    have := abs_add_le (val (P * P) - p ^ 2) (val (Q * Q) - q ^ 2)
    linarith only [this, h1, h2, hV]
  have h4 := abs_sub_abs_le_abs_sub (val (P * P) + val (Q * Q)) (p ^ 2 + q ^ 2)
  rw [abs_of_nonneg (add_nonneg p2 q2)] at h4
  have f := F64.add_fin f1 f2 (by
    have t : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 13 * 2 ^ 1010 := by norm_num
    rw [t]; linarith only [h3, h4, b1, b2, p2, q2])
  refine ⟨f, ?_⟩
  have h5 := add_rel (F64.onGrid_val f1) (F64.onGrid_val f2)
  rw [← F64.add_val f] at h5
  have h6 := abs_sub_le (val (P * P + Q * Q)) (val (P * P) + val (Q * Q)) (p ^ 2 + q ^ 2)
  change |val (P * P + Q * Q) - _| ≤ _
  linarith only [h3, h4, h5, h6, p2, q2]

/-- `log` of a perturbed argument. -/
private theorem log_near {V N : ℝ} (hV : 0 < V)
    (h : |N - V| ≤ 401 / 100 * (1 / 2 ^ 53) * V) :
    0 < N ∧ |Real.log N - Real.log V| ≤ 4011 / 1000 * (1 / 2 ^ 53) := by
  have a := (abs_le.1 h).1
  have hN : 0 < N := by linarith only [a, hV]
  refine ⟨hN, ?_⟩
  rw [← Real.log_div hN.ne' hV.ne']
  have hr : |N / V - 1| ≤ 401 / 100 * (1 / 2 ^ 53) := by
    rw [div_sub_one hV.ne', abs_div, abs_of_pos hV, div_le_iff₀ hV]; exact h
  have := log1p_lip (T := 0) (T' := N / V - 1) (r := 401 / 100 * (1 / 2 ^ 53)) (by norm_num)
    (by norm_num) (abs_le.1 hr).1
  rw [add_zero, Real.log_one, sub_zero, sub_zero, show 1 + (N / V - 1) = N / V by ring] at this
  refine this.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  exact hr.trans (by norm_num)

private theorem div_near {a b e L : ℝ} (hL : 69 / 100 ≤ L) (h : |a - b| ≤ e) :
    |a / L - b / L| ≤ 1 / L * e := by
  have hL0 : 0 < L := by linarith only [hL]
  rw [← sub_div, abs_div, abs_of_pos hL0, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## The three ways -/

section

variable {sc : Option Nat} {kw : ℕ} {L : ℝ} {lg lp : Binary64 → Binary64}

/-- From the logarithm itself, for `u² + y²` away from 1. -/
theorem far_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {N : Binary64} {V : ℝ}
    (fN : Fin64 N) (hV : 0 < V) (h : |val N - V| ≤ 401 / 100 * (1 / 2 ^ 53) * V)
    (h2 : val N ≤ 1 / 2 ∨ 2 ≤ val N) :
    F64.Close64 (d64 wHalf * lg N) (Real.log V / L / 2) 3 := by
  obtain ⟨hL, hi0, -⟩ := hs.inv
  obtain ⟨hN, hp⟩ := log_near hV h
  obtain ⟨fR, vR⟩ := hl.lg_rn N fN hN
  -- `|log V| ≥ 0.6931`
  have hlo : 6931 / 10000 ≤ |Real.log V| := by
    have hg := Real.log_two_gt_d9
    rcases h2 with h2 | h2
    · have a := Real.log_le_log hN h2
      rw [one_div, Real.log_inv] at a
      have b := neg_le_abs (Real.log V)
      have c := (abs_le.1 hp).1
      norm_num at hg c ⊢; linarith only [a, b, c, hg]
    · have a := Real.log_le_log (by norm_num) h2
      have b := le_abs_self (Real.log V)
      have c := (abs_le.1 hp).2
      norm_num at hg c ⊢; linarith only [a, b, c, hg]
  have h3 := div_near hs.lo hp
  have ev : |Real.log V / L| = 1 / L * |Real.log V| := by
    rw [abs_div, abs_of_pos hL]; ring
  have h4 : |Real.log (val N) / L - Real.log V / L| ≤ 58 / 10 * (1 / 2 ^ 53) * |Real.log V / L| + 0 := by
    rw [ev]
    have := mul_le_mul_of_nonneg_left hlo hi0.le
    linarith only [h3, this, hi0]
  obtain ⟨f, h5⟩ := half_near fR vR h4
  refine close64_of_rel (k := 681 / 100 * (1 / 2 ^ 53)) (j := 1) f (by positivity) zero_le_one ?_
    (by norm_num)
  have e74 := halfSub_facts.2.2
  rw [e74]
  linarith only [h5, abs_nonneg (Real.log V / L / 2), eta_pos]

/-- From `log1p`, for `u² + y²` near 1. -/
theorem near_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {R : Binary64} {T : ℝ}
    (fR : Fin64 R) (hT : -(1 / 2 + 1 / 2 ^ 40) ≤ T)
    (h : |val R - T| ≤ 9 / 4 * (1 / 2 ^ 53) * |T| + 10 * halfSub) :
    F64.Close64 (d64 wHalf * lp R) (Real.log (1 + T) / L / 2) 3 := by
  obtain ⟨hL, hi0, hi1⟩ := hs.inv
  have hη := eta_pos
  have e74 := halfSub_facts.2.2
  have hη2 : halfSub ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := halfSub_facts.2.1.trans (by norm_num)
  have ev : |Real.log (1 + T) / L| = 1 / L * |Real.log (1 + T)| := by
    rw [abs_div, abs_of_pos hL]; ring
  have hb := le_abs_log1p (T := T) (by norm_num at hT; linarith only [hT])
  have hT0 := abs_nonneg T
  by_cases hs' : |T| ≤ 1 / 2 ^ 900
  · -- a tiny `T`: `log(1 + T)` is `T`
    have hs2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := by norm_num
    have hT1 : |val R| ≤ 1 / 2 ^ 70 := by
      have := abs_sub_abs_le_abs_sub (val R) T
      norm_num at *; linarith only [this, h, hs', hs2, hη2]
    have a1 := (abs_le.1 hT1).1
    have a2 := (abs_le.1 (hs'.trans hs2)).1
    obtain ⟨fL, vL⟩ := hl.lp_rn R fR (by norm_num at a1; linarith only [a1])
    have h1 := log1p_lip (T := T) (T' := val R) (r := 1 / 2 ^ 70) (by norm_num)
      (by norm_num at a2 ⊢; linarith only [a2]) a1
    have h2 : |val R - T| / (1 - 1 / 2 ^ 70) ≤ (1 + 1 / 2 ^ 60) * |val R - T| := by
      rw [div_le_iff₀ (by norm_num)]
      have := abs_nonneg (val R - T)
      norm_num; linarith only [this]
    have h3 : |T| ≤ (1 + 1 / 2 ^ 60) * |Real.log (1 + T)| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
      rw [mul_div_assoc', le_div_iff₀ (by linarith only [hT0])]
      have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 ^ 80 → t * (1 + t) ≤ (1 + 1 / 2 ^ 60) * t := by
        intro t h0 h1
        have := mul_le_mul_of_nonneg_left h1 h0
        linarith only [this, h0]
      exact key _ hT0 (hs'.trans hs2)
    have h4 : |Real.log (1 + val R) - Real.log (1 + T)| ≤
        2251 / 1000 * (1 / 2 ^ 53) * |Real.log (1 + T)| + 1001 / 100 * halfSub := by
      have := abs_nonneg (Real.log (1 + T))
      linarith only [h1, h2, h3, h, hη, this]
    have h5 := div_near hs.lo h4
    have h6 : |Real.log (1 + val R) / L - Real.log (1 + T) / L| ≤
        2251 / 1000 * (1 / 2 ^ 53) * |Real.log (1 + T) / L| + 1452 / 100 * halfSub := by
      rw [ev]
      have := mul_le_mul_of_nonneg_right hi1 hη.le
      linarith only [h5, this, hη]
    obtain ⟨f, h7⟩ := half_near fL vL h6
    refine close64_of_rel (k := 326 / 100 * (1 / 2 ^ 53)) (j := 44 / 10) f (by positivity)
      (by norm_num) ?_ (by norm_num)
    rw [e74]
    linarith only [h7, abs_nonneg (Real.log (1 + T) / L / 2), hη]
  · have hs' := not_le.1 hs'
    have h' : |val R - T| ≤ 226 / 100 * (1 / 2 ^ 53) * |T| := by linarith only [h, hη2, hs']
    have key : -1 < val R ∧ |Real.log (1 + val R) - Real.log (1 + T)| ≤
        46 / 10 * (1 / 2 ^ 53) * |Real.log (1 + T)| := by
      rcases le_total 0 T with h0 | h0
      · -- `log(1 + T)` grows by less than its share
        rw [abs_of_nonneg h0] at h' hb
        have hp : 0 < 1 + T := by linarith only [h0]
        have hq : |(1 + val R) / (1 + T) - 1| ≤ 226 / 100 * (1 / 2 ^ 53) * (T / (1 + T)) := by
          rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, show 1 + val R - (1 + T) = val R - T by ring,
            ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h' hp.le
        have hq1 : T / (1 + T) ≤ 1 := by rw [div_le_one hp]; linarith only
        have hq0 : 0 ≤ T / (1 + T) := by positivity
        have hsm : |(1 + val R) / (1 + T) - 1| ≤ 1 / 2 := by linarith only [hq, hq1]
        have hR : -1 < val R := by
          have := (abs_le.1 h').1; linarith only [this, h0]
        refine ⟨hR, ?_⟩
        rw [← Real.log_div (by linarith only [hR]) hp.ne']
        refine (abs_log_le hq (by linarith only [hq1])).trans ?_
        have := abs_nonneg (Real.log (1 + T))
        linarith only [hb, this]
      · rw [abs_of_nonpos h0] at h'
        have a := (abs_le.1 h').1
        have hR : -(1 / 2 + 1 / 2 ^ 39) ≤ val R := by norm_num at hT ⊢; linarith only [a, hT, h0]
        have h1 := log1p_lip (T := T) (T' := val R) (r := 1 / 2 + 1 / 2 ^ 39) (by norm_num)
          (by norm_num at hT ⊢; linarith only [hT]) hR
        have h2 : -T ≤ |Real.log (1 + T)| := by
          have a := Real.log_le_sub_one_of_pos (show 0 < 1 + T by norm_num at hT; linarith only [hT])
          have b := neg_le_abs (Real.log (1 + T))
          linarith only [a, b]
        refine ⟨by norm_num at hR; linarith only [hR], h1.trans ?_⟩
        rw [div_le_iff₀ (by norm_num)]
        have := abs_nonneg (Real.log (1 + T))
        norm_num at h' h2 ⊢; linarith only [h', h2, this]
    obtain ⟨fL, vL⟩ := hl.lp_rn R fR key.1
    have h5 := div_near hs.lo key.2
    have h6 : |Real.log (1 + val R) / L - Real.log (1 + T) / L| ≤
        46 / 10 * (1 / 2 ^ 53) * |Real.log (1 + T) / L| + 0 := by
      rw [ev]; linarith only [h5]
    obtain ⟨f, h7⟩ := half_near fL vL h6
    refine close64_of_rel (k := 57 / 10 * (1 / 2 ^ 53)) (j := 1) f (by positivity)
      zero_le_one ?_ (by norm_num)
    rw [e74]
    linarith only [h7, abs_nonneg (Real.log (1 + T) / L / 2), hη]

/-- The last sum of the scaled way, on reals: `A` near `v`, `K` near `k`, and `v + k` not below
either. -/
private theorem shift_real {A K v k r : ℝ} (hA : |A - v| ≤ 21 / 20 * (1 / 2 ^ 53) * |v| + 1 / 2 ^ 48)
    (hK : |K - k| ≤ 2 * (1 / 2 ^ 53) * |k|) (h1 : |v| ≤ |v + k|) (h2 : |k| ≤ 5 / 4 * |v + k|)
    (h3 : 80 ≤ |v + k|) (hr : |r - (A + K)| ≤ 1 / 2 ^ 53 * |A + K|) :
    |r - (v + k)| ≤ 7 * (1 / 2 ^ 53) * |v + k| := by
  have e : A + K - (v + k) = (A - v) + (K - k) := by ring
  have a := abs_add_le (A - v) (K - k)
  rw [← e] at a
  have b := abs_sub_abs_le_abs_sub (A + K) (v + k)
  have c := abs_sub_le r (A + K) (v + k)
  linarith only [hA, hK, h1, h2, h3, hr, a, b, c]

/-- `V` between powers of two. -/
theorem log_between {V : ℝ} {a b : ℕ} (h0 : 0 < V) (h1 : V ≤ 2 ^ a) (h2 : 1 / 2 ^ b ≤ V) :
    Real.log V ≤ a * Real.log 2 ∧ -(b * Real.log 2) ≤ Real.log V := by
  constructor
  · rw [← Real.log_pow]; exact Real.log_le_log h0 h1
  · have := Real.log_le_log (by positivity) h2
    rwa [one_div, Real.log_inv, Real.log_pow] at this

/-- The scaled ways: `N` near `V = W·2^(∓1200)`. -/
theorem scaled_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {N K : Binary64}
    {V k v : ℝ} (fN : Fin64 N) (hV : 0 < V) (h : |val N - V| ≤ 401 / 100 * (1 / 2 ^ 53) * V)
    (fK : Fin64 K) (hK : |val K - k| ≤ 2 * (1 / 2 ^ 53) * |k|) (ev : v = Real.log V / L / 2 + k)
    (h1 : |Real.log V / L / 2| ≤ |v|) (h2 : |k| ≤ 5 / 4 * |v|) (h3 : 80 ≤ |v|) (h4 : |v| ≤ 2000) :
    Fin64 (d64 wHalf * lg N + K) ∧ F64.Close64 (d64 wHalf * lg N + K) v 3 := by
  obtain ⟨hL, hi0, hi1⟩ := hs.inv
  obtain ⟨hN, hp⟩ := log_near hV h
  obtain ⟨fR, vR⟩ := hl.lg_rn N fN hN
  have h5 := div_near hs.lo hp
  have h6 : |Real.log (val N) / L - Real.log V / L| ≤ 0 * |Real.log V / L| + 1 / 2 ^ 50 := by
    linarith only [h5, hi1]
  obtain ⟨fA, h7⟩ := half_near fR vR h6
  have hη := halfSub_facts.2.1
  have hη2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have hA : |val (d64 wHalf * lg N) - Real.log V / L / 2| ≤
      21 / 20 * (1 / 2 ^ 53) * |Real.log V / L / 2| + 1 / 2 ^ 48 := by
    linarith only [h7, hη, hη2, abs_nonneg (Real.log V / L / 2)]
  have big : (10000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have a1 := abs_sub_abs_le_abs_sub (val (d64 wHalf * lg N)) (Real.log V / L / 2)
  have a2 := abs_sub_abs_le_abs_sub (val K) k
  have a3 := abs_add_le (val (d64 wHalf * lg N)) (val K)
  obtain ⟨f, vf, -⟩ := F64.op_add fA fK (by linarith only [a1, a2, a3, hA, hK, h1, h2, h4, big])
  have r := add_rel (F64.onGrid_val fA) (F64.onGrid_val fK)
  rw [← vf] at r
  rw [ev] at h1 h2 h3 ⊢
  have := shift_real hA hK h1 h2 h3 r
  exact ⟨f, close64_of_rel (k := 7 * (1 / 2 ^ 53)) (j := 0) f (by positivity) le_rfl
    (by linarith only [this]) (by norm_num)⟩

end

end Mathri.Complex.Log
