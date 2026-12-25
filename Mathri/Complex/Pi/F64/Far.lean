/-
The parts of `sinh(π(u + iv))` and `cosh(π(u + iv))` within 16 ulp for `|u| > 222`, as the product of the
four factors of `Mathri.Complex.Sinh.F64.Last`.
-/
module

public import Mathri.Complex.Pi.F64.Main
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-- `((s·e^400)·e^(|πa| - 800))·h` as computed. -/
def farF (e : Binary64 → Binary64) (a s h : Binary64) : Binary64 :=
  s * e c400 * (e (signF (piH * a) (piH * a) - c800) +
    e (signF (piH * a) (piH * a) - c800) * signF a (lowF a)) * h

section

variable {e : Fn1D} (he : Exp.ExpSpec64CR e.run)
include he

/-- `e^(|πa| - 800)` within `3·2^-53`. -/
theorem rel_B {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ 480) (h222 : 222 ≤ |val a|) :
    Rel (e.run (signF (piH * a) (piH * a) - c800) +
      e.run (signF (piH * a) (piH * a) - c800) * signF a (lowF a))
      (Real.exp (|Real.pi * val a| - 800)) (3 * uu) ∧ 697 ≤ |Real.pi * val a| := by
  obtain ⟨⟨f1, hT, -⟩, f2, h5⟩ := arg_spec ha h
  have hL := low_le ha h
  have hT1 : 697 ≤ |Real.pi * val a| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_gt_d4.le h222 (by norm_num) Real.pi_pos.le
    norm_num at this ⊢; linarith only [this]
  refine ⟨?_, hT1⟩
  obtain ⟨g1, g2⟩ := signF_abs f1
  obtain ⟨g3, g4⟩ := signF_spec ha f2
  set T := Real.pi * val a with hTd
  set P := val (piH * a) with hPd
  have hL1 : (1 : ℝ) / 2 ^ 41 ≤ 1 / 1000 := by norm_num
  have hL2 := hL.trans hL1
  -- the signs agree
  have hsg : |T| - |P| = (if val a < 0 then -(T - P) else T - P) := by
    have hp := Real.pi_pos
    obtain ⟨k1, k2⟩ := abs_le.1 hL2
    split_ifs with h0
    · have e1 : T < 0 := mul_neg_of_pos_of_neg hp h0
      have e2 : P < 0 := by
        rw [abs_of_neg e1] at hT1; linarith only [k1, hT1]
      rw [abs_of_neg e1, abs_of_neg e2]; ring
    · have e1 : 0 ≤ T := mul_nonneg hp.le (not_lt.1 h0)
      have e2 : 0 < P := by
        rw [abs_of_nonneg e1] at hT1; linarith only [k2, hT1]
      rw [abs_of_nonneg e1, abs_of_pos e2]
  have hL' : |(|T| - |P|)| ≤ 1 / 2 ^ 41 := (abs_abs_sub_abs_le _ _).trans hL
  have hl' : |val (signF a (lowF a)) - (|T| - |P|)| ≤ 2 ^ (-90 : ℤ) := by
    rw [g4, hsg]
    split_ifs
    · rw [show -val (lowF a) - -(T - P) = -(val (lowF a) - (T - P)) by ring, abs_neg]; exact h5
    · exact h5
  obtain ⟨k1, k2⟩ := abs_le.1 (hL'.trans hL1)
  have hP1 : |P| ≤ 1508 + 1 / 1000 := by linarith only [k1, hT]
  have hP2 : 696 ≤ |P| := by linarith only [k2, hT1]
  have fd : Fin64 (signF (piH * a) (piH * a) - c800) := F64.sub_fin g1 c800_spec.1 (by
    rw [g2, c800_spec.2, abs_le]
    have : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
      le_trans (by norm_num : (1000 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    generalize (2 : ℝ) ^ (1023 : ℤ) = m at this ⊢
    exact ⟨by linarith only [hP2, this], by linarith only [hP1, this]⟩)
  have vd : val (signF (piH * a) (piH * a) - c800) = |P| - 800 := by
    rw [F64.sub_val fd, F64.sterbenz (F64.onGrid_val g1) (F64.onGrid_val c800_spec.1)
      (by rw [g2, c800_spec.2]; linarith only [hP1]) (by rw [g2, c800_spec.2]; linarith only [hP2]),
      g2, c800_spec.2]
  have hB := rel_exp709 he fd (by rw [vd]; linarith only [hP2]) (by rw [vd]; linarith only [hP1])
  rw [vd] at hB
  have hW := Real.exp_pos (|P| - 800)
  set W := Real.exp (|P| - 800) with hWd
  set L := |T| - |P| with hLd
  have e1 : Real.exp (|T| - 800) = W * Real.exp L := by
    rw [hWd, ← Real.exp_add]; congr 1; rw [hLd]; ring
  have h6 := Real.abs_exp_sub_one_sub_id_le (hL'.trans (by norm_num) : |L| ≤ 1)
  refine corr hB hB (abs_of_pos hW).le (abs_of_pos hW).le g3 hl' (hL'.trans (by norm_num)) ?_ ?_ ?_ ?_
  · rw [e1, show W * Real.exp L - (W + W * L) = W * (Real.exp L - 1 - L) by ring, abs_mul,
      abs_of_pos hW]
    have := mul_le_mul_of_nonneg_left h6 hW.le
    have h7 := mul_nonneg hW.le (sq_nonneg L)
    linarith only [this, h7]
  · rw [abs_of_pos (Real.exp_pos _), e1]
    have h7 : (1 : ℝ) / 7 ≤ Real.exp L := by
      have := Real.add_one_le_exp L
      linarith only [this, k1]
    have := mul_le_mul_of_nonneg_left h7 hW.le
    linarith only [this]
  · rw [hWd, show |P| - 800 = -(800 - |P|) by ring, Real.exp_neg,
      show (-200 : ℤ) = -((200 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (Real.exp_pos _) (exp_le_two_pow 200 (by norm_num; linarith only [hP2]))
  · exact exp_le_two_pow 1022 (by norm_num; linarith only [hP1])

/-- The last factor, with `q` in it. -/
theorem rel_Hk {k : Binary64} {q d : ℝ} (hk : Fin64 k ∧ val k = q) (hq0 : 1 / 2 ^ 100 ≤ q) (hq : q ≤ 1)
    (hd : |d| ≤ 2 ^ (-100 : ℤ)) :
    Rel (e.run c400 * chalf) (Real.exp 400 / 2 * (1 + d)) (3 * uu) ∧
    Rel (e.run c400 * chalf * k) (Real.exp 400 / 2 * (1 + d) * q) (3 * uu) ∧
      (2 : ℝ) ^ (400 : ℤ) ≤ Real.exp 400 / 2 * (1 + d) ∧
      (2 : ℝ) ^ (400 : ℤ) ≤ Real.exp 400 / 2 * (1 + d) * q := by
  obtain ⟨h1, h2⟩ := rel_H he hd
  have hq1 : 0 < q := lt_of_lt_of_le (by positivity) hq0
  have hpos : 0 < Real.exp 400 / 2 * (1 + d) := lt_of_lt_of_le (by positivity) h2
  have h3 : (2 : ℝ) ^ (400 : ℤ) ≤ Real.exp 400 / 2 * (1 + d) * q := by
    have := mul_le_mul h2 hq0 (by positivity) hpos.le
    refine le_trans (le_of_eq ?_) this
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  refine ⟨h1.mono (by norm_num [uu]), ?_, (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h2, h3⟩
  refine h1.mul (k := 0) ⟨hk.1, by rw [hk.2]; simp⟩ (by positivity) (by norm_num [uu]) (.inr ⟨?_, ?_⟩)
    (by norm_num [uu])
  · rw [abs_of_pos (mul_pos hpos hq1)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h3
  · rw [abs_of_pos (mul_pos hpos hq1)]
    refine (mul_le_of_le_one_right hpos.le hq).trans ?_
    have h4 := (exp400).2
    have h5 : d ≤ 1 := (le_abs_self d).trans (hd.trans (by norm_num))
    have h6 := mul_le_mul_of_nonneg_left (show 1 + d ≤ 2 by linarith only [h5])
      (show 0 ≤ Real.exp 400 / 2 by positivity)
    have h7 : (2 : ℝ) ^ 578 ≤ 2 ^ (1022 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by linarith only [h6]) (h4.trans h7)

/-- **A part beyond 222**: `y·q·C` for `C = e^|πu|/2·(1 + d)`, the last factor `H` standing for
`e^400/2·(1 + d')·q`. -/
theorem part_far {u s H : Binary64} {y q d C : ℝ} (hu : Fin64 u) (h222 : 222 < |val u|)
    (hC : C = Real.exp |Real.pi * val u| / 2 * (1 + d)) (hd : |d| ≤ 2 ^ (-100 : ℤ))
    (hs : Rel s y (uu + 2 ^ (-90 : ℤ))) (y1 : |y| ≤ 1) (y0 : y ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |y|)
    (hq0 : 0 < q) (yq : y ≠ 0 → (2 : ℝ) ^ (-1100 : ℤ) ≤ |y| * q)
    (hH : ∀ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) → Rel H (Real.exp 400 / 2 * (1 + d) * q) (3 * uu) ∧
      (2 : ℝ) ^ (400 : ℤ) ≤ Real.exp 400 / 2 * (1 + d) * q) :
    F64.Close64 (farF e.run (cutU u) s H) (C * (y * q)) 4 := by
  obtain ⟨f1, c1, c2⟩ := cutU_spec hu
  have hp := Real.pi_pos
  have h222' : 222 ≤ |val (cutU u)| := by
    rcases c2 with h | ⟨h, -⟩
    · rw [h]; exact h222.le
    · rw [h]; norm_num
  obtain ⟨hB, hT⟩ := rel_B he f1 c1 h222'
  have mk : ∀ d : ℝ, |d| ≤ 2 ^ (-100 : ℤ) → Factors s (e.run c400)
      (e.run (signF (piH * cutU u) (piH * cutU u) - c800) +
        e.run (signF (piH * cutU u) (piH * cutU u) - c800) * signF (cutU u) (lowF (cutU u))) H y
      (Real.exp (|Real.pi * val (cutU u)| - 800)) (Real.exp 400 / 2 * (1 + d) * q) (3 * uu) (3 * uu) := by
    intro d hd
    refine ⟨hs, rel_A he, hB, (hH d hd).1, by positivity, by norm_num [uu], by positivity, le_rfl, y1,
      fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (y0 h), ?_, (hH d hd).2⟩
    rw [show |Real.pi * val (cutU u)| - 800 = -(800 - |Real.pi * val (cutU u)|) by ring, Real.exp_neg,
      show (-150 : ℤ) = -((150 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (Real.exp_pos _) (exp_le_two_pow 150
      (le_trans (by linarith only [hT] : _ ≤ (103 : ℝ)) (by norm_num)))
  have hp4 : (5 * uu + 3 * uu + 3 * uu + 2 ^ (-78 : ℤ)) * 2 ^ (53 : ℤ) + 1 / 2 ≤ (2 : ℝ) ^ (4 : ℤ) := by
    norm_num [uu]
  have hE : ∀ t : ℝ, Real.exp 400 * Real.exp (t - 800) * (Real.exp 400 / 2) = Real.exp t / 2 := by
    intro t
    rw [show Real.exp t = Real.exp 400 * Real.exp (t - 800) * Real.exp 400 by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    ring
  rcases c2 with h | ⟨h, h480, hsg⟩
  · have := four_close hp4 (mk d hd)
    rw [h] at this
    have e1 : C * (y * q) = y * Real.exp 400 * Real.exp (|Real.pi * val u| - 800) *
        (Real.exp 400 / 2 * (1 + d) * q) := by
      rw [hC, ← hE]; ring
    rw [e1]; exact this
  · have F := mk 0 (by rw [abs_zero]; positivity)
    by_cases h0 : y = 0
    · have := four_close hp4 F
      subst h0
      simp only [zero_mul, mul_zero] at this ⊢
      exact this
    have hT2 : 1507 ≤ |Real.pi * val (cutU u)| := by
      rw [abs_mul, abs_of_pos hp, h]
      have := Real.pi_gt_d4
      norm_num at this ⊢; linarith only [this]
    have hT3 : |Real.pi * val (cutU u)| ≤ |Real.pi * val u| := by
      rw [abs_mul, abs_mul, h]
      exact mul_le_mul_of_nonneg_left h480.le (abs_nonneg _)
    set t := |Real.pi * val (cutU u)|
    have h3 : (2 : ℝ) ^ 1027 ≤ |y| * q * (Real.exp t / 2) := by
      have h4 := two_pow_le_exp 2170 (a := t) (le_trans (by norm_num) hT2)
      have h5 : (2 : ℝ) ^ 1027 = 2 ^ (-1100 : ℤ) * (2 ^ 2128 / 2) := by
        have h9 : (2 : ℝ) ^ 2128 / 2 = 2 ^ 2127 := by
          rw [div_eq_iff (by norm_num), ← pow_succ]
        rw [h9, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact congrArg _ (by norm_num)
      have h6 : (2 : ℝ) ^ 2128 ≤ 2 ^ 2170 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [h5]
      exact mul_le_mul (yq h0) (div_le_div_of_nonneg_right (h6.trans h4) (by norm_num)) (by positivity)
        (by positivity)
    have h7 := four_big F h0 (by
      rw [show y * Real.exp 400 * Real.exp (t - 800) * (Real.exp 400 / 2 * (1 + 0) * q) =
          y * (q * (Real.exp 400 * Real.exp (t - 800) * (Real.exp 400 / 2))) by ring, hE, abs_mul,
        abs_of_pos (show 0 < q * (Real.exp t / 2) by positivity), ← mul_assoc]
      exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h3)
    have hd1 : -(1 / 2 : ℝ) ≤ d := by
      have := (abs_le.1 (hd.trans (show (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 by norm_num))).1; exact this
    have hC1 : Real.exp t / 2 / 2 ≤ C := by
      have h8 := Real.exp_le_exp.2 hT3
      have h9 := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ Real.exp |Real.pi * val u| / 2 by positivity)
      rw [hC, mul_add, mul_one]
      linarith only [h8, h9]
    have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
    have hCq : 0 < C * q := mul_pos hC0 hq0
    refine .inr ⟨h7.trans (infOf64_congr ?_), ?_⟩
    · rw [show C * (y * q) = y * (C * q) by ring]
      exact ⟨fun h => mul_neg_of_neg_of_pos h hCq, fun h => neg_of_mul_neg_left h hCq.le⟩
    have h10 := mul_le_mul_of_nonneg_left hC1 (show 0 ≤ |y| * q by positivity)
    have h11 : F64.max64 ≤ 2 ^ 1024 := by
      rw [F64.max64_def]; exact sub_le_self _ (by positivity)
    have h12 : (0 : ℝ) ≤ 2 ^ (4 : ℤ) * F64.ulp (C * (y * q)) := mul_nonneg (by positivity) (ulp64_nonneg _)
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right h12)
    rw [abs_mul, abs_mul, abs_of_pos hC0, abs_of_pos hq0]
    rw [show 1027 = 1024 + 3 by norm_num, pow_add] at h3
    have h14 : (0 : ℝ) < 2 ^ 1024 := by positivity
    generalize (2 : ℝ) ^ 1024 = m at h3 h11 h14
    linarith only [h3, h10, h11, h14]

end

end Mathri.Complex.Pi
