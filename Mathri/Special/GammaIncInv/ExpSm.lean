/-
The exponent `-a·log x` for `a ≤ 1`, `x ≤ 1` (`GammaInc.eSAll`) with an error that is small against `a` (`eSAll_abs`), not only against the exponent,
which is up to `745·a`.
-/
module

public import Mathri.Special.GammaInc.ExpSAll
import all Mathri.Special.GammaInc.ExpE
import all Mathri.Special.GammaInc.ExpS
import all Mathri.Special.GammaInc.ExpSAll
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc

set_option exponentiation.threshold 2000

variable {one x X xs kd : Binary64} {i : ℕ} {k : ℤ}

/-- The pair near `x - 1 - log x`, absolutely. -/
theorem ePair_abs (b : Bool) (H : ERed one one x xs kd i k) (v1 : val one = 1) (x1 : val x ≤ 1) :
    |val (ePair b one one x xs kd i).1 + val (ePair b one one x xs kd i).2 - expT (val x)| ≤ 1 / 2 ^ 65 ∧ |val (ePair b one one x xs kd i).2| ≤ 1 / 2 ^ 20 := by
  obtain ⟨-, -, D1, D2, eq, -, -, ex, eT⟩ := parts b H
  suffices h : |val (ePair b one one x xs kd i).1 + val (ePair b one one x xs kd i).2 - expT (val x)| ≤ 1 / 2 ^ 65 ∧
      |expT (val x) - val (ePair b one one x xs kd i).1| ≤ 1 / 2 ^ 21 by
    refine ⟨h.1, ?_⟩
    have := abs_add_le (val (ePair b one one x xs kd i).1 + val (ePair b one one x xs kd i).2 - expT (val x)) (expT (val x) - val (ePair b one one x xs kd i).1)
    rw [show val (ePair b one one x xs kd i).1 + val (ePair b one one x xs kd i).2 - expT (val x) + (expT (val x) - val (ePair b one one x xs kd i).1) = val (ePair b one one x xs kd i).2 by ring] at this
    linarith only [this, h.1, h.2]
  by_cases hk : k = 0
  · obtain ⟨-, -, e1, e2⟩ := ePair_near b H
    rw [v1, div_one] at e1 e2
    rw [v1, div_one, div_one, hk, zpow_zero, mul_one] at ex
    rw [v1, div_one] at D1
    have T : expT (val x) ≤ 1 / 8 := by
      have x0 : 69 / 100 ≤ val x := by linarith only [ex, D1]
      unfold expT
      have s : Real.log (val x) = 2 * Real.log (√(val x)) := by rw [Real.log_sqrt (by linarith only [x0])]; ring
      have r0 : 0 < √(val x) := Real.sqrt_pos.2 (by linarith only [x0])
      have r1 := Real.one_sub_inv_le_log_of_pos r0
      have r2 : 83 / 100 ≤ √(val x) := Real.le_sqrt_of_sq_le (by linarith only [x0, (by norm_num : ((83 : ℝ) / 100) ^ 2 ≤ 69 / 100)])
      have r3 : √(val x) ≤ 1 := Real.sqrt_le_one.2 x1
      have r4 := Real.mul_self_sqrt (by linarith only [x0] : 0 ≤ val x)
      have r5 : (√(val x))⁻¹ = 2 - √(val x) + (1 - √(val x)) ^ 2 * (√(val x))⁻¹ := by field_simp; ring
      have r6 := inv_anti₀ (by norm_num) r2
      have m0 : (1 - √(val x)) ^ 2 ≤ 289 / 10000 := (pow_le_pow_left₀ (by linarith only [r3]) (by linarith only [r2] : 1 - √(val x) ≤ 17 / 100) 2).trans (by norm_num)
      have m := mul_le_mul m0 (r6.trans (by norm_num) : _ ≤ (121 / 100 : ℝ)) (inv_nonneg.2 r0.le) (by norm_num)
      rw [s]
      have e : (1 - √(val x)) ^ 2 = 1 - 2 * √(val x) + val x := by linear_combination r4
      linarith only [r1, r5, m, m0, e]
    constructor
    · exact e1.trans (by linarith only [T])
    · exact e2.trans (by linarith only [T])
  · obtain ⟨SI, W⟩ := inner_abs b H
    obtain ⟨f1, f2, m1, m2, m3⟩ := f_near b H hk
    obtain ⟨g1, g2, k1, k2, k3, -⟩ := kl_near H.fk H.vk H.hk
    have Q : |(val x - val xs) / val one| ≤ 2 := by
      rw [v1, div_one] at D1 D2 eq
      rw [div_one] at eq
      rw [v1, div_one, abs_le]; constructor <;> linarith only [D1, D2, eq, H.x0, x1]
    obtain ⟨r1, r2, r3, r4⟩ := sPair_large b (j := 1) (by norm_num) f1 f2 g1 g2 (m1.trans (by linarith only [Q])) (m2.trans (by linarith only [Q])) (m3.trans (by linarith only [Q])) k1 k2 k3 SI
    change |_ - val (ePair b one one x xs kd i).1| ≤ _ at r3
    change |val (ePair b one one x xs kd i).1 + val (ePair b one one x xs kd i).2 - _| ≤ _ at r4
    rw [(ci_near H.i64).2.1] at r3 r4
    rw [v1, div_one] at eT
    constructor
    · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add r4 W)).trans (by norm_num))
      rw [eT, v1]; ring
    · refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_sub _ _).trans (add_le_add r3 W)).trans (by norm_num))
      rw [eT, v1]; ring

/-- `log x` as `x - 1` less the pair, absolutely. -/
theorem lnP_abs {s o : Binary64} {T : ℝ} (fx : Fin64 x) (fs : Fin64 s) (fo : Fin64 o) (x0 : 0 < val x) (x1 : val x ≤ 1) (h : |val s + val o - T| ≤ 1 / 2 ^ 65) (ho : |val o| ≤ 1 / 2 ^ 20)
    (T0 : 0 ≤ T) (T1 : T ≤ 2 ^ 11) : |val (lnP x s o).1 + val (lnP x s o).2 - (val x - 1 - T)| ≤ 9 / 8 / 2 ^ 65 := by
  obtain ⟨f1, v1⟩ : Fin64 (SL.word 13830554455654793216) ∧ val (SL.word 13830554455654793216) = -1 := by
    have := of_decodes (w := 13830554455654793216) (q := -1) (by decide +kernel); push_cast at this; exact this
  have B : (2 : ℝ) ^ 13 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B' : (2 : ℝ) ^ 13 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have s1 : |val s| ≤ 2 ^ 11 + 1 := by
    have := abs_add_le (val s + val o - T) (T - val o); rw [show val s + val o - T + (T - val o) = val s by ring] at this
    have k := abs_sub T (val o); rw [abs_of_nonneg T0] at k; linarith only [this, k, h, ho, T1]
  obtain ⟨g1, g2, a1, a2⟩ := t2s_spec fx f1 (by rw [abs_of_pos x0]; linarith only [x1, B]) (by rw [v1]; norm_num)
  have a3 := rerr (val x + val (SL.word 13830554455654793216))
  rw [← a1, v1] at a3
  rw [v1] at a2
  simp only [lnP]
  generalize (t2s x (SL.word 13830554455654793216)).1 = h1 at *
  generalize (t2s x (SL.word 13830554455654793216)).2 = hl at *
  have y : |val x + -1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [x0, x1]
  have b1 : |val hl| ≤ 1 / 2 ^ 52 := by
    rw [show val hl = -(val h1 - (val x + -1)) by linarith only [a2], abs_neg]; linarith only [a3, y, t]
  have b2 : |val h1| ≤ 2 := by have := abs_sub_abs_le_abs_sub (val h1) (val x + -1); linarith only [this, a3, y, t]
  have vn : val (-s) = -val s := val_neg fs
  obtain ⟨g3, g4, c1, c2⟩ := t2s_spec g1 (neg_fin fs) (by linarith only [b2, B]) (by rw [vn, abs_neg]; linarith only [s1, B])
  have c3 := rerr (val h1 + val (-s))
  rw [← c1, vn] at c3
  rw [vn] at c2
  generalize (t2s h1 (-s)).1 = k at *
  generalize (t2s h1 (-s)).2 = kl at *
  have d1 : |val h1 + -val s| ≤ 2 ^ 11 + 3 := by have := abs_add_le (val h1) (-val s); rw [abs_neg] at this; linarith only [this, b2, s1]
  have d2 : |val kl| ≤ 1 / 2 ^ 41 := by
    rw [show val kl = -(val k - (val h1 + -val s)) by linarith only [c2], abs_neg]; linarith only [c3, d1, t]
  have d3 : |val hl - val o| ≤ 9 / 8 / 2 ^ 20 := (abs_sub _ _).trans (by linarith only [b1, ho])
  obtain ⟨g5, -, e5⟩ := op_sub g2 fo (by linarith only [d3, B'])
  have d4 : |val (hl - o)| ≤ 10 / 8 / 2 ^ 20 := by have := abs_sub_abs_le_abs_sub (val (hl - o)) (val hl - val o); linarith only [this, e5, d3, t]
  have d5 : |val kl + val (hl - o)| ≤ 11 / 8 / 2 ^ 20 := (abs_add_le _ _).trans (by linarith only [d2, d4])
  obtain ⟨-, -, e6⟩ := op_add g4 g5 (by linarith only [d5, B'])
  have k1 := abs_add_le (val (kl + (hl - o)) - (val kl + val (hl - o))) (val (hl - o) - (val hl - val o))
  have k2 := abs_sub (val (kl + (hl - o)) - (val kl + val (hl - o)) + (val (hl - o) - (val hl - val o))) (val s + val o - T)
  rw [show val (kl + (hl - o)) - (val kl + val (hl - o)) + (val (hl - o) - (val hl - val o)) - (val s + val o - T) = val k + val (kl + (hl - o)) - (val x - 1 - T) by
    linarith only [a2, c2]] at k2
  linarith only [k1, k2, e5, e6, d3, d5, h, t]

/-- **The exponent for `a ≤ 1`, `x ≤ 1`**, with an error small against `a`. -/
theorem eSAll_abs (b : Bool) {a : Binary64} (H : ERed one one x xs kd i k) (v1 : val one = 1) (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1)
    (x0 : 1 / 2 ^ 1090 ≤ val x) (x1 : val x ≤ 1) (fX : Fin64 X) (hX : val X = 0) :
    |val (eSAll b a one x X xs kd i).1 + val (eSAll b a one x X xs kd i).2 - val a * -Real.log (val x)| ≤ 1 / 2 ^ 57 * val a := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have xp := H.x0
  have L2 := log_le x0 x1
  have L1 : 1 - val x ≤ -Real.log (val x) := by have := Real.log_le_sub_one_of_pos xp; linarith only [this]
  rcases le_or_gt (7 / 8) (val x) with h | h
  · have N := (eSAll_near b H v1 fa a0 a1 x0 fX (by rw [hX, ite_eq_right (not_lt.2 x1)])).sum
    rw [hX, zero_sub, ← mul_neg] at N
    refine N.trans ?_
    have l : -Real.log (val x) ≤ 1 := by
      have := Real.one_sub_inv_le_log_of_pos xp
      have k := inv_anti₀ (by norm_num) h
      norm_num at k; linarith only [this, k]
    have m := mul_le_mul_of_nonneg_left l ap.le
    linarith only [m, ap]
  · obtain ⟨s1, s2, s3, s4⟩ := ePair_near b H
    rw [v1, div_one] at s3 s4
    obtain ⟨p1, p2⟩ := ePair_abs b H v1 x1
    have a0' : (2 : ℝ) ^ (-484 : ℤ) ≤ val a := le_trans (by norm_num) a0
    unfold eSAll
    simp only
    generalize ePair b one one x xs kd i = s at *
    have xn : val x ≠ 1 := by linarith only [h]
    have T1 : 1 / 2 ^ 112 ≤ expT (val x) := by have := T_low onGrid_one (onGrid_val H.fx) le_rfl xp xn; rwa [div_one] at this
    have T0 : 0 ≤ expT (val x) := le_trans (by positivity) T1
    have eL : val x - 1 - expT (val x) = Real.log (val x) := by unfold expT; ring
    set l := -Real.log (val x) with hl
    have l0 : 1 / 8 ≤ l := by linarith only [L1, h]
    have TR : expT (val x) ≤ l := by unfold expT; linarith only [hl, x1]
    obtain ⟨f1, f2, -, c2, c3, w, fw, c4, c5⟩ := lnP_near (R := l) H.fx s1 s2 s3 s4 T0 TR (by rw [eL, show Real.log (val x) = -l by rw [hl, neg_neg], abs_neg, abs_of_nonneg (by linarith only [l0])])
      (le_trans (by norm_num) l0) (L2.trans (by norm_num))
    have kz := sep0 s1 fw (by rw [abs_sub_comm, abs_of_pos (by linarith only [h])]; exact le_trans (by norm_num) (by linarith only [h] : (1 : ℝ) / 8 ≤ 1 - val x)) T1 s4 c4 c5
    have c1 := lnP_abs H.fx s1 s2 xp x1 p1 p2 T0 (TR.trans L2)
    rw [eL, show Real.log (val x) = -l by rw [hl, neg_neg]] at c1
    simp only [eSm]
    generalize (lnP x s.1 s.2).1 = kk at *
    generalize (lnP x s.1 s.2).2 = ll at *
    have Wl := mul_le_mul_of_nonneg_left l0 ap.le
    have W0 : 1 / 2 ^ 560 ≤ val a * l := by linarith only [Wl, a0, (by norm_num : (1 : ℝ) / 2 ^ 560 ≤ 1 / 2 ^ 460 * (1 / 8))]
    have Wu := mul_le_mul_of_nonneg_left L2 ap.le
    have W1 : val a * l ≤ 2 ^ 500 := by linarith only [Wu, a1, (by norm_num : (2 : ℝ) ^ 11 ≤ 2 ^ 500)]
    obtain ⟨g1, g2, d1, d2, d3⟩ := aMul_near b fa f1 f2 a0' a1 kz c2 c3 (L2.trans (by norm_num)) le_rfl W0 W1
    have w1 : |val a * (val kk + val ll) - val a * -l| ≤ 9 / 8 / 2 ^ 65 * val a := by
      rw [← mul_sub, abs_mul, abs_of_pos ap]
      have m := mul_le_mul_of_nonneg_left c1 ap.le
      linarith only [m]
    have H2 : |val X - (val (a * kk) + val (mulE b a kk (a * kk) + a * ll)) - val a * l| ≤ 9 / 8 / 2 ^ 65 * val a + 5 / 2 / 2 ^ 70 * (val a * l) := by
      have := abs_add_le (val (a * kk) + val (mulE b a kk (a * kk) + a * ll) - val a * (val kk + val ll)) (val a * (val kk + val ll) - val a * -l)
      rw [show val X - (val (a * kk) + val (mulE b a kk (a * kk) + a * ll)) - val a * l = -(val (a * kk) + val (mulE b a kk (a * kk) + a * ll) - val a * (val kk + val ll) +
        (val a * (val kk + val ll) - val a * -l)) by rw [hX]; ring, abs_neg]
      linarith only [this, w1, d3]
    -- as a multiple of the exponent
    have Wp : 0 < val a * l := lt_of_lt_of_le (by positivity) W0
    set δ := (9 / 8 / 2 ^ 65 * val a + 5 / 2 / 2 ^ 70 * (val a * l)) / (val a * l) with hδ
    have eδ : δ * (val a * l) = 9 / 8 / 2 ^ 65 * val a + 5 / 2 / 2 ^ 70 * (val a * l) := div_mul_cancel₀ _ Wp.ne'
    obtain ⟨-, -, r3, -, -⟩ := subR_near (δ := δ) fX g1 g2 (by rw [hX, abs_zero]; positivity) d1 d2 (by rw [eδ]; exact H2)
      (by rw [hδ, div_le_iff₀ Wp]; linarith only [Wl, ap]) W0 W1
    refine r3.trans ?_
    rw [add_mul, eδ]
    linarith only [Wu, ap]

end Mathri.Special.GammaIncInv
