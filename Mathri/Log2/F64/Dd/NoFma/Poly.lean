/-
The FMA-free twin of `Mathri.Log2.ddl_poly` (`Mathri.Log2.F64.Dd.Poly`), `ddl_polyN`: the tail by
products and sums (`tail_stepN`), then six `ddStepN` steps. The conclusion is `ddl_poly`'s.
-/
module

public import Mathri.Log2.F64.Dd.NoFma
public import Mathri.F64.Dd.NoFma.Step
import all Mathri.Log2.F64.Dd.Poly
import Mathri.Log2.F64.Dd.Coef
import Mathri.Log2.F64.Dd.Series
import Mathri.F64.Dd.F2s
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- One product and sum of the tail's Horner scheme. -/
private theorem tail_stepN {t a c : Binary64} (ft : Fin64 t) (fa : Fin64 a) (fc : Fin64 c)
    (ha : |val a| ≤ 1 / 255) (hc : |val c| ≤ 21 / 100) (ht : |val t| ≤ 1 / 4) {T : ℝ}
    (hT : |val t - T| ≤ 1 / 2 ^ 54) :
    Fin64 (t * a + c) ∧ |val (t * a + c)| ≤ 1 / 4 ∧
      |val (t * a + c) - (val c + val a * T)| ≤ 1 / 2 ^ 54 := by
  have hP : |val t * val a| ≤ 1 / 4 * (1 / 255) := by
    rw [abs_mul]; exact mul_le_mul ht ha (abs_nonneg _) (by norm_num)
  have fp : Fin64 (t * a) := mul_fin ft fa (hP.trans (le_trans (by norm_num : _ ≤ (1 : ℝ))
    (by norm_num)))
  have ep := rn75 (val t * val a)
  rw [← mul_val fp] at ep
  have h0 := mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have ep' : |val (t * a) - val t * val a| ≤ 1 / 2 ^ 62 := by
    have h : (1 : ℝ) / 2 ^ 53 * (1 / 4 * (1 / 255)) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 62 := by norm_num
    linarith only [ep, h0, h]
  have ap : |val (t * a)| ≤ 1 / 4 * (1 / 255) + 1 / 2 ^ 62 := by
    have := abs_le_of_sub ep'; linarith only [this, hP]
  have hX : |val (t * a) + val c| ≤ 212 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have h : (1 / 4 * (1 / 255) + 1 / 2 ^ 62 : ℝ) + 21 / 100 ≤ 212 / 1000 := by norm_num
    linarith only [ap, hc, h]
  have f : Fin64 (t * a + c) := add_fin fp fc (hX.trans (le_trans (by norm_num : _ ≤ (1 : ℝ))
    (by norm_num)))
  have e := rn75 (val (t * a) + val c)
  rw [← add_val f] at e
  have h1 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h2 : |val t * val a + val c - (val c + val a * T)| ≤ 1 / 255 * (1 / 2 ^ 54) := by
    rw [show val t * val a + val c - (val c + val a * T) = val a * (val t - T) by ring, abs_mul]
    exact mul_le_mul ha hT (abs_nonneg _) (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · have := abs_le_of_sub e
    have h3 : (212 / 1000 : ℝ) + 1 / 2 ^ 53 * (212 / 1000) + 1 / 2 ^ 1075 ≤ 1 / 4 := by norm_num
    linarith only [this, h1, hX, h3]
  · have h3 := abs_sub_le (val (t * a + c)) (val (t * a) + val c) (val c + val a * T)
    have h5 := abs_sub_le (val (t * a) + val c) (val t * val a + val c) (val c + val a * T)
    rw [show val (t * a) + val c - (val t * val a + val c) = val (t * a) - val t * val a by ring]
      at h5
    have h4 : (1 : ℝ) / 2 ^ 53 * (212 / 1000) + 1 / 2 ^ 1075 + 1 / 2 ^ 62 +
        1 / 255 * (1 / 2 ^ 54) ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [h3, h5, e, h1, ep', h2, h4]

/-- **The series without FMA**: `ddl_poly`'s conclusion. -/
theorem ddl_polyN {Q : DdWords} (hQ : ddQOK Q = true) {zh : Binary64} (fzh : Fin64 zh)
    (hz : |val zh| ≤ 1 / 255) :
    let s := ddLogSeriesN Q zh (ddLogTailN Q zh)
    Fin64 s.1 ∧ Fin64 s.2 ∧ 7 / 5 ≤ val s.1 ∧ val s.1 ≤ 3 / 2 ∧ |val s.2| ≤ 1 / 2 ^ 50 ∧
      |val zh * (val s.1 + val s.2) - Real.logb 2 (1 + val zh)| ≤ 1 / 2 ^ 101 ∧
      Fin64 (d64 Q.q1h) ∧ |val (d64 Q.q1h) * Real.log 2 - 1| ≤ 1 / 2 ^ 51 := by
  intro s
  unfold ddQOK at hQ
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hQ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨h7a, h7b⟩, ⟨h8a, h8b⟩, ⟨h9a, h9b⟩,
    ⟨h10a, h10b⟩, ⟨h11a, h11b⟩, h12a, h12b⟩, -⟩, -⟩, -⟩ := hQ
  obtain ⟨f1h, f1l, b1, d1⟩ := ddQk_spec h1
  obtain ⟨f2h, f2l, b2, d2⟩ := ddQk_spec h2
  obtain ⟨f3h, f3l, b3, d3⟩ := ddQk_spec h3
  obtain ⟨f4h, f4l, b4, d4⟩ := ddQk_spec h4
  obtain ⟨f5h, f5l, b5, d5⟩ := ddQk_spec h5
  obtain ⟨f6h, f6l, b6, d6⟩ := ddQk_spec h6
  obtain ⟨f7, d7⟩ := ddQs_spec h7a h7b
  obtain ⟨f8, d8⟩ := ddQs_spec h8a h8b
  obtain ⟨f9, d9⟩ := ddQs_spec h9a h9b
  obtain ⟨f10, d10⟩ := ddQs_spec h10a h10b
  obtain ⟨f11, d11⟩ := ddQs_spec h11a h11b
  obtain ⟨f12, d12⟩ := ddQs_spec h12a h12b
  clear h1 h2 h3 h4 h5 h6 h7a h7b h8a h8b h9a h9b h10a h10b h11a h11b h12a h12b
  obtain ⟨m1, M1, l1⟩ := coef6 (le_refl _) (by norm_num) b1 d1
  obtain ⟨m2, M2, l2⟩ := coef6 (by norm_num) (by norm_num) b2 d2
  obtain ⟨m3, M3, l3⟩ := coef6 (by norm_num) (by norm_num) b3 d3
  obtain ⟨m4, M4, l4⟩ := coef6 (by norm_num) (by norm_num) b4 d4
  obtain ⟨m5, M5, l5⟩ := coef6 (by norm_num) (by norm_num) b5 d5
  obtain ⟨m6, M6, l6⟩ := coef6 (by norm_num) (le_refl _) b6 d6
  have a7 := coef7 (le_refl _) d7
  have a8 := coef7 (by norm_num) d8
  have a9 := coef7 (by norm_num) d9
  have a10 := coef7 (by norm_num) d10
  have a11 := coef7 (by norm_num) d11
  have a12 := coef7 (by norm_num) d12
  simp only [Nat.cast_ofNat, Nat.cast_one] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
  rw [show ((-1 : ℝ)) ^ (1 + 1) = 1 by norm_num] at d1
  rw [show ((-1 : ℝ)) ^ (2 + 1) = -1 by norm_num, sub_neg_eq_add] at d2
  rw [show ((-1 : ℝ)) ^ (3 + 1) = 1 by norm_num] at d3
  rw [show ((-1 : ℝ)) ^ (4 + 1) = -1 by norm_num, sub_neg_eq_add] at d4
  rw [show ((-1 : ℝ)) ^ (5 + 1) = 1 by norm_num] at d5
  rw [show ((-1 : ℝ)) ^ (6 + 1) = -1 by norm_num, sub_neg_eq_add] at d6
  rw [show ((-1 : ℝ)) ^ (7 + 1) = 1 by norm_num] at d7
  rw [show ((-1 : ℝ)) ^ (8 + 1) = -1 by norm_num, sub_neg_eq_add] at d8
  rw [show ((-1 : ℝ)) ^ (9 + 1) = 1 by norm_num] at d9
  rw [show ((-1 : ℝ)) ^ (10 + 1) = -1 by norm_num, sub_neg_eq_add] at d10
  rw [show ((-1 : ℝ)) ^ (11 + 1) = 1 by norm_num] at d11
  rw [show ((-1 : ℝ)) ^ (12 + 1) = -1 by norm_num, sub_neg_eq_add] at d12
  -- the tail
  have z0 : |val (d64 Q.q12) - val (d64 Q.q12)| ≤ 1 / 2 ^ 54 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨g5, b5', e5'⟩ := tail_stepN f12 fzh f11 hz a11 (a12.trans (by norm_num)) z0
  obtain ⟨g4, b4', e4'⟩ := tail_stepN g5 fzh f10 hz a10 b5' e5'
  obtain ⟨g3, b3', e3'⟩ := tail_stepN g4 fzh f9 hz a9 b4' e4'
  obtain ⟨g2, b2', e2'⟩ := tail_stepN g3 fzh f8 hz a8 b3' e3'
  obtain ⟨gq, bq, eq⟩ := tail_stepN g2 fzh f7 hz a7 b2' e2'
  have hq : ddLogTailN Q zh = ((((d64 Q.q12 * zh + d64 Q.q11) * zh + d64 Q.q10) * zh +
      d64 Q.q9) * zh + d64 Q.q8) * zh + d64 Q.q7 := rfl
  rw [← hq] at gq bq eq
  clear e5' e4' e3' e2' b5' b4' b3' b2' g5 g4 g3 g2 hq
  set q := ddLogTailN Q zh with hqdef
  -- the double-double steps
  obtain ⟨fz0, vz0⟩ := ddZero64
  have hz8 : |val zh| ≤ 1 / 128 := hz.trans (by norm_num)
  have hzb : |val zh| * (3 / 2) ≤ 1 / 128 := by
    have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith only [this]
  have hq32 : |val q| ≤ 3 / 2 := bq.trans (by norm_num)
  obtain ⟨g6h, g6l, e6, s6h, s6l⟩ := ddStepN_spec f6h f6l fzh gq fz0 m6 (M6.trans (by norm_num))
    l6 hz8 hq32 (by rw [vz0, abs_zero]; norm_num)
  have bnd : ∀ x y : ℝ, |y| ≤ 3 / 2 → |x| ≤ 1443 / 1000 →
      |x| + |val zh| * |y| + 1 / 2 ^ 50 ≤ 3 / 2 := by
    intro x y hy hx
    have := mul_le_mul_of_nonneg_left hy (abs_nonneg (val zh))
    have h2 : (1443 / 1000 : ℝ) + 1 / 128 + 1 / 2 ^ 50 ≤ 3 / 2 := by norm_num
    linarith only [this, hx, hzb, h2]
  have t6 := s6h.trans (bnd _ _ hq32 M6)
  obtain ⟨g5h, g5l, e5, s5h, s5l⟩ := ddStepN_spec f5h f5l fzh g6h g6l m5 (M5.trans (by norm_num))
    l5 hz8 t6 s6l
  have t5 := s5h.trans (bnd _ _ t6 M5)
  obtain ⟨g4h, g4l, e4, s4h, s4l⟩ := ddStepN_spec f4h f4l fzh g5h g5l m4 (M4.trans (by norm_num))
    l4 hz8 t5 s5l
  have t4 := s4h.trans (bnd _ _ t5 M4)
  obtain ⟨g3h, g3l, e3, s3h, s3l⟩ := ddStepN_spec f3h f3l fzh g4h g4l m3 (M3.trans (by norm_num))
    l3 hz8 t4 s4l
  have t3 := s3h.trans (bnd _ _ t4 M3)
  obtain ⟨g2h, g2l, e2, s2h, s2l⟩ := ddStepN_spec f2h f2l fzh g3h g3l m2 (M2.trans (by norm_num))
    l2 hz8 t3 s3l
  have t2 := s2h.trans (bnd _ _ t3 M2)
  obtain ⟨g1h, g1l, e1, s1h, s1l⟩ := ddStepN_spec f1h f1l fzh g2h g2l m1 (M1.trans (by norm_num))
    l1 hz8 t2 s2l
  rw [vz0, add_zero] at e6
  have hs : s = ddStepN (d64 Q.q1h) (d64 Q.q1l) zh
      (ddStepN (d64 Q.q2h) (d64 Q.q2l) zh (ddStepN (d64 Q.q3h) (d64 Q.q3l) zh
        (ddStepN (d64 Q.q4h) (d64 Q.q4l) zh (ddStepN (d64 Q.q5h) (d64 Q.q5l) zh
          (ddStepN (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)).1
          (ddStepN (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)).2).1 _).1 _).1 _).1 _ := rfl
  rw [hs]
  set S2 := ddStepN (d64 Q.q2h) (d64 Q.q2l) zh _ _ with hS2
  set S1 := ddStepN (d64 Q.q1h) (d64 Q.q1l) zh S2.1 S2.2 with hS1
  have ser := ddl_series hz d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
    (eq.trans (by norm_num)) e6 e5 e4 e3 e2 e1
  -- the bounds on `s.1`
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [L1]
  have C1lo : 14426 / 10000 ≤ val (d64 Q.q1h) + val (d64 Q.q1l) := by
    have := (abs_le.1 d1).1
    rw [mul_one] at this
    by_contra hc; rw [not_le] at hc
    have m := mul_lt_mul_of_pos_right hc hL0
    have m2 : (14426 / 10000 : ℝ) * Real.log 2 ≤ 14426 / 10000 * 0.6931471808 :=
      mul_le_mul_of_nonneg_left L2.le (by norm_num)
    linarith only [this, m, m2]
  have C1hi : val (d64 Q.q1h) + val (d64 Q.q1l) ≤ 14428 / 10000 := by
    have := (abs_le.1 d1).2
    rw [mul_one] at this
    by_contra hc; rw [not_le] at hc
    have m := mul_lt_mul_of_pos_right hc hL0
    have m2 : (14428 / 10000 : ℝ) * 0.6931471803 ≤ 14428 / 10000 * Real.log 2 :=
      mul_le_mul_of_nonneg_left L1.le (by norm_num)
    linarith only [this, m, m2]
  have zS : |val zh * (val S2.1 + val S2.2)| ≤ 1 / 255 * (3 / 2 + 1 / 2 ^ 50) := by
    rw [abs_mul]
    exact mul_le_mul hz ((abs_add_le _ _).trans (by linarith only [t2, s2l]))
      (abs_nonneg _) (by norm_num)
  have e1' := abs_le.1 e1
  have zS' := abs_le.1 zS
  have s1l' := abs_le.1 s1l
  have q1 : |val (d64 Q.q1h) * Real.log 2 - 1| ≤ 1 / 2 ^ 51 := by
    have e : val (d64 Q.q1h) * Real.log 2 - 1 =
        ((val (d64 Q.q1h) + val (d64 Q.q1l)) * 1 * Real.log 2 - 1) -
          val (d64 Q.q1l) * Real.log 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul l1 L2.le hL0.le (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 51 * 0.6931471808 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [d1, this, h2]
  refine ⟨g1h, g1l, ?_, ?_, s1l, ser, f1h, q1⟩
  · linarith only [e1'.1, zS'.1, s1l'.2, C1lo]
  · linarith only [e1'.2, zS'.2, s1l'.1, C1hi]

end Mathri.Log2
