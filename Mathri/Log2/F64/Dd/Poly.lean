/-
The series of `Mathri.Log2.ddLog2` in floating point: on `|zh| ≤ 1/255`, the tail (Horner in FMAs)
and the six double-double steps give `s` with `zh·(s.1 + s.2)` within `2^-101` of
`log2(1 + zh)` (`ddl_poly`), from the checks `ddQOK` of the coefficients.
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.Log2.F64.Dd.Coef
import Mathri.Log2.F64.Dd.Series
import Mathri.F64.Dd.F2s
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A double-double coefficient `(-1)^(k+1)/(k ln 2)`, `1 ≤ k ≤ 6`: its magnitude. -/
private theorem coef6 {h l : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hl : |l| ≤ |h| / 2 ^ 52)
    (hd : |(h + l) * k * Real.log 2 - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 104) :
    1 / 8 ≤ |h| ∧ |h| ≤ 1443 / 1000 ∧ |l| ≤ 1 / 2 ^ 51 := by
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
  set P := |h + l| with hP
  have hP0 : 0 ≤ P := abs_nonneg _
  have e : |(h + l) * k * Real.log 2| = P * k * Real.log 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < k by linarith only [k1]),
      abs_of_pos (show (0 : ℝ) < Real.log 2 by linarith only [L1])]
  have hs : |((-1 : ℝ)) ^ (k + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have a1 := abs_sub_abs_le_abs_sub ((h + l) * k * Real.log 2) ((-1) ^ (k + 1))
  have a2 := abs_sub_abs_le_abs_sub ((-1 : ℝ) ^ (k + 1)) ((h + l) * k * Real.log 2)
  rw [abs_sub_comm] at a2
  rw [e, hs] at a1 a2
  have m1 : P * k * Real.log 2 ≤ P * 6 * (6932 / 10000) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left k6 hP0) (by linarith only [L2])
      (by linarith only [L1]) (by positivity)
  have m2 : P * 1 * (6931 / 10000) ≤ P * k * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left k1 hP0) (by linarith only [L1])
      (by norm_num) (by positivity)
  have p1 : 1 / 5 ≤ P := by linarith only [m1, a2, hd]
  have p2 : P ≤ 14428 / 10000 := by linarith only [m2, a1, hd]
  have t1 := abs_add_le h l
  have t2 := abs_sub_abs_le_abs_sub h (-l)
  rw [sub_neg_eq_add, abs_neg] at t2
  have hh : |h| ≤ 1443 / 1000 := by
    linarith only [p2, t2, hl]
  refine ⟨by linarith only [p1, t1, hl, hh], hh, ?_⟩
  linarith only [hl, hh]

/-- A single-word coefficient `(-1)^(k+1)/(k ln 2)`, `k ≥ 7`: its magnitude. -/
private theorem coef7 {w : ℝ} {k : ℕ} (hk : 7 ≤ k)
    (hd : |w * k * Real.log 2 - (-1) ^ (k + 1)| ≤ 1 / 2 ^ 50) : |w| ≤ 21 / 100 := by
  have L1 := Real.log_two_gt_d9
  have k7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have e : |w * k * Real.log 2| = |w| * k * Real.log 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < k by linarith only [k7]),
      abs_of_pos (show (0 : ℝ) < Real.log 2 by linarith only [L1])]
  have hs : |((-1 : ℝ)) ^ (k + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have a1 := abs_sub_abs_le_abs_sub (w * k * Real.log 2) ((-1) ^ (k + 1))
  rw [e, hs] at a1
  have m : |w| * 7 * (6931 / 10000) ≤ |w| * k * Real.log 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left k7 (abs_nonneg _)) (by linarith only [L1])
      (by norm_num) (by positivity)
  linarith only [m, a1, hd]

/-- One FMA of the tail's Horner scheme. -/
private theorem tail_step {t a c : Binary64} (ft : Fin64 t) (fa : Fin64 a) (fc : Fin64 c)
    (ha : |val a| ≤ 1 / 255) (hc : |val c| ≤ 21 / 100) (ht : |val t| ≤ 1 / 4) {T : ℝ}
    (hT : |val t - T| ≤ 1 / 2 ^ 54) :
    Fin64 (ExecFloat.Binary.fma t a c) ∧ |val (ExecFloat.Binary.fma t a c)| ≤ 1 / 4 ∧
      |val (ExecFloat.Binary.fma t a c) - (val c + val a * T)| ≤ 1 / 2 ^ 54 := by
  have hX : |val t * val a + val c| ≤ 211 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul ht ha (abs_nonneg _) (by norm_num)
    linarith only [this, hc]
  have f : Fin64 (ExecFloat.Binary.fma t a c) := fma_fin ft fa fc (hX.trans (by norm_num))
  have e := rn75 (val t * val a + val c)
  rw [← fma_val f] at e
  have h1 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h2 : |val t * val a + val c - (val c + val a * T)| ≤ 1 / 255 * (1 / 2 ^ 54) := by
    rw [show val t * val a + val c - (val c + val a * T) = val a * (val t - T) by ring, abs_mul]
    exact mul_le_mul ha hT (abs_nonneg _) (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · have := abs_le_of_sub e
    have h3 : (211 / 1000 : ℝ) + 1 / 2 ^ 53 * (211 / 1000) + 1 / 2 ^ 1075 ≤ 1 / 4 := by norm_num
    linarith only [this, h1, hX, h3]
  · have h3 := abs_sub_le (val (ExecFloat.Binary.fma t a c)) (val t * val a + val c)
      (val c + val a * T)
    have h4 : (1 : ℝ) / 2 ^ 53 * (211 / 1000) + 1 / 2 ^ 1075 + 1 / 255 * (1 / 2 ^ 54) ≤
        1 / 2 ^ 54 := by norm_num
    linarith only [h3, e, h1, h2, h4]

private theorem ddZero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at h; exact h

/-- **The series in floating point**: `zh·(s.1 + s.2)` within `2^-101` of `log2(1 + zh)`. -/
theorem ddl_poly {Q : DdWords} (hQ : ddQOK Q = true) {zh : Binary64} (fzh : Fin64 zh)
    (hz : |val zh| ≤ 1 / 255) :
    let s := ddLogSeries Q zh (ddLogTail Q zh)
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
  obtain ⟨g5, b5', e5'⟩ := tail_step f12 fzh f11 hz a11 (a12.trans (by norm_num)) z0
  obtain ⟨g4, b4', e4'⟩ := tail_step g5 fzh f10 hz a10 b5' e5'
  obtain ⟨g3, b3', e3'⟩ := tail_step g4 fzh f9 hz a9 b4' e4'
  obtain ⟨g2, b2', e2'⟩ := tail_step g3 fzh f8 hz a8 b3' e3'
  obtain ⟨gq, bq, eq⟩ := tail_step g2 fzh f7 hz a7 b2' e2'
  have hq : ddLogTail Q zh = ExecFloat.Binary.fma (ExecFloat.Binary.fma
      (ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma (d64 Q.q12) zh
      (d64 Q.q11)) zh (d64 Q.q10)) zh (d64 Q.q9)) zh (d64 Q.q8)) zh (d64 Q.q7) := rfl
  rw [← hq] at gq bq eq
  clear e5' e4' e3' e2' b5' b4' b3' b2' g5 g4 g3 g2 hq
  set q := ddLogTail Q zh with hqdef
  -- the double-double steps
  obtain ⟨fz0, vz0⟩ := ddZero64
  have hz8 : |val zh| ≤ 1 / 128 := hz.trans (by norm_num)
  have hzb : |val zh| * (3 / 2) ≤ 1 / 128 := by
    have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith only [this]
  have hq32 : |val q| ≤ 3 / 2 := bq.trans (by norm_num)
  obtain ⟨g6h, g6l, e6, s6h, s6l⟩ := ddStep_spec f6h f6l fzh gq fz0 m6 (M6.trans (by norm_num))
    l6 hz8 hq32 (by rw [vz0, abs_zero]; norm_num)
  have bnd : ∀ x y : ℝ, |y| ≤ 3 / 2 → |x| ≤ 1443 / 1000 →
      |x| + |val zh| * |y| + 1 / 2 ^ 50 ≤ 3 / 2 := by
    intro x y hy hx
    have := mul_le_mul_of_nonneg_left hy (abs_nonneg (val zh))
    have h2 : (1443 / 1000 : ℝ) + 1 / 128 + 1 / 2 ^ 50 ≤ 3 / 2 := by norm_num
    linarith only [this, hx, hzb, h2]
  have t6 := s6h.trans (bnd _ _ hq32 M6)
  obtain ⟨g5h, g5l, e5, s5h, s5l⟩ := ddStep_spec f5h f5l fzh g6h g6l m5 (M5.trans (by norm_num))
    l5 hz8 t6 s6l
  have t5 := s5h.trans (bnd _ _ t6 M5)
  obtain ⟨g4h, g4l, e4, s4h, s4l⟩ := ddStep_spec f4h f4l fzh g5h g5l m4 (M4.trans (by norm_num))
    l4 hz8 t5 s5l
  have t4 := s4h.trans (bnd _ _ t5 M4)
  obtain ⟨g3h, g3l, e3, s3h, s3l⟩ := ddStep_spec f3h f3l fzh g4h g4l m3 (M3.trans (by norm_num))
    l3 hz8 t4 s4l
  have t3 := s3h.trans (bnd _ _ t4 M3)
  obtain ⟨g2h, g2l, e2, s2h, s2l⟩ := ddStep_spec f2h f2l fzh g3h g3l m2 (M2.trans (by norm_num))
    l2 hz8 t3 s3l
  have t2 := s2h.trans (bnd _ _ t3 M2)
  obtain ⟨g1h, g1l, e1, s1h, s1l⟩ := ddStep_spec f1h f1l fzh g2h g2l m1 (M1.trans (by norm_num))
    l1 hz8 t2 s2l
  rw [vz0, add_zero] at e6
  have hs : s = ddStep (d64 Q.q1h) (d64 Q.q1l) zh
      (ddStep (d64 Q.q2h) (d64 Q.q2l) zh (ddStep (d64 Q.q3h) (d64 Q.q3l) zh
        (ddStep (d64 Q.q4h) (d64 Q.q4l) zh (ddStep (d64 Q.q5h) (d64 Q.q5l) zh
          (ddStep (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)).1
          (ddStep (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)).2).1 _).1 _).1 _).1 _ := rfl
  rw [hs]
  set S2 := ddStep (d64 Q.q2h) (d64 Q.q2l) zh _ _ with hS2
  set S1 := ddStep (d64 Q.q1h) (d64 Q.q1l) zh S2.1 S2.2 with hS1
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
