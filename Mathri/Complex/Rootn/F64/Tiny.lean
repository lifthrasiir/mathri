/-
The parts of the binary64 complex `n`-th root where `A/B < 2^-450` (`tiny_close`): the argument, or
its quotient by `|n|`, may underflow although the part does not. The small part is
`R·(A/B)/|n|`, computed `2^800` times too large.
-/
module

public import Mathri.Complex.Rootn.F64.Near
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Rootn

open FloatLib.Floats Mathri.IR FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val zero64 OnGrid)

set_option exponentiation.threshold 2000

/-- An operation on magnitudes known up to `2^-1074` only. -/
private theorem abs_bd {w : Binary64} {v b : ℝ} (h : Fin64 w ∧ val w = Model.roundAt F64.fmt v)
    (hv : |v| ≤ b) : |val w| ≤ 2 * b + 2 ^ (-1074 : ℤ) := by
  have h1 := rn_abs_err h
  have h2 := abs_sub_abs_le_abs_sub (val w) v
  have h3 : (2 : ℝ) ^ (-53 : ℤ) * |v| ≤ 1 * |v| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg v)
  generalize (2 : ℝ) ^ (-1074 : ℤ) = d at h1 ⊢
  generalize (2 : ℝ) ^ (-53 : ℤ) * |v| = q at h1 h3
  linarith only [h1, h2, h3, hv]

private theorem mul_op {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a * b) ∧ val (a * b) = Model.roundAt F64.fmt (val a * val b) :=
  ⟨F64.mul_fin ha hb h, F64.mul_val (F64.mul_fin ha hb h)⟩

private theorem div_op {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : val b ≠ 0)
    (h : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a / b) ∧ val (a / b) = Model.roundAt F64.fmt (val a / val b) :=
  ⟨F64.div_fin ha hb h0 h, F64.div_val hb (F64.div_fin ha hb h0 h)⟩

/-- The chain where the small part is far below the least subnormal. -/
private theorem negligible {q r N s : Binary64} {Q R ν : ℝ} (hq : Fin64 q ∧ val q = Model.roundAt F64.fmt Q)
    (hr : Fin64 r) (hr' : |val r| ≤ 6 * R + 2 ^ (-1074 : ℤ)) (hN : Rel N ν uu)
    (hs : Fin64 s ∧ val s = 2 ^ (-800 : ℤ)) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 2 ^ 350) (hR : 0 < R)
    (hR1 : R ≤ 2 ^ 627) (hν : 1 ≤ ν) (hv : Q * R / ν ≤ 2 ^ (-300 : ℤ)) :
    Fin64 (q * r / N * s) ∧ |val (q * r / N * s)| ≤ 2 ^ (-1073 : ℤ) := by
  have hν0 : 0 < ν := by linarith only [hν]
  have q1 := abs_bd hq (abs_of_nonneg hQ).le
  -- `q·r`
  have hQR : 0 ≤ Q * R := mul_nonneg hQ hR.le
  have m1 : |val q * val r| ≤ 12 * (Q * R) + 2 ^ (-440 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul q1 hr' (abs_nonneg _) (by positivity)).trans ?_
    have a1 : Q * 2 ^ (-1074 : ℤ) ≤ 2 ^ 350 * 2 ^ (-1074 : ℤ) :=
      mul_le_mul_of_nonneg_right hQ1 (by positivity)
    have a2 : R * 2 ^ (-1074 : ℤ) ≤ 2 ^ 627 * 2 ^ (-1074 : ℤ) :=
      mul_le_mul_of_nonneg_right hR1 (by positivity)
    have a3 : 2 * ((2 : ℝ) ^ 350 * 2 ^ (-1074 : ℤ)) + 6 * (2 ^ 627 * 2 ^ (-1074 : ℤ)) +
        2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ (-440 : ℤ) := by norm_num
    generalize (2 : ℝ) ^ (-1074 : ℤ) = d at *
    generalize (2 : ℝ) ^ (-440 : ℤ) = d' at *
    generalize (2 : ℝ) ^ 350 * d = e1 at *
    generalize (2 : ℝ) ^ 627 * d = e2 at *
    have e : (2 * Q + d) * (6 * R + d) = 12 * (Q * R) + 2 * (Q * d) + 6 * (R * d) + d * d := by ring
    rw [e]
    linarith only [a1, a2, a3]
  have c1 : Q * R ≤ 2 ^ 977 := by
    refine (mul_le_mul hQ1 hR1 hR.le (by positivity)).trans ?_
    rw [← pow_add]
  have m2 := mul_op hq.1 hr (m1.trans (by
    refine (add_le_add_left (mul_le_mul_of_nonneg_left c1 (by norm_num)) _).trans ?_
    norm_num))
  have m3 := abs_bd m2 m1
  -- the quotient
  obtain ⟨n1, n2⟩ := hN
  rw [abs_of_pos hν0] at n2
  have n3 : ν / 2 ≤ |val N| := by
    have h1 := (abs_le.1 n2).1
    have h2 : uu * ν ≤ 1 / 2 * ν := mul_le_mul_of_nonneg_right (by norm_num [uu]) hν0.le
    have h3 := le_abs_self (val N)
    generalize uu * ν = z at h1 h2
    linarith only [h1, h2, h3]
  have n4 : 0 < |val N| := by linarith only [n3, hν0]
  have g1 : |val (q * r) / val N| ≤ 2 ^ (-293 : ℤ) := by
    rw [abs_div, div_le_iff₀ n4]
    refine m3.trans ?_
    rw [div_le_iff₀ hν0] at hv
    have b1 : 2 * (12 * (2 ^ (-300 : ℤ) * ν) + 2 ^ (-440 : ℤ)) + 2 ^ (-1074 : ℤ) ≤
        2 ^ (-293 : ℤ) * (ν / 2) := by
      have b2 : 2 * (2 : ℝ) ^ (-440 : ℤ) + 2 ^ (-1074 : ℤ) ≤ 2 ^ (-300 : ℤ) * 1 := by norm_num
      have b3 : (2 : ℝ) ^ (-300 : ℤ) * 1 ≤ 2 ^ (-300 : ℤ) * ν :=
        mul_le_mul_of_nonneg_left hν (by positivity)
      have b4 : (2 : ℝ) ^ (-293 : ℤ) * (ν / 2) = 64 * (2 ^ (-300 : ℤ) * ν) := by
        rw [show (-293 : ℤ) = 7 + -300 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
      have b5 : (0 : ℝ) ≤ 2 ^ (-300 : ℤ) * ν := by positivity
      have b6 := b2.trans b3
      rw [b4]
      generalize (2 : ℝ) ^ (-300 : ℤ) * ν = x at *
      generalize (2 : ℝ) ^ (-440 : ℤ) = d1 at *
      generalize (2 : ℝ) ^ (-1074 : ℤ) = d2 at *
      linarith only [b6, b5]
    have b6 := mul_le_mul_of_nonneg_left n3 (by positivity : (0 : ℝ) ≤ 2 ^ (-293 : ℤ))
    refine le_trans ?_ (b1.trans b6)
    linarith only [hv]
  have g2 := div_op m2.1 n1 (abs_pos.1 n4) (g1.trans (by norm_num))
  have g3 := abs_bd g2 g1
  have w1 : |val (q * r / N) * val s| ≤
      (2 * 2 ^ (-293 : ℤ) + 2 ^ (-1074 : ℤ)) * 2 ^ (-800 : ℤ) := by
    rw [hs.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-800 : ℤ))]
    exact mul_le_mul_of_nonneg_right g3 (by positivity)
  have w2 := mul_op g2.1 hs.1 (w1.trans (by norm_num))
  exact ⟨w2.1, (abs_bd w2 w1).trans (by norm_num)⟩

/-- **At a tiny quotient.** -/
theorem tiny_close {r1 r2 N A B cu cd s : Binary64} {R1 R2 ν : ℝ} (F : Facs r1 r2 N R1 R2 ν)
    (hR : R1 * R2 ≤ 2 ^ 627) (fA : Fin64 A) (hA : 0 ≤ val A) (fB : Fin64 B)
    (hAB : val A * 2 ^ (450 : ℤ) < val B) (hB : (2 : ℝ) ^ (-626 : ℤ) ≤ val B)
    (hu : Fin64 cu ∧ val cu = 2 ^ (450 : ℤ)) (hd : Fin64 cd ∧ val cd = 2 ^ (-350 : ℤ))
    (hs : Fin64 s ∧ val s = 2 ^ (-800 : ℤ)) :
    Res (r1 * r2) (R1 * Real.cos (Complex.arg ⟨val B, val A⟩ / ν) * R2) ∧
      Res (A * cu / (B * cd) * (r1 * r2) / N * s)
        (R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2) := by
  have hν0 : 0 < ν := by linarith only [F.ν1]
  have hR1 : 0 < R1 := lt_of_lt_of_le (by positivity) F.g1.1
  have hB0 : 0 < val B := lt_of_lt_of_le (by positivity) hB
  have p450 : (0 : ℝ) < 2 ^ (450 : ℤ) := by positivity
  have hq : val A / val B ≤ 1 / 2 ^ 450 := by
    rw [div_le_div_iff₀ hB0 (by positivity), one_mul]
    have : (2 : ℝ) ^ 450 = 2 ^ (450 : ℤ) := by norm_num
    rw [this]; exact hAB.le
  obtain ⟨t1, t2⟩ := tiny_parts hA hB0 F.ν1 (hq.trans (by norm_num))
  constructor
  · refine res_mul (rel_trans F.h1 (?_ : |R1 - R1 * Real.cos (Complex.arg ⟨val B, val A⟩ / ν)| ≤
      1 / 2 ^ 70 * _) (by positivity) (by norm_num [uu] : _ ≤ 4 * uu)) F.h2 F.p2.ne' (by positivity)
      (by positivity) (by norm_num [uu]) (by norm_num [uu])
    rw [show R1 - R1 * Real.cos (Complex.arg ⟨val B, val A⟩ / ν) =
      R1 * (1 - Real.cos (Complex.arg ⟨val B, val A⟩ / ν)) by ring, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left t2 (abs_nonneg R1)
    linarith only [this]
  -- the exact scalings
  have hBM := val_lt_1024 fB
  rw [abs_of_pos hB0] at hBM
  have aP : |val A * 2 ^ (450 : ℤ)| = val A * 2 ^ (450 : ℤ) := abs_of_nonneg (by positivity)
  have P : Fin64 (A * cu) ∧ val (A * cu) = val A * 2 ^ (450 : ℤ) := by
    have g := grid_up (F64.onGrid_val fA) (k := 450) (by norm_num)
    rcases mul_ovf' fA hu.1 with ⟨f, v⟩ | ⟨-, h⟩
    · exact ⟨f, by rw [v, hu.2, F64.roundAt_of_onGrid g]⟩
    · exfalso
      rw [hu.2, aP] at h
      have hm : (F64.max64 : ℝ) = (Model.posMaxFinite F64.fmt).toReal := by
        rw [F64.posMax_eq, F64.max64_def]; norm_num
      have : |val B| ≤ (Model.posMaxFinite F64.fmt).toReal :=
        Model.abs_toReal_le_posMaxFinite_of_isFinite _ fB
      rw [abs_of_pos hB0, ← hm] at this
      linarith only [this, h, hAB]
  have p350 : (0 : ℝ) < 2 ^ (-350 : ℤ) := by positivity
  have D : Fin64 (B * cd) ∧ val (B * cd) = val B * 2 ^ (-350 : ℤ) := by
    have g := grid_scale (F64.onGrid_val fB) (E := -626) (k := -350)
      (by rw [abs_of_pos hB0]; exact hB) (by norm_num)
    have f := F64.mul_fin fB hd.1 (by
      rw [hd.2, abs_of_pos (mul_pos hB0 p350)]
      exact (mul_le_mul_of_nonneg_right hBM.le p350.le).trans (by norm_num))
    exact ⟨f, by rw [F64.mul_exact f (by rw [hd.2]; exact g), hd.2]⟩
  have D0 : 0 < val (B * cd) := by rw [D.2]; exact mul_pos hB0 p350
  -- `Q = 2^800·A/B`
  have eQ : val (A * cu) / val (B * cd) = val A / val B * 2 ^ (800 : ℤ) := by
    rw [P.2, D.2, show (800 : ℤ) = 450 - -350 by norm_num, zpow_sub₀ (by norm_num)]
    field_simp
  have hq0 : 0 ≤ val A / val B := div_nonneg hA hB0.le
  have Q0 : 0 ≤ val A / val B * 2 ^ (800 : ℤ) := by positivity
  have Q1 : val A / val B * 2 ^ (800 : ℤ) ≤ 2 ^ 350 := by
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
    norm_num
  have q := div_op P.1 D.1 D0.ne' (by rw [eQ, abs_of_nonneg Q0]; exact Q1.trans (by norm_num))
  rw [eQ] at q
  have hRp : 0 < R1 * R2 := mul_pos hR1 F.p2
  -- `r = r1·r2`
  have rr := mul_rel (by positivity) F.h1.2 F.h2.2
  have rb : |val r1 * val r2| ≤ 3 * (R1 * R2) := by
    have h1 := abs_sub_abs_le_abs_sub (val r1 * val r2) (R1 * R2)
    have h2 := rr.trans (mul_le_mul_of_nonneg_right (by norm_num [uu] : _ ≤ (1 : ℝ)) (abs_nonneg _))
    rw [abs_of_pos hRp] at h1 h2
    linarith only [h1, h2, hRp]
  have r := mul_op F.h1.1 F.h2.1 (rb.trans
    ((mul_le_mul_of_nonneg_left hR (by norm_num)).trans (by norm_num)))
  have r' := abs_bd r rb
  -- the exact small part
  have t3 : |R1 * R2 * (val A / val B) / ν -
      R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2| ≤
      1 / 2 ^ 70 * |R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2| := by
    have := mul_le_mul_of_nonneg_left t1 hRp.le
    rw [show R1 * R2 * (val A / val B) / ν - R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2 =
      R1 * R2 * (val A / val B / ν - Real.sin (Complex.arg ⟨val B, val A⟩ / ν)) by ring,
      show R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2 =
      R1 * R2 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) by ring, abs_mul, abs_mul (R1 * R2),
      abs_of_pos hRp]
    linarith only [this]
  have hz : R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2 = 0 → val A / val B = 0 := by
    intro h
    rw [h, abs_zero, mul_zero, sub_zero, abs_nonpos_iff, div_eq_zero_iff] at t3
    rcases t3 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hRp.ne'
    · exact absurd h hν0.ne'
  generalize R1 * Real.sin (Complex.arg ⟨val B, val A⟩ / ν) * R2 = V at t3 hz ⊢
  generalize val A / val B = t at *
  generalize A * cu / (B * cd) = qq at q ⊢
  generalize r1 * r2 = rq at r r' ⊢
  generalize R1 * R2 = R at *
  have t0 := hq0
  have e800 : (2 : ℝ) ^ (800 : ℤ) * 2 ^ (-800 : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have p800 : (0 : ℝ) < 2 ^ (800 : ℤ) := by positivity
  have eW : t * 2 ^ (800 : ℤ) * R / ν = R * t / ν * 2 ^ (800 : ℤ) := by ring
  by_cases hv : t * 2 ^ (800 : ℤ) * R / ν ≤ 2 ^ (-300 : ℤ)
  · -- far below the least subnormal
    obtain ⟨f, w⟩ := negligible q r.1 (r'.trans (le_of_eq (by ring))) F.hN hs Q0 Q1 hRp hR F.ν1 hv
    refine ⟨.inl ⟨f, ?_⟩, fun h => ⟨f, ?_⟩⟩
    · have v1 : |R * t / ν| ≤ 2 ^ (-1100 : ℤ) := by
        rw [abs_of_nonneg (by positivity)]
        rw [eW] at hv
        have := mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ 2 ^ (-800 : ℤ))
        rw [mul_assoc, e800, mul_one, ← zpow_add₀ (by norm_num)] at this
        exact this.trans_eq (by norm_num)
      have v2 : |V| ≤ 2 * 2 ^ (-1100 : ℤ) := by
        have a := abs_sub_abs_le_abs_sub V (R * t / ν)
        rw [abs_sub_comm] at a
        have b : 1 / 2 ^ 70 * |V| ≤ 1 / 2 * |V| :=
          mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg V)
        generalize (1 : ℝ) / 2 ^ 70 * |V| = z at t3 b
        generalize (2 : ℝ) ^ (-1100 : ℤ) = d at v1 ⊢
        linarith only [a, b, t3, v1]
      have u1 := ulp64_ge_sub V
      have u2 : (2 : ℝ) ^ (-1073 : ℤ) + 2 * 2 ^ (-1100 : ℤ) ≤ 2 ^ (4 : ℤ) * 2 ^ (-1074 : ℤ) := by
        norm_num
      exact (abs_sub _ _).trans ((add_le_add w v2).trans
        (u2.trans (mul_le_mul_of_nonneg_left u1 (by positivity))))
    · have q0 : val qq = 0 := by
        rw [q.2, hz h, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero]
      have m := mul_op q.1 r.1 (by rw [q0, zero_mul, abs_zero]; positivity)
      rw [q0, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero] at m
      have n0 : val N ≠ 0 := (sign_rel (by norm_num [uu]) F.hN.2 hν0.ne').1
      have g := div_op m.1 F.hN.1 n0 (by rw [m.2, zero_div, abs_zero]; positivity)
      rw [m.2, zero_div, F64.roundAt_of_onGrid F64.onGrid_zero] at g
      rw [F64.mul_val f, g.2, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero]
  · -- every factor is in the normal range
    have hv := (not_le.1 hv).le
    generalize hQ : t * 2 ^ (800 : ℤ) = Q at *
    have hQR : (2 : ℝ) ^ (-300 : ℤ) ≤ Q * R :=
      hv.trans (div_le_self (mul_nonneg Q0 hRp.le) F.ν1)
    have hQ1 : (2 : ℝ) ^ (-930 : ℤ) ≤ Q := by
      have a := hQR.trans (mul_le_mul_of_nonneg_left hR Q0)
      have b : (2 : ℝ) ^ (-930 : ℤ) * 2 ^ 627 ≤ 2 ^ (-300 : ℤ) := by norm_num
      exact le_of_mul_le_mul_right (b.trans a) (by positivity)
    have hR1' : (2 : ℝ) ^ (-650 : ℤ) ≤ R := by
      have a := hQR.trans (mul_le_mul_of_nonneg_right Q1 hRp.le)
      have b : (2 : ℝ) ^ 350 * 2 ^ (-650 : ℤ) ≤ 2 ^ (-300 : ℤ) := by norm_num
      exact le_of_mul_le_mul_left (b.trans a) (by positivity)
    have nQ : Nml Q := by
      unfold Nml; rw [abs_of_nonneg Q0]
      exact ⟨le_trans (by norm_num) hQ1, Q1.trans (by norm_num)⟩
    have nR : Nml R := by
      unfold Nml; rw [abs_of_pos hRp]
      exact ⟨le_trans (by norm_num) hR1', hR.trans (by norm_num)⟩
    have hQRu : Q * R ≤ 2 ^ 977 := by
      refine (mul_le_mul Q1 hR hRp.le (by positivity)).trans ?_
      rw [← pow_add]
    have nQR : Nml (Q * R) := by
      unfold Nml; rw [abs_of_nonneg (mul_nonneg Q0 hRp.le)]
      exact ⟨le_trans (by norm_num) hQR, hQRu.trans (by norm_num)⟩
    have nG : Nml (Q * R / ν) := by
      unfold Nml; rw [abs_of_nonneg (div_nonneg (mul_nonneg Q0 hRp.le) hν0.le)]
      exact ⟨le_trans (by norm_num) hv,
        (div_le_self (mul_nonneg Q0 hRp.le) F.ν1).trans (hQRu.trans (by norm_num))⟩
    have rq1 : Rel qq Q uu := .of_rn q (.inr (le_trans (by norm_num) nQ.1))
    have rr1 : Rel rq R (61 / 10 * uu) :=
      .of_op (by norm_num [uu]) rr (.inr nR) (fun _ => r) (by norm_num [uu])
    have rm : Rel (qq * rq) (Q * R) (82 / 10 * uu) :=
      rq1.mul rr1 (by positivity) (by norm_num [uu]) (.inr nQR) (by norm_num [uu])
    have rg : Rel (qq * rq / N) (Q * R / ν) (103 / 10 * uu) :=
      rm.div F.hN hν0.ne' (by norm_num [uu]) (by norm_num [uu]) (.inr nG) (by norm_num [uu])
    have rV : Rel (qq * rq / N) (V * 2 ^ (800 : ℤ)) (104 / 10 * uu) := by
      refine rel_trans rg (?_ : |Q * R / ν - _| ≤ 1 / 2 ^ 70 * _) (by positivity) (by norm_num [uu])
      rw [eW, ← sub_mul, abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right t3 (abs_nonneg _)
    have := res_mul rV (k := 0) (y := 2 ^ (-800 : ℤ)) (b := s) ⟨hs.1, by rw [hs.2]; simp⟩
      (by positivity) (by positivity) le_rfl (by norm_num [uu]) (by norm_num [uu])
    rwa [mul_assoc V, e800, mul_one] at this

end Mathri.Complex.Rootn
