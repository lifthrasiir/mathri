/-
Temme's form as a factor: the error of `p + q` against `M = Y·exp(W)`, `Y` the one of `P` and `Q` it belongs to, in absolute terms (`temPQ_abs`). The
forward function's bound is relative to the sum, which is too much at `a = 1`.
-/
module

public import Mathri.Special.GammaInc.TemSum
public import Mathri.Special.GammaInc.ExpAll
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `temSum_near` with the errors of the terms apart. -/
theorem temSum_abs (b : Bool) {sg z zl Sh Sl gh gl : Binary64} {σ s U g c η : ℝ} (fs : Fin64 sg) (hs : val sg = σ) (H : σ = 1 ∨ σ = -1) (s0 : 0 ≤ s) (s1 : s ≤ 28)
    (fz : Fin64 z) (fl : Fin64 zl) (h1 : |val z - s| ≤ 203 / 100 * (1 / 2 ^ 53) * s) (h2 : |val zl| ≤ 2 * (1 / 2 ^ 53) * s)
    (h3 : |val z + val zl - s| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 67) * s) (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (_η0 : 0 ≤ η) (η1 : η ≤ 69 / 100) (U1 : 87 / 1000 ≤ U) (U2 : U ≤ 18 / 100)
    (hg : PNear gh gl g (1 / 2 ^ 100 * g)) (g1 : 1 / 2 ^ 250 ≤ g) (g2 : g ≤ 1)
    (c0 : 0 ≤ c) (c2 : c ≤ 12) (hg' : g ≤ c * (erfcx s / 2 - σ * (U * g))) :
    let r := temSum b sg z zl Sh Sl gh gl
    let G := erfcx s / 2 - σ * (U * g)
    1 / 400 ≤ G ∧ G ≤ 1 ∧ Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.2| ≤ 1 / 2 ^ 40 * G ∧
      |val r.1 + val r.2 - G| ≤ (107 / 100 * (erfcx s / 2) + (η + 1 / 10000) * g + 1 / 2000 * G) / 2 ^ 53 := by
  intro r G
  have D0 : 0 < 3 + s := by linarith only [s0]
  obtain ⟨d1, d2, d3, d4, d5⟩ := vDen_near fz fl s0 (by linarith only [s1]) h1 h2 h3
  obtain ⟨v1, v2, v3, v4, v5⟩ := vInv_near b d1 d2 (by linarith only [s0]) (by linarith only [s1]) d3 d4 d5
  obtain ⟨q0, e, he, he6, he', hr⟩ := temRow_near b s0 s1 v1 v2 v3 v4 v5
  have V1 : 1 / (3 + s) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith only [s0])
  have V2 : 1 / 31 ≤ 1 / (3 + s) := one_div_le_one_div_of_le D0 (by linarith only [s1])
  have E : erfcx s / 2 = erfcx s * (3 + s) / 2 * (1 / (3 + s)) := by field_simp
  have E1 : erfcx s ≤ 1 := erfcx_le_one s0
  have q1 : erfcx s * (3 + s) / 2 ≤ 31 / 2 := by
    have := mul_le_mul_of_nonneg_right E1 D0.le; linarith only [this, s1]
  have heK := he
  have U0 : 0 < U := by linarith only [U1]
  -- the products
  have wq : Wide (erfcx s * (3 + s) / 2) := ⟨le_trans (by norm_num) (q0.trans (le_abs_self _)), by
    rw [abs_of_pos (by linarith only [q0])]; exact q1.trans (by norm_num)⟩
  have hv : PNear (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2 (1 / (3 + s)) (1 / 2 ^ 62 * (1 / (3 + s))) :=
    ⟨v1, v2, v4.trans (by
      rw [abs_of_pos (by linarith only [V2])]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2])), v5⟩
  have wv : Wide (1 / (3 + s)) := ⟨le_trans (by norm_num) (V2.trans (le_abs_self _)), by
    rw [abs_of_pos (by linarith only [V2])]; exact V1.trans (by norm_num)⟩
  have aU : |-U| = U := by rw [abs_neg, abs_of_pos U0]
  have wS : Wide (-U) := ⟨by rw [aU]; exact le_trans (by norm_num) U1, by rw [aU]; exact (U2).trans (by norm_num)⟩
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) g1
  have wg : Wide g := ⟨le_trans (by norm_num) (g1.trans (le_abs_self _)), by rw [abs_of_pos g0]; exact g2.trans (by norm_num)⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ := pMul_near b hr hv wq wv (by
    rw [abs_of_pos (by linarith only [q0])]
    exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [q0]))) (by
    rw [abs_of_pos (by linarith only [V2])]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2]))
  obtain ⟨w1, w2, w3, w4, w5⟩ := pMul_near b hS hg wS wg (by
    rw [aU]; exact le_trans (by rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [η1]) (mul_le_mul_of_nonneg_left U1 (by positivity))) (by
    rw [abs_of_pos g0]; exact mul_le_mul_of_nonneg_right (by norm_num) g0.le)
  have er : r = pSum sg (pMul b ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 2 (SL.word 0)) ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 0 (SL.word 0))
    (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2) (pMul b Sh Sl gh gl) := rfl
  clear_value r
  have GG : G = erfcx s / 2 - σ * (U * g) := rfl
  clear_value G
  generalize pMul b ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 2 (SL.word 0)) ((temRow b (vInv b (vDen z zl).1 (vDen z zl).2)).getD 0 (SL.word 0)) (vInv b (vDen z zl).1 (vDen z zl).2).1 (vInv b (vDen z zl).1 (vDen z zl).2).2 = m at *
  generalize pMul b Sh Sl gh gl = w at *
  have half : erfcx s * (3 + s) / 2 * (1 / (3 + s)) ≤ 1 / 2 := by rw [← E]; linarith only [E1]
  rw [← GG] at hg'
  rw [E] at GG ⊢
  clear hr hv wq wv wS wg hS hg E E1 d1 d2 d3 d4 d5 v1 v2 v3 v4 v5 h1 h2 h3 fz fl he he'
  generalize erfcx s * (3 + s) / 2 = q at *
  generalize 1 / (3 + s) = V at *
  have Q0 : 0 < q := by linarith only [q0]
  have V0 : 0 < V := by linarith only [V2]
  have qV := mul_pos Q0 V0
  have Ug := mul_pos U0 g0
  have qVl : 29 / 100 * (1 / 31) ≤ q * V := mul_le_mul q0 V2 (by norm_num) Q0.le
  rw [show -U * g = -(U * g) by ring] at w3 w4 w5
  simp only [abs_neg, abs_of_pos Ug, abs_of_pos U0, abs_of_pos g0] at w3 w4 w5
  rw [abs_of_pos qV] at m3 m4 m5
  rw [abs_of_pos Q0, abs_of_pos V0] at m5
  subst er
  -- the errors of the terms
  have M5 : |val m.1 + val m.2 - q * V| ≤ (107 / 100 / 2 ^ 53 * q) * V := by
    refine m5.trans ?_
    have a := mul_le_mul_of_nonneg_right heK V0.le
    have n : (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 94 ≤ 1 / 100 / 2 ^ 53 := by norm_num
    have := mul_le_mul_of_nonneg_right n qV.le
    linarith only [this, a]
  have W5 : |val w.1 + val w.2 - -(U * g)| ≤ ((η + 1 / 10000) / 2 ^ 53) * g := by
    refine w5.trans ?_
    have a := mul_le_mul_of_nonneg_right (U2) g0.le
    have n : (1 : ℝ) / 2 ^ 100 * (18 / 100) + 1 / 2 ^ 94 * (18 / 100) ≤ 1 / 10000 / 2 ^ 53 := by norm_num
    have := mul_le_mul_of_nonneg_right n g0.le
    linarith only [this, a]
  have W6 : |-(val w.1 + val w.2) - U * g| ≤ ((η + 1 / 10000) / 2 ^ 53) * g := by
    rw [show -(val w.1 + val w.2) - U * g = -(val w.1 + val w.2 - -(U * g)) by ring, abs_neg]; exact W5
  -- the sum
  obtain ⟨G0, G1, G2, G3⟩ : 1 / 400 ≤ G ∧ q * V ≤ 317 / 100 * G ∧ U * g ≤ 317 / 100 * G ∧
      |val m.1 + val m.2 - q * V| + |val w.1 + val w.2 - -(U * g)| ≤ (107 / 100 * (q * V) + (η + 1 / 10000) * g) / 2 ^ 53 := by
    rw [show |val w.1 + val w.2 - -(U * g)| = |-(val w.1 + val w.2) - U * g| by rw [← abs_neg]; ring_nf]
    have Gp : 0 < G := by
      by_contra h; have := mul_nonneg c0 (by linarith only [h] : 0 ≤ -G); linarith only [this, hg', g0]
    have a := mul_le_mul_of_nonneg_right (U2) g0.le
    have k := mul_le_mul_of_nonneg_right c2 Gp.le
    have S : |val m.1 + val m.2 - q * V| + |-(val w.1 + val w.2) - U * g| ≤ (107 / 100 * (q * V) + (η + 1 / 10000) * g) / 2 ^ 53 := by
      refine (add_le_add M5 W6).trans (le_of_eq ?_); ring
    rcases H with rfl | rfl
    · have GG : G = q * V - U * g := by rw [GG]; ring
      exact ⟨by linarith only [GG, a, k, hg', qVl], by linarith only [GG, a, k, hg', Gp], by linarith only [a, k, hg', Gp], S⟩
    · have GG : G = q * V + U * g := by rw [GG]; ring
      exact ⟨by linarith only [GG, qVl, Ug], by linarith only [GG, qV, Ug], by linarith only [GG, qV, Ug], S⟩
  have Gp : 0 < G := by linarith only [G0]
  have G5 : G ≤ 1 := by
    have a := mul_le_mul (U2) g2 g0.le (by norm_num)
    rcases H with rfl | rfl <;> linarith only [GG, a, half, Ug]
  have h := H
  have G4 : 4 * G ≤ 4 := by linarith only [G5]
  have GD : 1 / 2 ^ 600 ≤ 4 * G := le_trans (by norm_num) (mul_le_mul_of_nonneg_left G0 (by norm_num : (0 : ℝ) ≤ 4))
  have top : ∀ {x X y : ℝ}, 0 < X → X ≤ 317 / 100 * G → |y| = X → |x - y| ≤ 7 / 2 ^ 50 * X → |x| ≤ 4 * G := fun {x X y} X0 h1 hy h2 => by
    have a := abs_le_of_sub h2
    rw [hy] at a
    have : 7 / 2 ^ 50 * X ≤ 1 / 100 * X := mul_le_mul_of_nonneg_right (by norm_num) X0.le
    linarith only [a, this, h1, Gp]
  have bot : ∀ {x X : ℝ}, X ≤ 317 / 100 * G → |x| ≤ 5 / 2 ^ 49 * X → |x| ≤ 1 / 2 ^ 46 * (4 * G) := fun {x X} h1 h2 => by
    have a := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 / 2 ^ 49)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) / 2 ^ 49 * (317 / 100) ≤ 1 / 2 ^ 46 * 4) Gp.le
    linarith only [a, n, h2]
  obtain ⟨p1, p2, p3, p4⟩ := pSum_near fs hs h G4 GD m1 m2 w1 w2 (top qV G1 (abs_of_pos qV) m3) (top Ug G2 (by rw [abs_neg, abs_of_pos Ug]) w3)
    (bot G1 m4) (bot G2 w4) le_rfl le_rfl
  refine ⟨G0, G5, p1, p2, p3.trans ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 44 * 4 ≤ 1 / 2 ^ 40) Gp.le
    linarith only [this]
  · rw [show q * V + σ * -(U * g) = G by rw [GG]; ring] at p4
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 97 * 4 ≤ 1 / 2000 / 2 ^ 53) Gp.le
    linarith only [this, p4, G3]

/-- **The factor**, for `Y` near `erfc(√W)/2 - σ·e^(-W)·U·g`. -/
theorem temPQ_abs (b : Bool) {sg E El Sh Sl gh gl : Binary64} {σ W U g η Y : ℝ} (fs : Fin64 sg) (hs : val sg = σ) (hσ : σ = 1 ∨ σ = -1) (W0 : 0 ≤ W) (W1 : W ≤ 784)
    (H : ENear E El W) (hW : W = 0 ∨ 1 / 2 ^ 112 ≤ W) (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (η0 : 0 ≤ η) (η1 : η ≤ 69 / 100) (U1 : 87 / 1000 ≤ U) (U2 : U ≤ 18 / 100)
    (hg : PNear gh gl g (1 / 2 ^ 100 * g)) (g1 : 1 / 2 ^ 250 ≤ g) (g2 : g ≤ 1) (Y0 : 0 < Y)
    (hT : |erfc √W / 2 - σ * (Real.exp (-W) * (U * g)) - Y| ≤ 1 / 2 ^ 60 * Y) (hl : g ≤ 1165 / 100 * (Real.exp W * Y)) :
    let r := temSum b sg (rAll b E El).1 (rAll b E El).2 Sh Sl gh gl
    let M := Real.exp W * Y
    1 / 500 ≤ M ∧ M ≤ 101 / 100 ∧ M ≤ 1001 / 1000 * (erfcx √W / 2 - σ * (U * g)) ∧ erfcx √W / 2 - σ * (U * g) ≤ 1001 / 1000 * M ∧ Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.2| ≤ |val r.1| ∧ |val r.1| ≤ 2 ∧
      |val r.1 + val r.2 - M| ≤ (107 / 100 * (erfcx √W / 2) + (η + 1 / 10000) * g + 9 / 1000 * M) / 2 ^ 53 := by
  intro r M
  obtain ⟨z1, z2, z3, z4, z5⟩ := rAll_near b H hW (W1.trans (by norm_num))
  have s0 := Real.sqrt_nonneg W
  have s2 := Real.sq_sqrt W0
  have s1 : √W ≤ 28 := Real.sqrt_le_iff.2 ⟨by norm_num, W1.trans (by norm_num)⟩
  have Xp := Real.exp_pos W
  have XX : Real.exp W * Real.exp (-W) = 1 := by rw [← Real.exp_add]; simp
  have ex : erfcx √W = Real.exp W * erfc √W := by unfold erfcx; rw [s2]
  have M0 : 0 < M := mul_pos Xp Y0
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) g1
  have hG : |erfcx √W / 2 - σ * (U * g) - M| ≤ 1 / 2 ^ 60 * M := by
    have k := mul_le_mul_of_nonneg_left hT Xp.le
    rw [← abs_of_pos Xp, ← abs_mul, abs_of_pos Xp] at k
    rw [show erfcx √W / 2 - σ * (U * g) - M = Real.exp W * (erfc √W / 2 - σ * (Real.exp (-W) * (U * g)) - Y) by
      rw [ex]; linear_combination (σ * (U * g)) * XX]
    exact k.trans (le_of_eq (by ring))
  have k := abs_le.1 hG
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 6) M0.le
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := temSum_abs b (σ := σ) (c := 1166 / 100) fs hs hσ s0 s1 z1 z2 z3 z4 z5 hS η0 η1 U1 U2 hg g1 g2 (by norm_num) (by norm_num)
    (by linarith only [k.1, n, hl, g0])
  have er : temSum b sg (rAll b E El).1 (rAll b E El).2 Sh Sl gh gl = r := rfl
  rw [er] at t3 t4 t5 t6
  have eX : 0 ≤ erfcx √W := (erfcx_pos _).le
  have X1 : erfcx √W ≤ 1 := erfcx_le_one s0
  generalize erfcx √W / 2 - σ * (U * g) = G at *
  clear_value r M
  have a5 := abs_le.1 t5
  have a6 := abs_le.1 t6
  have E1 : (107 / 100 * (erfcx √W / 2) + (η + 1 / 10000) * g + 1 / 2000 * G) / 2 ^ 53 ≤ 1 / 2 ^ 50 := by
    have q := mul_le_mul (show η + 1 / 10000 ≤ 7 / 10 by linarith only [η1]) g2 g0.le (by norm_num)
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [q, X1, t2]
  have n40 : 1 / 2 ^ 40 * G ≤ 1 / 1000 * G := mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [t1])
  have n50 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 10 ^ 6 := by norm_num
  have R0 : 0 < val r.1 := by linarith only [a5.2, a6.1, E1, n40, n50, t1]
  refine ⟨by linarith only [k.1, n, t1, M0, k.2], by linarith only [k.1, n, t2], by linarith only [k.1, n, M0], by linarith only [k.2, n, M0], t3, t4, ?_, ?_, ?_⟩
  · rw [abs_of_pos R0]; exact t5.trans (by linarith only [a5.2, a6.1, E1, n40, n50, t1])
  · rw [abs_of_pos R0]; linarith only [a5.1, a6.2, E1, n40, n50, t2, t1]
  · have := abs_add_le (val r.1 + val r.2 - G) (G - M)
    rw [sub_add_sub_cancel] at this
    have m := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 8 / 1000 / 2 ^ 53) M0.le
    have GM : G ≤ 101 / 100 * M := by linarith only [k.2, n, M0]
    linarith only [this, t6, hG, m, GM, M0]

end Mathri.Special.GammaInc
