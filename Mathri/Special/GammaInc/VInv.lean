/-
`v = 1/(3 + √W)` as a pair (`vInv`), in both forms, from the pair of the root.
-/
module

public import Mathri.Special.GammaInc.RootE
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `3 + z + zl`. -/
def vDen (z zl : Binary64) : Binary64 × Binary64 := ((t2s (Mathri.IR.SL.word 4613937818241073152) z).1, (t2s (Mathri.IR.SL.word 4613937818241073152) z).2 + zl)

/-- `1/(d + dl)`. -/
def vInv (b : Bool) (d dl : Binary64) : Binary64 × Binary64 :=
  let v := Mathri.IR.SL.word 4607182418800017408 / d
  (v, (resid b v d (Mathri.IR.SL.word 4607182418800017408) - v * dl) * v)

private theorem consts : (Fin64 (Mathri.IR.SL.word 4613937818241073152) ∧ val (Mathri.IR.SL.word 4613937818241073152) = 3) ∧
    Fin64 (Mathri.IR.SL.word 4607182418800017408) ∧ val (Mathri.IR.SL.word 4607182418800017408) = 1 := by
  have h := of_decodes (w := 4613937818241073152) (q := 3) (by decide +kernel)
  have k := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel)
  push_cast at h k; exact ⟨h, k⟩

theorem vDen_near {z zl : Binary64} {s : ℝ} (fz : Fin64 z) (fl : Fin64 zl) (s0 : 0 ≤ s) (s1 : s ≤ 2 ^ 5) (h1 : |val z - s| ≤ 203 / 100 * (1 / 2 ^ 53) * s)
    (h2 : |val zl| ≤ 2 * (1 / 2 ^ 53) * s) (h3 : |val z + val zl - s| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 67) * s) :
    Fin64 (vDen z zl).1 ∧ Fin64 (vDen z zl).2 ∧ |val (vDen z zl).1 - (3 + s)| ≤ 1 / 2 ^ 51 * (3 + s) ∧ |val (vDen z zl).2| ≤ 1 / 2 ^ 51 * (3 + s) ∧
      |val (vDen z zl).1 + val (vDen z zl).2 - (3 + s)| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 66) * (3 + s) := by
  obtain ⟨⟨f3, v3⟩, -⟩ := consts
  have z1 := abs_le.1 h1
  have za : |val z| ≤ 2 ^ 6 := abs_le.2 ⟨by linarith only [z1.1, s0], by linarith only [z1.2, s0, s1]⟩
  obtain ⟨g1, g2, v, e⟩ := t2s_spec f3 fz (by rw [v3]; norm_num) (za.trans (by norm_num))
  unfold vDen
  rw [v3] at v e
  generalize t2s (Mathri.IR.SL.word 4613937818241073152) z = p at *
  have r := rerr (3 + val z)
  rw [← v] at r
  have a3 : |3 + val z| ≤ 1001 / 1000 * (3 + s) := abs_le.2 ⟨by linarith only [z1.1, s0], by linarith only [z1.2, s0]⟩
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (3 + s) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left (by linarith only [s0] : 3 ≤ 3 + s) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have p2 : |val p.2| ≤ 1002 / 1000 * (1 / 2 ^ 53) * (3 + s) := by
    rw [show val p.2 = -(val p.1 - (3 + val z)) by linarith only [e], abs_neg]; linarith only [r, a3, t, s0]
  have m : |val p.2 + val zl| ≤ 301 / 100 * (1 / 2 ^ 53) * (3 + s) := (abs_add_le _ _).trans (by linarith only [p2, h2, s0])
  obtain ⟨g3, -, r3⟩ := op_add g2 fl (m.trans (by linarith only [s0, s1]))
  refine ⟨g1, g3, ?_, ?_, ?_⟩
  · have := abs_add_le (val p.1 - (3 + val z)) (val z - s)
    rw [show val p.1 - (3 + val z) + (val z - s) = val p.1 - (3 + s) by ring] at this
    linarith only [this, r, a3, t, h1, s0]
  · have := abs_le_of_sub r3; linarith only [this, m, t, s0]
  · have := abs_add_le (val (p.2 + zl) - (val p.2 + val zl)) (val z + val zl - s)
    rw [show val (p.2 + zl) - (val p.2 + val zl) + (val z + val zl - s) = val p.1 + val (p.2 + zl) - (3 + s) by linarith only [e]] at this
    linarith only [this, r3, m, t, h3, s0]

/-- The inverse with its correction, in the reals: `g = v·(1 - v·β)` up to `η`. -/
private theorem inv_real {v g β D δ : ℝ} (D3 : 3 ≤ D) (v0 : 0 < v) (hb : |β - D| ≤ δ * D) (hδ : δ ≤ 1 / 2 ^ 62) (δ0 : 0 ≤ δ) (h : |v * β - 1| ≤ 1 / 2 ^ 50)
    (hg : |g - v * (1 - v * β)| ≤ 1 / 2 ^ 98 * v) : |v + g - 1 / D| ≤ (δ + 1 / 2 ^ 96) * (1 / D) := by
  have D0 : 0 < D := by linarith only [D3]
  have hv := abs_le.1 h
  have hb' := abs_le.1 hb
  have β1 : (1 - 1 / 2 ^ 60) * D ≤ β := by
    have := mul_le_mul_of_nonneg_right hδ D0.le; have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 ^ 60) D0.le
    linarith only [this, n, hb'.1]
  have β0 : 0 < β := lt_of_lt_of_le (mul_pos (by norm_num) D0) β1
  have vD : v * D ≤ 1001 / 1000 := by
    have k := mul_le_mul_of_nonneg_left β1 v0.le
    have vD0 : 0 < v * D := mul_pos v0 D0
    linarith only [k, hv.2, vD0]
  -- times `D`
  have e : (v + g - 1 / D) * D = (g - v * (1 - v * β)) * D + (v * D) * (1 - v * β) + (v * D - 1) := by field_simp; ring
  have e2 : (v * D) * (1 - v * β) + (v * D - 1) = -(v * β - 1) ^ 2 + (v * D - v * β) * (2 - v * β) := by ring
  have a1 : |(g - v * (1 - v * β)) * D| ≤ 1 / 2 ^ 97 := by
    rw [abs_mul, abs_of_pos D0]
    have := mul_le_mul_of_nonneg_right hg D0.le
    linarith only [this, vD]
  have a2 : (v * β - 1) ^ 2 ≤ 1 / 2 ^ 100 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (le_of_eq (by norm_num))
  have a3 : |v * D - v * β| * |2 - v * β| ≤ δ + 1 / 2 ^ 99 := by
    have k1 : |v * D - v * β| ≤ v * D * δ := by
      rw [← mul_sub, abs_mul, abs_of_pos v0, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hb v0.le; linarith only [this]
    have k2 : |2 - v * β| ≤ 1 + 1 / 2 ^ 50 := abs_le.2 ⟨by linarith only [hv.2], by linarith only [hv.1]⟩
    -- `v·D ≤ (1 + 2^-50)/(1 - 2^-60)`
    have k3 : v * D ≤ 1 + 1 / 2 ^ 49 := by
      have k := mul_le_mul_of_nonneg_left β1 v0.le
      linarith only [k, hv.2, vD]
    have k4 := mul_le_mul (k1.trans (mul_le_mul_of_nonneg_right k3 δ0)) k2 (abs_nonneg _) (mul_nonneg (by norm_num) δ0)
    have k5 := mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ (1 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 50) - 1)
    have k6 : (((1 : ℝ) + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 50) - 1) * (1 / 2 ^ 62) ≤ 1 / 2 ^ 99 := by norm_num
    linarith only [k4, k5, k6]
  have a4 : |(v + g - 1 / D) * D| ≤ δ + 1 / 2 ^ 96 := by
    rw [e, add_assoc, e2]
    refine (abs_add_le _ _).trans ((add_le_add a1 (abs_add_le _ _)).trans ?_)
    rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul]
    have n : (1 : ℝ) / 2 ^ 97 + (1 / 2 ^ 100 + 1 / 2 ^ 99) ≤ 1 / 2 ^ 96 := by norm_num
    linarith only [a2, a3, n]
  rw [abs_mul, abs_of_pos D0] at a4
  rw [mul_one_div, le_div_iff₀ D0]; exact a4

/-- **`1/(3 + s)` as a pair.** -/
theorem vInv_near (b : Bool) {d dl : Binary64} {D : ℝ} (fd : Fin64 d) (fl : Fin64 dl) (D3 : 3 ≤ D) (D4 : D ≤ 40) (h1 : |val d - D| ≤ 1 / 2 ^ 51 * D)
    (h2 : |val dl| ≤ 1 / 2 ^ 51 * D) (h3 : |val d + val dl - D| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 66) * D) :
    Fin64 (vInv b d dl).1 ∧ Fin64 (vInv b d dl).2 ∧ |val (vInv b d dl).1 - 1 / D| ≤ 1 / 2 ^ 50 * (1 / D) ∧ |val (vInv b d dl).2| ≤ 1 / 2 ^ 50 * (1 / D) ∧
      |val (vInv b d dl).1 + val (vInv b d dl).2 - 1 / D| ≤ 1 / 2 ^ 62 * (1 / D) := by
  obtain ⟨-, f1, v1⟩ := consts
  have D0 : 0 < D := by linarith only [D3]
  have d1 := abs_le.1 h1
  have dp : 0 < val d := by linarith only [d1.1, D3]
  have q1 : 1 / val d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [d1.1, D3])
  have q2 : 1 / 50 ≤ 1 / val d := one_div_le_one_div_of_le dp (by linarith only [d1.2, D4])
  have qa : |val (Mathri.IR.SL.word 4607182418800017408) / val d| ≤ 1 := by rw [v1, abs_of_pos (by linarith only [q2])]; linarith only [q1]
  have fv := div_fin f1 fd dp.ne' (qa.trans (le_trans (by norm_num) big900))
  have vv := div_val fd fv
  have ev := rerr (val (Mathri.IR.SL.word 4607182418800017408) / val d)
  rw [← vv, v1, abs_of_pos (by linarith only [q2] : 0 < 1 / val d)] at ev
  unfold vInv
  simp only
  generalize Mathri.IR.SL.word 4607182418800017408 = one at *
  generalize one / d = v at *
  have ev' : |val v - 1 / val d| ≤ 1001 / 1000 * (1 / 2 ^ 53) * (1 / val d) := by
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / val d) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left q2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
    linarith only [ev, t, q2]
  have w := abs_le.1 ev'
  have v0 : 1 / 60 ≤ val v := by linarith only [w.1, q2]
  have vp : 0 < val v := by linarith only [v0]
  have v2 : val v ≤ 51 / 100 := by linarith only [w.2, q1]
  -- `v·d` near 1
  have R : |1 - val v * val d| ≤ 1001 / 1000 * (1 / 2 ^ 53) := by
    rw [show 1 - val v * val d = -((val v - 1 / val d) * val d) by field_simp; ring, abs_neg, abs_mul, abs_of_pos dp]
    have := mul_le_mul_of_nonneg_right ev' dp.le
    rwa [mul_assoc, one_div_mul_cancel dp.ne', mul_one] at this
  obtain ⟨g1, u1⟩ := resid_round b fv fd f1 (le_trans (by norm_num) v0) (v2.trans (by norm_num)) (by linarith only [d1.1, D3]) (by linarith only [d1.2, D4])
    (by rw [v1]; exact R.trans (by norm_num))
  rw [v1] at u1
  have r1 := rerr (1 - val v * val d)
  rw [← u1] at r1
  generalize resid b v d one = ρ at *
  have vD : val v * D ≤ 102 / 100 := by
    have a := (abs_le.1 R).1
    have k := mul_le_mul_of_nonneg_left (show (1 - 1 / 2 ^ 51) * D ≤ val d by linarith only [d1.1]) vp.le
    have k2 := mul_pos vp D0
    linarith only [a, k, k2]
  have m1 : |val v * val dl| ≤ 102 / 100 * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_pos vp]; have := mul_le_mul_of_nonneg_left h2 vp.le; linarith only [this, vD]
  obtain ⟨g2, -, r2⟩ := op_mul fv fl (m1.trans (by norm_num))
  generalize v * dl = μ at *
  have m2 : |val μ| ≤ 103 / 100 * (1 / 2 ^ 51) := by have := abs_le_of_sub r2; exact this.trans (le_trans (by linarith only [m1]) (by norm_num : (102 : ℝ) / 100 * (1 / 2 ^ 51) + (1 / 2 ^ 53 * (102 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 1000) ≤ _))
  have m3 : |val ρ| ≤ 1002 / 1000 * (1 / 2 ^ 53) := by have := abs_le_of_sub r1; exact this.trans (le_trans (by linarith only [R]) (by norm_num : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) + (1 / 2 ^ 53 * (1001 / 1000 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) ≤ _))
  have m4 : |val ρ - val μ| ≤ 129 / 100 * (1 / 2 ^ 51) := (abs_sub _ _).trans (by linarith only [m2, m3])
  obtain ⟨g3, -, r3⟩ := op_sub g1 g2 (m4.trans (by norm_num))
  generalize ρ - μ = σ at *
  have m5 : |val σ| ≤ 130 / 100 * (1 / 2 ^ 51) := by have := abs_le_of_sub r3; exact this.trans (le_trans (by linarith only [m4]) (by norm_num : (129 : ℝ) / 100 * (1 / 2 ^ 51) + (1 / 2 ^ 53 * (129 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 1000) ≤ _))
  have m6 : |val σ * val v| ≤ 130 / 100 * (1 / 2 ^ 51) * val v := by rw [abs_mul, abs_of_pos vp]; exact mul_le_mul_of_nonneg_right m5 vp.le
  obtain ⟨g4, -, r4⟩ := op_mul g3 fv (m6.trans (by linarith only [v2, vp]))
  generalize σ * v = γ at *
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * val v := le_trans (by norm_num) (mul_le_mul_of_nonneg_left v0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  -- against `v(1 - v·(d + dl))`
  have s1 : |val σ - (1 - val v * (val d + val dl))| ≤ 5 / 2 ^ 104 := by
    have k1 := abs_add_le (val σ - (val ρ - val μ)) (val ρ - (1 - val v * val d))
    have k2 := abs_add_le (val σ - (val ρ - val μ) + (val ρ - (1 - val v * val d))) (val v * val dl - val μ)
    rw [show val σ - (val ρ - val μ) + (val ρ - (1 - val v * val d)) + (val v * val dl - val μ) = val σ - (1 - val v * (val d + val dl)) by ring, abs_sub_comm (val v * val dl)] at k2
    have n : (1 : ℝ) / 2 ^ 53 * (129 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * (1001 / 1000 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) +
      (1 / 2 ^ 53 * (102 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 1000) ≤ 5 / 2 ^ 104 := by norm_num
    linarith only [k1, k2, r1, r2, r3, m4, m1, R, n]
  have s2 : |val γ - val v * (1 - val v * (val d + val dl))| ≤ 1 / 2 ^ 98 * val v := by
    have k1 := abs_add_le (val γ - val σ * val v) (val v * (val σ - (1 - val v * (val d + val dl))))
    rw [show val γ - val σ * val v + val v * (val σ - (1 - val v * (val d + val dl))) = val γ - val v * (1 - val v * (val d + val dl)) by ring, abs_mul (val v), abs_of_pos vp] at k1
    have k2 := mul_le_mul_of_nonneg_left s1 vp.le
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (130 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 900 + 5 / 2 ^ 104 ≤ 1 / 2 ^ 98) vp.le
    linarith only [k1, k2, r4, m6, t, n]
  have s3 : |val v * (val d + val dl) - 1| ≤ 1 / 2 ^ 50 := by
    rw [show val v * (val d + val dl) - 1 = -(1 - val v * val d) + val v * val dl by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add R m1).trans (by norm_num)
  have F := inv_real D3 vp h3 (by norm_num) (by norm_num) s3 s2
  have iD : 0 < 1 / D := by positivity
  have v3 : val v ≤ 102 / 100 * (1 / D) := by rw [mul_one_div, le_div_iff₀ D0]; exact vD
  have g5 : |val γ| ≤ 135 / 100 * (1 / 2 ^ 51) * (1 / D) := by
    have := abs_le_of_sub r4
    have n := mul_le_mul_of_nonneg_left v3 (by norm_num : (0 : ℝ) ≤ 130 / 100 * (1 / 2 ^ 51) + 1 / 2 ^ 53 * (130 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 900)
    have n2 := mul_le_mul_of_nonneg_right (by norm_num : ((130 : ℝ) / 100 * (1 / 2 ^ 51) + 1 / 2 ^ 53 * (130 / 100 * (1 / 2 ^ 51)) + 1 / 2 ^ 900) * (102 / 100) ≤ 135 / 100 * (1 / 2 ^ 51)) iD.le
    linarith only [this, m6, t, n, n2]
  refine ⟨fv, g4, ?_, by linarith only [g5, iD], F.trans (mul_le_mul_of_nonneg_right (by norm_num) iD.le)⟩
  have := abs_sub (val v + val γ - 1 / D) (val γ)
  rw [show val v + val γ - 1 / D - val γ = val v - 1 / D by ring] at this
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 66 + 1 / 2 ^ 96 ≤ 1 / 2 ^ 60) iD.le
  linarith only [this, F, g5, n, iD]

end Mathri.Special.GammaInc
