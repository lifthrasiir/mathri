/-
The error of the `cr` fast paths of the binary64 logarithms in any rounding mode, on real numbers:
`Mathri.Log.lf_quint`, `lf_sum` and `lf_width` with every rounding within `2^-52` (`RndM`).
-/
module

public import Mathri.Log.F64.CR.FastErr

@[expose] public section

namespace Mathri.Log

set_option exponentiation.threshold 2000

/-- One rounding in any mode, `2^-199` for its absolute part. -/
abbrev RndM (r x : ℝ) : Prop := |r - x| ≤ |x| / 2 ^ 52 + 1 / 2 ^ 199

theorem RndM.abs_le {r x X : ℝ} (h : RndM r x) (hx : |x| ≤ X) :
    |r - x| ≤ X / 2 ^ 52 + 1 / 2 ^ 199 ∧ |r| ≤ X + X / 2 ^ 52 + 1 / 2 ^ 199 := by
  have h1 : |r - x| ≤ X / 2 ^ 52 + 1 / 2 ^ 199 := by linarith only [h, hx]
  have := abs_sub_abs_le_abs_sub r x
  exact ⟨h1, by linarith only [this, h1, hx]⟩

private theorem mul_add_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b + c| ≤ A * B + C := by
  have h := abs_add_le (a * b) c
  rw [abs_mul] at h
  have := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [h, this, hc]

private theorem close_fma {a a' b b' c c' A B da db dc : ℝ} (ha : |a| ≤ A) (hb : |b'| ≤ B)
    (h1 : |a' - a| ≤ da) (h2 : |b' - b| ≤ db) (h3 : |c' - c| ≤ dc) :
    |a' * b' + c' - (a * b + c)| ≤ da * B + A * db + dc := by
  have e : a' * b' + c' - (a * b + c) = ((a' - a) * b' + a * (b' - b)) + (c' - c) := by ring
  rw [e]
  have h := abs_add_le ((a' - a) * b' + a * (b' - b)) (c' - c)
  have h' := abs_add_le ((a' - a) * b') (a * (b' - b))
  rw [abs_mul, abs_mul] at h'
  have m1 := mul_le_mul h1 hb (abs_nonneg _) ((abs_nonneg _).trans h1)
  have m2 := mul_le_mul ha h2 (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [h, h', m1, m2, h3]

/-- **The quintic** by Estrin's scheme, in any mode. -/
theorem lf_quintM {B v v2 p0 p1 p2 p3 p4 p5 t1 t2 t3 t4 q : ℝ} (hB0 : 1 / 5 ≤ B)
    (hB1 : B ≤ 3 / 4) (hv : |v| ≤ 3 / 512) (h0 : |p0| ≤ B) (h1 : |p1| ≤ B) (h2 : |p2| ≤ B)
    (h3 : |p3| ≤ B) (h4 : |p4| ≤ B) (h5 : |p5| ≤ B) (hv2 : RndM v2 (v * v))
    (ht1 : RndM t1 (v * p5 + p4)) (ht2 : RndM t2 (v * p3 + p2)) (ht3 : RndM t3 (v2 * t1 + t2))
    (ht4 : RndM t4 (v * p1 + p0)) (hq : RndM q (v2 * t3 + t4)) :
    |q - quintR p0 p1 p2 p3 p4 p5 v| ≤ 41 / 10 * B / 2 ^ 53 ∧ |q| ≤ 102 / 100 * B ∧
      |v2| ≤ 1 / 2 ^ 14 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧ |t3| ≤ 1 ∧ |t4| ≤ 1 := by
  have hvv : |v * v| ≤ 9 / 512 ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e2, b2⟩ := hv2.abs_le hvv
  obtain ⟨e1, b1⟩ := ht1.abs_le (mul_add_le hv h5 h4)
  obtain ⟨e3, b3⟩ := ht2.abs_le (mul_add_le hv h3 h2)
  obtain ⟨e4, b4⟩ := ht4.abs_le (mul_add_le hv h1 h0)
  have b1' : |t1| ≤ 1 := by linarith only [b1, hB1]
  have b3' : |t2| ≤ 1007 / 1000 * B := by linarith only [b3, hB0]
  have b2' : |v2| ≤ 1 / 2 ^ 14 := b2.trans (by norm_num)
  obtain ⟨e5, b5⟩ := ht3.abs_le (mul_add_le b2' b1' b3')
  have b5' : |t3| ≤ 1 := by linarith only [b5, hB1]
  have b4' : |t4| ≤ 1007 / 1000 * B := by linarith only [b4, hB0]
  obtain ⟨e6, b6⟩ := hq.abs_le (mul_add_le b2' b5' b4')
  refine ⟨?_, by linarith only [b6, hB0], b2', b1', by linarith only [b3', hB1], b5',
    by linarith only [b4', hB1]⟩
  have c1 := close_fma hvv b1' e2 e1 e3
  have d1 := abs_sub_le t3 (v2 * t1 + t2) (v * v * (v * p5 + p4) + (v * p3 + p2))
  have c2 := close_fma hvv b5' e2 (d1.trans (add_le_add e5 c1)) e4
  have d2 := abs_sub_le q (v2 * t3 + t4) (quintR p0 p1 p2 p3 p4 p5 v)
  unfold quintR at d2 ⊢
  linarith only [d2, c2, e6, hB0, hB1]

/-- **The sum** in any mode: `h + l` against `Y`, for `s + t = h + e`, `e1` near `e`. -/
theorem lf_sumM {B φ W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : RndM v2 W) (hqQ : |q - Q| ≤ 41 / 10 * B / 2 ^ 53) (hq : |q| ≤ 102 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : RndM h st) (he1 : RndM e1 (st - h))
    (ha : |a| ≤ M / 2 ^ 22) (hY : |st + a + G - Y| ≤ M / 2 ^ 70 + M / 2 ^ 75)
    (hl0 : RndM l0 (e1 + a))
    (hl : RndM l (v2 * q + l0)) :
    |h + l - Y| ≤ (83 / 10 * B + φ) / 2 ^ 53 * W + (1 / 2 ^ 70 + 1 / 2 ^ 72) * M ∧
      |l| ≤ 103 / 100 * B * W + M / 2 ^ 20 := by
  have hh' : |st - h| ≤ M / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [abs_sub_comm, hM]; exact hh
  obtain ⟨d1, b1⟩ := he1.abs_le hh'
  have be1 : |e1| ≤ M / 2 ^ 51 := by linarith only [b1, hM0]
  have be : |e1 + a| ≤ M / 2 ^ 22 + M / 2 ^ 51 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ M / 2 ^ 21 := by linarith only [b0, hM0]
  have dv : |v2 - W| ≤ W / 2 ^ 52 + 1 / 2 ^ 199 := by
    have := hv2; rwa [RndM, abs_of_nonneg hW0] at this
  have c0 : |v2 * q - W * Q| ≤ (W / 2 ^ 52 + 1 / 2 ^ 199) * (102 / 100 * B) +
      W * (41 / 10 * B / 2 ^ 53) := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have h1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h1
    have m1 := mul_le_mul dv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    linarith only [h1, m1, m2]
  have c1 : |v2 * q| ≤ (W + W / 2 ^ 52 + 1 / 2 ^ 199) * (102 / 100 * B) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    exact mul_le_mul (by linarith only [this, dv]) hq (abs_nonneg _) (by positivity)
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have c2 : |v2 * q + l0| ≤ 1021 / 1000 * (B * W) + M / 2 ^ 21 + B / 2 ^ 198 := by
    have := abs_add_le (v2 * q) l0
    linarith only [this, c1, b0', hBW, hB0]
  obtain ⟨dl, bl⟩ := hl.abs_le c2
  refine ⟨?_, by linarith only [bl, hBW, hB1, hM0]⟩
  have e : h + l - Y = (l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)) +
      (e1 - (st - h)) + (st + a + G - Y) := by ring
  rw [e]
  have a0 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)) +
    (e1 - (st - h))) (st + a + G - Y)
  have a1 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)))
    (e1 - (st - h))
  have a2 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G)) (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le (l - (v2 * q + l0)) (v2 * q - W * Q)
  linarith only [a0, a1, a2, a3, a4, dl, c0, hG, d0, d1, hY, hBW, hB0, hB1, hM0]

/-- **The width of the test** in any mode, twice the width of `lf_width`. -/
theorem lf_widthM {B φ cE W v2 M h l e w st δ : ℝ} (hB0 : 0 ≤ B) (hφ : 0 ≤ φ)
    (hc : 52 / 10 * B + φ + 1 / 100 ≤ 99 / 100 * cE) (hc1 : cE ≤ 16) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1 / 2 ^ 14) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M) (hM1 : M ≤ 2 ^ 11)
    (hv2 : RndM v2 W) (hh : RndM h st) (hw : RndM w (|h| * (1 / 2 ^ 69)))
    (he : RndM e (v2 * (2 * cE / 2 ^ 53) + w))
    (hδ : δ ≤ (83 / 10 * B + φ) / 2 ^ 53 * W + (1 / 2 ^ 70 + 1 / 2 ^ 72) * M)
    (hl : |l| ≤ 103 / 100 * B * W + M / 2 ^ 20) :
    0 ≤ e ∧ e ≤ 1 ∧ δ + (|l| + e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ e ∧
      cE * W / 2 ^ 52 * (1 - 1 / 2 ^ 49) + M / 2 ^ 69 * (1 - 1 / 2 ^ 47) ≤ e ∧
      e ≤ cE * W / 2 ^ 51 + M / 2 ^ 68 := by
  have hcE : 0 ≤ cE := by linarith only [hc, hB0, hφ]
  have hcW : 0 ≤ cE * W := mul_nonneg hcE hW0
  have hcW1 : cE * W ≤ 16 / 2 ^ 14 := by
    have := mul_le_mul hc1 hW1 hW0 (by norm_num); linarith only [this]
  have hh' := abs_le.1 hh
  rw [← hM] at hh'
  have g1 : |h| ≤ M + M / 2 ^ 52 + 1 / 2 ^ 199 := (hh.abs_le hM.ge).2
  have g2 : M - M / 2 ^ 52 - 1 / 2 ^ 199 ≤ |h| := by
    have := abs_sub_abs_le_abs_sub st h
    rw [abs_sub_comm, ← hM] at this
    have h2 : |h - st| ≤ M / 2 ^ 52 + 1 / 2 ^ 199 := by rw [hM]; exact hh
    linarith only [this, h2]
  have w0 := abs_nonneg h
  rw [RndM, abs_of_nonneg (mul_nonneg w0 (by norm_num) : 0 ≤ |h| * (1 / 2 ^ 69))] at hw
  rw [RndM, abs_of_nonneg hW0] at hv2
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨v1, v2'⟩ := abs_le.1 hv2
  have hcc : 0 ≤ 2 * cE / 2 ^ 53 := by positivity
  have p1 := mul_le_mul_of_nonneg_right (show W - (W / 2 ^ 52 + 1 / 2 ^ 199) ≤ v2 by
    linarith only [v1]) hcc
  have p2 := mul_le_mul_of_nonneg_right (show v2 ≤ W + (W / 2 ^ 52 + 1 / 2 ^ 199) by
    linarith only [v2']) hcc
  have q1 : cE * W / 2 ^ 52 * (1 - 1 / 2 ^ 52) + M / 2 ^ 69 * (1 - 1 / 2 ^ 49) ≤
      v2 * (2 * cE / 2 ^ 53) + w := by
    linarith only [p1, w1, g2, hM0, hc1]
  have q2 : v2 * (2 * cE / 2 ^ 53) + w ≤
      cE * W / 2 ^ 52 * (1 + 1 / 2 ^ 52) + M / 2 ^ 69 * (1 + 1 / 2 ^ 49) := by
    linarith only [p2, w2, g1, hM0, hc1]
  have q0 : 0 ≤ v2 * (2 * cE / 2 ^ 53) + w := le_trans (by linarith only [hcW, hM0]) q1
  rw [RndM, abs_of_nonneg q0] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have r1 : cE * W / 2 ^ 52 * (1 - 1 / 2 ^ 49) + M / 2 ^ 69 * (1 - 1 / 2 ^ 47) ≤ e := by
    linarith only [e1, q1, q2, hcW, hM0]
  have r2 : e ≤ cE * W / 2 ^ 51 + M / 2 ^ 68 := by
    linarith only [e2, q2, hcW, hM0]
  have hc' := mul_le_mul_of_nonneg_right hc hW0
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have hφW : 0 ≤ φ * W := mul_nonneg hφ hW0
  refine ⟨by linarith only [r1, hcW, hM0], by linarith only [r2, hcW1, hM1], ?_, r1, r2⟩
  linarith only [hδ, hl, r1, r2, hc', hM0, hcW, hBW, hW0, hφW]

end Mathri.Log
