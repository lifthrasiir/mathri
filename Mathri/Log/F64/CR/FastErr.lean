/-
The error of the fast paths of the binary64 correctly rounded logarithms, on real numbers
(`Mathri.Log.F64.CR.FastEnd` has the program). With `u = 2^-53` and `|v| ≤ 3/512`:

* `lf_quint`: the quintic by Estrin's scheme, within `2.05·B·u` of its value, all its coefficients
  at most `B`;
* `lf_sum`: `h + l` against the result `Y`, with a bound proportional to `v²` and one proportional
  to `|s + t|`: whatever is rounded coarsely is a multiple of `v²`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log

set_option exponentiation.threshold 2000

/-- One rounding, `ε = 2^-200` for its absolute part. -/
abbrev Rnd (r x : ℝ) : Prop := |r - x| ≤ |x| / 2 ^ 53 + 1 / 2 ^ 200

theorem Rnd.abs_le {r x X : ℝ} (h : Rnd r x) (hx : |x| ≤ X) :
    |r - x| ≤ X / 2 ^ 53 + 1 / 2 ^ 200 ∧ |r| ≤ X + X / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h1 : |r - x| ≤ X / 2 ^ 53 + 1 / 2 ^ 200 := by linarith only [h, hx]
  have := abs_sub_abs_le_abs_sub r x
  exact ⟨h1, by linarith only [this, h1, hx]⟩

private theorem abs_mul_add_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b + c| ≤ A * B + C := by
  have h := abs_add_le (a * b) c
  rw [abs_mul] at h
  have := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [h, this, hc]

/-- `a'·b' + c'` against `a·b + c`. -/
private theorem fma_close {a a' b b' c c' A B da db dc : ℝ} (ha : |a| ≤ A) (hb : |b'| ≤ B)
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

/-- The quintic. -/
def quintR (p0 p1 p2 p3 p4 p5 v : ℝ) : ℝ :=
  v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)) + (v * p1 + p0)

/-- **The quintic** by Estrin's scheme. -/
theorem lf_quint {B v v2 p0 p1 p2 p3 p4 p5 t1 t2 t3 t4 q : ℝ} (hB0 : 1 / 5 ≤ B) (hB1 : B ≤ 3 / 4)
    (hv : |v| ≤ 3 / 512) (h0 : |p0| ≤ B) (h1 : |p1| ≤ B) (h2 : |p2| ≤ B) (h3 : |p3| ≤ B)
    (h4 : |p4| ≤ B) (h5 : |p5| ≤ B) (hv2 : Rnd v2 (v * v)) (ht1 : Rnd t1 (v * p5 + p4))
    (ht2 : Rnd t2 (v * p3 + p2)) (ht3 : Rnd t3 (v2 * t1 + t2)) (ht4 : Rnd t4 (v * p1 + p0))
    (hq : Rnd q (v2 * t3 + t4)) :
    |q - quintR p0 p1 p2 p3 p4 p5 v| ≤ 205 / 100 * B / 2 ^ 53 ∧ |q| ≤ 101 / 100 * B ∧
      |v2| ≤ 1 / 2 ^ 14 ∧ |t1| ≤ 1 ∧ |t2| ≤ 1 ∧ |t3| ≤ 1 ∧ |t4| ≤ 1 := by
  have hvv : |v * v| ≤ 9 / 512 ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e2, b2⟩ := hv2.abs_le hvv
  obtain ⟨e1, b1⟩ := ht1.abs_le (abs_mul_add_le hv h5 h4)
  obtain ⟨e3, b3⟩ := ht2.abs_le (abs_mul_add_le hv h3 h2)
  obtain ⟨e4, b4⟩ := ht4.abs_le (abs_mul_add_le hv h1 h0)
  have b1' : |t1| ≤ 1 := by linarith only [b1, hB1]
  have b3' : |t2| ≤ 1007 / 1000 * B := by linarith only [b3, hB0]
  have b2' : |v2| ≤ 1 / 2 ^ 14 := b2.trans (by norm_num)
  obtain ⟨e5, b5⟩ := ht3.abs_le (abs_mul_add_le b2' b1' b3')
  have b5' : |t3| ≤ 1 := by linarith only [b5, hB1]
  have b4' : |t4| ≤ 1007 / 1000 * B := by linarith only [b4, hB0]
  obtain ⟨e6, b6⟩ := hq.abs_le (abs_mul_add_le b2' b5' b4')
  refine ⟨?_, by linarith only [b6, hB0], b2', b1', by linarith only [b3', hB1], b5',
    by linarith only [b4', hB1]⟩
  have c1 := fma_close hvv b1' e2 e1 e3
  have d1 := abs_sub_le t3 (v2 * t1 + t2) (v * v * (v * p5 + p4) + (v * p3 + p2))
  have c2 := fma_close hvv b5' e2 (d1.trans (add_le_add e5 c1)) e4
  have d2 := abs_sub_le q (v2 * t3 + t4) (quintR p0 p1 p2 p3 p4 p5 v)
  unfold quintR at d2 ⊢
  linarith only [d2, c2, e6, hB0, hB1]

/-- **The sum.** `s + t = h + e1` exactly; `Y` is `s + t + a + G`, but for `ka` and `κ`, with
`G ≈ v²·Q`: then `h + l` is close to `Y`. -/
theorem lf_sum {B φ κ ka W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : Rnd v2 W) (hqQ : |q - Q| ≤ 205 / 100 * B / 2 ^ 53) (hq : |q| ≤ 101 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : Rnd h st) (he1 : h + e1 = st) (ha : |a| ≤ M / 2 ^ 24)
    (hY : |st + a + G - Y| ≤ ka * M + κ / 2 ^ 53 * W) (hl0 : Rnd l0 (e1 + a)) (hl : Rnd l (v2 * q + l0)) :
    |h + l - Y| ≤ (41 / 10 * B + φ + κ) / 2 ^ 53 * W + (ka + 1 / 2 ^ 75) * M ∧
      |l| ≤ 102 / 100 * B * W + M / 2 ^ 23 ∧ |l0| ≤ M / 2 ^ 23 := by
  rw [Rnd, ← hM] at hh
  have be1 : |e1| ≤ M / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show e1 = -(h - st) by linarith only [he1], abs_neg]; exact hh
  have be : |e1 + a| ≤ M / 2 ^ 24 + M / 2 ^ 52 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha, hM0]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ M / 2 ^ 24 + M / 2 ^ 50 := by linarith only [b0, hM0]
  have dv : |v2 - W| ≤ W / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := hv2; rwa [Rnd, abs_of_nonneg hW0] at this
  have c0 : |v2 * q - W * Q| ≤ (W / 2 ^ 53 + 1 / 2 ^ 200) * (101 / 100 * B) +
      W * (205 / 100 * B / 2 ^ 53) := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have h1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h1
    have m1 := mul_le_mul dv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    linarith only [h1, m1, m2]
  have c1 : |v2 * q| ≤ (W + W / 2 ^ 53 + 1 / 2 ^ 200) * (101 / 100 * B) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    exact mul_le_mul (by linarith only [this, dv]) hq (abs_nonneg _) (by positivity)
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have c2 : |v2 * q + l0| ≤ 1011 / 1000 * (B * W) + (M / 2 ^ 24 + M / 2 ^ 50) + B / 2 ^ 199 := by
    have := abs_add_le (v2 * q) l0
    linarith only [this, c1, b0', hBW, hB0]
  obtain ⟨dl, bl⟩ := hl.abs_le c2
  refine ⟨?_, by linarith only [bl, hBW, hB1, hM0], by linarith only [b0', hM0]⟩
  have e : h + l - Y = (l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)) +
      (st + a + G - Y) := by rw [← he1]; ring
  rw [e]
  have a1 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)))
    (st + a + G - Y)
  have a2 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G)) (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le (l - (v2 * q + l0)) (v2 * q - W * Q)
  linarith only [a1, a2, a3, a4, dl, c0, hG, d0, hY, hBW, hB0, hB1, hM0]

/-- **The width of the test** covers the error and the rounding of `l ∓ e`, for a tail `l` of at most
`2^-21·M` besides the polynomial, and two roundings in `e`. -/
theorem lf_width21 {B φ cE W v2 M h l e w st δ : ℝ} (hB0 : 0 ≤ B) (hφ : 0 ≤ φ)
    (hc : 52 / 10 * B + φ + 1 / 100 ≤ 99 / 100 * cE) (hc1 : cE ≤ 16) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2 ^ 14)
    (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M) (hM1 : M ≤ 2 ^ 11) (hv2 : Rnd v2 W) (hh : Rnd h st)
    (hw : Rnd w (|h| * (1 / 2 ^ 70)))
    (he : |e - (v2 * (cE / 2 ^ 53) + w)| ≤ |v2 * (cE / 2 ^ 53) + w| / 2 ^ 51 + 1 / 2 ^ 198)
    (hδ : δ ≤ (41 / 10 * B + φ) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M)
    (hl : |l| ≤ 102 / 100 * B * W + M / 2 ^ 21) :
    0 ≤ e ∧ e ≤ 1 ∧ δ + (|l| + e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ e ∧
      e ≤ cE * W / 2 ^ 53 * (1 + 1 / 2 ^ 50) + M / 2 ^ 70 * (1 + 1 / 2 ^ 48) := by
  have hcE : 0 ≤ cE := by linarith only [hc, hB0, hφ]
  have hcW : 0 ≤ cE * W := mul_nonneg hcE hW0
  have hcW1 : cE * W ≤ 16 / 2 ^ 14 := by
    have := mul_le_mul hc1 hW1 hW0 (by norm_num); linarith only [this]
  have hh' := abs_le.1 hh
  rw [← hM] at hh'
  have g1 : |h| ≤ M + M / 2 ^ 53 + 1 / 2 ^ 200 := (hh.abs_le hM.ge).2
  have g2 : M - M / 2 ^ 53 - 1 / 2 ^ 200 ≤ |h| := by
    have := abs_sub_abs_le_abs_sub st h
    rw [abs_sub_comm, ← hM] at this
    have h2 : |h - st| ≤ M / 2 ^ 53 + 1 / 2 ^ 200 := by rw [hM]; exact hh
    linarith only [this, h2]
  have w0 := abs_nonneg h
  rw [Rnd, abs_of_nonneg (mul_nonneg w0 (by norm_num) : 0 ≤ |h| * (1 / 2 ^ 70))] at hw
  rw [Rnd, abs_of_nonneg hW0] at hv2
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  obtain ⟨v1, v2'⟩ := abs_le.1 hv2
  have p1 := mul_le_mul_of_nonneg_right (show W - (W / 2 ^ 53 + 1 / 2 ^ 200) ≤ v2 by linarith only [v1])
    (by positivity : 0 ≤ cE / 2 ^ 53)
  have p2 := mul_le_mul_of_nonneg_right (show v2 ≤ W + (W / 2 ^ 53 + 1 / 2 ^ 200) by linarith only [v2'])
    (by positivity : 0 ≤ cE / 2 ^ 53)
  have q1 : cE * W / 2 ^ 53 * (1 - 1 / 2 ^ 53) + M / 2 ^ 70 * (1 - 1 / 2 ^ 50) ≤
      v2 * (cE / 2 ^ 53) + w := by
    linarith only [p1, w1, g2, hM0, hc1]
  have q2 : v2 * (cE / 2 ^ 53) + w ≤ cE * W / 2 ^ 53 * (1 + 1 / 2 ^ 53) + M / 2 ^ 70 * (1 + 1 / 2 ^ 50) := by
    linarith only [p2, w2, g1, hM0, hc1]
  have q0 : 0 ≤ v2 * (cE / 2 ^ 53) + w := le_trans (by linarith only [hcW, hM0]) q1
  rw [abs_of_nonneg q0] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have r1 : cE * W / 2 ^ 53 * (1 - 1 / 2 ^ 50) + M / 2 ^ 70 * (1 - 1 / 2 ^ 48) ≤ e := by
    linarith only [e1, q1, hcW, hM0]
  have r2 : e ≤ cE * W / 2 ^ 53 * (1 + 1 / 2 ^ 50) + M / 2 ^ 70 * (1 + 1 / 2 ^ 48) := by
    linarith only [e2, q2, hcW, hM0]
  have hc' := mul_le_mul_of_nonneg_right hc hW0
  have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
  have hφW : 0 ≤ φ * W := mul_nonneg hφ hW0
  refine ⟨by linarith only [r1, hcW, hM0], by linarith only [r2, hcW1, hM1], ?_, r2⟩
  linarith only [hδ, hl, r1, r2, hc', hM0, hcW, hBW, hW0, hφW]

/-- **The width of the test** covers the error and the rounding of `l ∓ e`. -/
theorem lf_width {B φ cE W v2 M h l e w st δ : ℝ} (hB0 : 0 ≤ B) (hφ : 0 ≤ φ)
    (hc : 52 / 10 * B + φ + 1 / 100 ≤ 99 / 100 * cE) (hc1 : cE ≤ 16) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2 ^ 14)
    (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M) (hM1 : M ≤ 2 ^ 11) (hv2 : Rnd v2 W) (hh : Rnd h st)
    (hw : Rnd w (|h| * (1 / 2 ^ 70))) (he : Rnd e (v2 * (cE / 2 ^ 53) + w))
    (hδ : δ ≤ (41 / 10 * B + φ) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M)
    (hl : |l| ≤ 102 / 100 * B * W + M / 2 ^ 23) :
    0 ≤ e ∧ e ≤ 1 ∧ δ + (|l| + e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ e ∧
      e ≤ cE * W / 2 ^ 53 * (1 + 1 / 2 ^ 50) + M / 2 ^ 70 * (1 + 1 / 2 ^ 48) :=
  lf_width21 hB0 hφ hc hc1 hW0 hW1 hM hM0 hM1 hv2 hh hw
    (he.trans (by linarith only [abs_nonneg (v2 * (cE / 2 ^ 53) + w)])) hδ (hl.trans (by linarith only [hM0]))

end Mathri.Log
