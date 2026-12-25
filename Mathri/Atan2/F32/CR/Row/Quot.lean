/-
The operations of the row kernels with FMA and without (`Mathri.Atan2.Row.ma`, `numF`), and the
quotient `h` (`quot_err`): within `4·2^-53` of `H = (a - c·b)/(c·a + b)`, relatively, with FMA; without
it the rounded `c·b` adds `2^-53·c`, absolutely. `nof fm` is `0` with FMA and `1` without, so that
one analysis serves both.
-/
module

public import Mathri.Atan2.F32.CR.Row.Fn
public import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `0` with FMA, `1` without. -/
def nof (fm : Bool) : ℝ := if fm then 0 else 1

theorem nof_true : nof true = 0 := rfl

theorem nof_01 (fm : Bool) : 0 ≤ nof fm ∧ nof fm ≤ 1 := by cases fm <;> simp [nof]

/-- `η` is negligible. -/
theorem η_neg : η ≤ 1 / 2 ^ 1070 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 1010) : |z| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (2 : ℝ) ^ 1010 = 2 ^ (1010 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- One rounding, with `u` and `η` as numbers. -/
private theorem rn1 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1070 := by
  have := roundAt_err z
  rw [u_val] at this
  linarith only [this, η_neg]

/-- A product and then a sum `s` with it, on reals. -/
private theorem two_real {P p c r : ℝ} (hp : |p - P| ≤ 1 / 2 ^ 53 * |P| + 1 / 2 ^ 1070)
    (hr : |r - (p + c)| ≤ 1 / 2 ^ 53 * |p + c| + 1 / 2 ^ 1070) :
    |r - (P + c)| ≤ 1 / 2 ^ 53 * |P + c| + 1.001 / 2 ^ 53 * |P| + 1 / 2 ^ 1060 := by
  have h1 := abs_sub_le r (p + c) (P + c)
  rw [show p + c - (P + c) = p - P by ring] at h1
  have h2 := abs_sub_abs_le_abs_sub (p + c) (P + c)
  rw [show p + c - (P + c) = p - P by ring] at h2
  have h3 := abs_nonneg P
  have h4 : (1 : ℝ) / 2 ^ 1070 * 3 ≤ 1 / 2 ^ 1060 := by norm_num
  have h5 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  linarith only [h1, h2, h3, h4, h5, hp, hr]

private theorem two_big {P p c : ℝ} (hp : |p - P| ≤ 1 / 2 ^ 53 * |P| + 1 / 2 ^ 1070)
    (h1 : |P| ≤ 2 ^ 1000) (h2 : |P + c| ≤ 2 ^ 1000) : |p + c| ≤ 2 ^ 1010 := by
  have h3 := abs_sub_abs_le_abs_sub (p + c) (P + c)
  rw [show p + c - (P + c) = p - P by ring] at h3
  have h4 : (1 : ℝ) / 2 ^ 1070 ≤ 1 := by norm_num
  have h5 : (2 : ℝ) ^ 1000 * 4 + 1 ≤ 2 ^ 1010 := by norm_num
  linarith only [h1, h2, h3, h4, h5, hp]

/-- **`ma`**: one rounding with FMA, two without. -/
theorem ma_err (fm : Bool) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h1 : |val a * val b| ≤ 2 ^ 1000) (h2 : |val a * val b + val c| ≤ 2 ^ 1000) :
    Fin64 (ma fm a b c) ∧ |val (ma fm a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| + nof fm * (1.001 / 2 ^ 53 * |val a * val b|) + 1 / 2 ^ 1060 := by
  have t : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1060 := by norm_num
  cases fm
  · have fp := mul_fin ha hb (big (h1.trans (by norm_num)))
    have ep := rn1 (val a * val b)
    rw [← mul_val fp] at ep
    have fs := add_fin fp hc (big (two_big ep h1 h2))
    have es := rn1 (val (a * b) + val c)
    rw [← add_val fs] at es
    refine ⟨fs, ?_⟩
    have := two_real ep es
    simpa [nof, ma] using this
  · have hf := fma_fin ha hb hc (big (h2.trans (by norm_num)))
    have e := rn1 (val a * val b + val c)
    rw [← fma_val hf] at e
    refine ⟨hf, ?_⟩
    rw [nof_true, zero_mul, add_zero]
    show |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    linarith only [e, t]

/-- **`ma`** on bounded values. -/
theorem rn_ma (fm : Bool) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : A * B + C ≤ 2 ^ 64) :
    Fin64 (ma fm a b c) ∧ |val (ma fm a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| + nof fm * (1.001 / 2 ^ 53 * |val a * val b|) + 1 / 2 ^ 1060 ∧
      |val (ma fm a b c)| ≤ 2 * (A * B + C) + 1 := by
  have hA0 := (abs_nonneg _).trans hA
  have hC0 := (abs_nonneg _).trans hC
  have h1 : |val a * val b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) hA0
  have h2 : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add h1 hC)
  have hAB0 := (abs_nonneg _).trans h1
  have h64 : (2 : ℝ) ^ 64 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f, e⟩ := ma_err fm ha hb hc (h1.trans (by linarith only [hAB, h64, hC0]))
    (h2.trans (hAB.trans h64))
  refine ⟨f, e, ?_⟩
  obtain ⟨n0, n1⟩ := nof_01 fm
  have h3 := abs_sub_abs_le_abs_sub (val (ma fm a b c)) (val a * val b + val c)
  have h4 := mul_le_of_le_one_left (by positivity : 0 ≤ 1.001 / 2 ^ 53 * |val a * val b|) n1
  have h5 : (1 : ℝ) / 2 ^ 1060 ≤ 1 := by norm_num
  linarith only [h1, h2, h3, h4, h5, e, hAB0, hC0]

/-- `ma` of a product that is exact: one rounding. -/
theorem ma_exact (fm : Bool) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h1 : Fin64 (a * b) ∧ val (a * b) = val a * val b) (h2 : |val a * val b + val c| ≤ 2 ^ 1000) :
    Fin64 (ma fm a b c) ∧ val (ma fm a b c) = Model.roundAt fmt (val a * val b + val c) := by
  cases fm
  · have fs := add_fin h1.1 hc (big (by rw [h1.2]; exact h2.trans (by norm_num)))
    exact ⟨fs, by rw [← h1.2]; exact add_val fs⟩
  · have hf := fma_fin ha hb hc (big (h2.trans (by norm_num)))
    exact ⟨hf, fma_val hf⟩

/-- **The numerator** `a - c·b`. -/
theorem numF_err (fm : Bool) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h1 : |val c * val b| ≤ 2 ^ 1000) (h2 : |val a - val c * val b| ≤ 2 ^ 1000) :
    Fin64 (numF fm a b c) ∧ |val (numF fm a b c) - (val a - val c * val b)| ≤
      1 / 2 ^ 53 * |val a - val c * val b| + nof fm * (1.001 / 2 ^ 53 * |val c * val b|) + 1 / 2 ^ 1060 ∧
      (val c = 0 → val (numF fm a b c) = val a) := by
  have t : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1060 := by norm_num
  have e1 : val (-c) * val b + val a = val a - val c * val b := by rw [val_neg hc]; ring
  cases fm
  · have fp := mul_fin hc hb (big (h1.trans (by norm_num)))
    have vp := mul_val fp
    have ep := rn1 (val c * val b)
    rw [← vp] at ep
    have ep' : |-val (c * b) - -(val c * val b)| ≤ 1 / 2 ^ 53 * |-(val c * val b)| + 1 / 2 ^ 1070 := by
      rwa [← neg_sub', abs_neg, abs_neg]
    have hb2 := two_big ep' (by rwa [abs_neg]) (c := val a) (by
      rwa [show -(val c * val b) + val a = val a - val c * val b by ring])
    rw [show -val (c * b) + val a = val a - val (c * b) by ring] at hb2
    have fs := sub_fin ha fp (big hb2)
    have es := rn1 (val a - val (c * b))
    have vs := sub_val fs
    rw [← vs] at es
    have := two_real (c := val a) (r := val (a - c * b)) ep' (by
      rwa [show -val (c * b) + val a = val a - val (c * b) by ring])
    rw [abs_neg, show -(val c * val b) + val a = val a - val c * val b by ring] at this
    refine ⟨fs, by simpa [nof, numF] using this, fun h0 => ?_⟩
    show val (a - c * b) = val a
    rw [vs, vp, h0, zero_mul, roundAt_of_onGrid onGrid_zero, sub_zero, roundAt_of_onGrid (onGrid_val ha)]
  · have hf := fma_fin (neg_fin hc) hb ha (big (by rw [e1]; exact h2.trans (by norm_num)))
    have vf := fma_val hf
    have e := rn1 (val (-c) * val b + val a)
    rw [← vf, e1] at e
    refine ⟨hf, ?_, fun h0 => ?_⟩
    · rw [nof_true, zero_mul, add_zero]
      show |val (ExecFloat.Binary.fma (-c) b a) - _| ≤ _
      linarith only [e, t]
    · show val (ExecFloat.Binary.fma (-c) b a) = val a
      rw [vf, e1, h0, zero_mul, sub_zero, roundAt_of_onGrid (onGrid_val ha)]

/-- A quotient `n/d` of approximations of `N` and `D`; `δ` bounds what the rounded products add. -/
private theorem div_real {N D n d δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx0 : 0 ≤ x)
    (hD : 1 / 2 ^ 600 ≤ D)
    (hn : |n - N| ≤ 1 / 2 ^ 53 * |N| + δ * (1.001 / 2 ^ 53 * (x * D)) + 1 / 2 ^ 1060)
    (hd : |d - D| ≤ 1 / 2 ^ 53 * D + δ * (1.001 / 2 ^ 53 * D) + 1 / 2 ^ 1060) :
    D / 2 ≤ d ∧ |n / d - N / D| ≤ (2.5 + 1.1 * δ) / 2 ^ 53 * |N / D| + 1.01 * δ / 2 ^ 53 * x +
      1 / 2 ^ 455 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hη2 : 1 / 2 ^ 1060 ≤ 1 / 2 ^ 460 * D :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hD (by positivity))
  have hδD : 0 ≤ δ * D := mul_nonneg hδ0 hD0.le
  have hδD1 : δ * D ≤ D := mul_le_of_le_one_left hD0.le hδ1
  have hd' : |d - D| ≤ (1.0001 + 1.001 * δ) / 2 ^ 53 * D := by
    refine hd.trans ?_
    have : (1 : ℝ) / 2 ^ 460 * D ≤ 0.0001 / 2 ^ 53 * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
    linarith only [this, hη2]
  have hd1 : (1 - 2.0011 / 2 ^ 53) * D ≤ d := by linarith only [(abs_le.1 hd').1, hδD1]
  have hd2 : D / 2 ≤ d := by linarith only [hd1, hD0]
  refine ⟨hd2, ?_⟩
  have hd0 : 0 < d := by linarith only [hd2, hD0]
  have e : n / d - N / D = ((n - N) - N / D * (d - D)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  set r := |N / D| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have hN : |N| = r * D := by rw [hr, abs_div, abs_of_pos hD0]; field_simp
  have h1 : |n - N - N / D * (d - D)| ≤ (1 / 2 ^ 53 * (r * D) + δ * (1.001 / 2 ^ 53 * (x * D)) +
      1 / 2 ^ 460 * D) + r * ((1.0001 + 1.001 * δ) / 2 ^ 53 * D) := by
    refine (abs_sub _ _).trans (add_le_add (hn.trans ?_) ?_)
    · rw [hN]; linarith only [hη2]
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd' hr0
  refine h1.trans ?_
  have hrD : 0 ≤ r * D := mul_nonneg hr0 hD0.le
  have hrδ : 0 ≤ δ * (r * D) := mul_nonneg hδ0 hrD
  have hrδ1 : δ * (r * D) ≤ r * D := mul_le_of_le_one_left hrD hδ1
  have hxδ : 0 ≤ δ * (x * D) := mul_nonneg hδ0 (mul_nonneg hx0 hD0.le)
  have h2 := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ (2.5 + 1.1 * δ) / 2 ^ 53 * r)
  have h4 := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 1.01 * δ / 2 ^ 53 * x)
  have h3 : (1 : ℝ) / 2 ^ 460 * D ≤ 1 / 2 ^ 455 * d := by
    have := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 455)
    refine le_trans ?_ this
    linarith only [hD0]
  rw [add_mul, add_mul]
  linarith only [h2, h3, h4, hrD, hrδ, hrδ1, hxδ]

/-- **The quotient `h`**, within `4·2^-53` of `H` with FMA; within `2^-53` in the row of the centre
`0`. -/
theorem quot_err (fm : Bool) {a b c : Binary64} {H : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : 0 ≤ val a) (hab : val a ≤ val b) (hb0 : 1 / 2 ^ 600 ≤ val b) (hb1 : val b ≤ 2 ^ 600)
    (hc0 : 0 ≤ val c) (hc1 : val c ≤ 1)
    (eH : H = (val a - val c * val b) / (val c * val a + val b)) :
    Fin64 (quotF a b c fm) ∧ |val (quotF a b c fm) - H| ≤
      (4 + 1.2 * nof fm) / 2 ^ 53 * |H| + 1.1 * nof fm / 2 ^ 53 * val c + 1 / 2 ^ 450 ∧
      (val c = 0 → |val (quotF a b c fm) - H| ≤ 1 / 2 ^ 53 * |H| + 1 / 2 ^ 450) := by
  obtain ⟨n0, n1⟩ := nof_01 fm
  have hbp : 0 < val b := lt_of_lt_of_le (by positivity) hb0
  have hcb0 := mul_nonneg hc0 hbp.le
  have hcb1 := mul_le_of_le_one_left hbp.le hc1
  have hca0 := mul_nonneg hc0 ha0
  have hca1 := mul_le_of_le_one_left ha0 hc1
  have bg : (2 : ℝ) ^ 600 * 2 ≤ 2 ^ 1000 := by norm_num
  have bg0 : (0 : ℝ) < 2 ^ 600 := by positivity
  have hN : |val a - val c * val b| ≤ val b := by
    rw [abs_le]; constructor <;> linarith only [hcb0, hcb1, ha0, hab]
  have hD : |val c * val a + val b| ≤ 2 * val b := by
    rw [abs_le]; constructor <;> linarith only [hca0, hca1, hab, hbp]
  obtain ⟨f1, r1, z1⟩ := numF_err fm fa fb fc (by rw [abs_of_nonneg hcb0]; linarith only [hcb1, hb1, bg, bg0])
    (by linarith only [hN, hb1, bg, bg0])
  obtain ⟨f2, r2⟩ := ma_err fm fc fa fb
    (by rw [abs_of_nonneg hca0]; linarith only [hca1, hab, hb1, bg, bg0])
    (by linarith only [hD, hb1, bg])
  have hDp : 1 / 2 ^ 600 ≤ val c * val a + val b := by linarith only [hca0, hb0]
  have hDp0 : 0 < val c * val a + val b := lt_of_lt_of_le (by positivity) hDp
  rw [abs_of_nonneg hcb0] at r1
  rw [abs_of_pos hDp0, abs_of_nonneg hca0] at r2
  obtain ⟨d0, r3⟩ := div_real n0 n1 hc0 hDp (r1.trans (by
      have : val c * val b ≤ val c * (val c * val a + val b) :=
        mul_le_mul_of_nonneg_left (by linarith only [hca0]) hc0
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this
        (by norm_num : (0 : ℝ) ≤ 1.001 / 2 ^ 53)) n0
      linarith only [this]))
    (r2.trans (by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [hbp] : val c * val a ≤ val c * val a + val b)
        (by norm_num : (0 : ℝ) ≤ 1.001 / 2 ^ 53)) n0
      linarith only [this]))
  have z2 : val c = 0 → val (ma fm c a b) = val b := fun h0 => by
    have := (ma_exact fm fc fa fb (by
      have f := mul_fin fc fa (big (by rw [h0, zero_mul, abs_zero]; positivity))
      exact ⟨f, by rw [mul_val f, h0, zero_mul, roundAt_of_onGrid onGrid_zero]⟩)
      (by linarith only [hD, hb1, bg])).2
    rw [this, h0, zero_mul, zero_add, roundAt_of_onGrid (onGrid_val fb)]
  unfold quotF
  generalize numF fm a b c = n at *
  generalize ma fm c a b = d at *
  rw [← eH] at r3
  have hdp : 0 < val d := by linarith only [d0, hDp0]
  have hQ1 : |H| ≤ 1 := by
    rw [eH, abs_div, abs_of_pos hDp0, div_le_one hDp0]; linarith only [hN, hca0]
  have h460 : (1 : ℝ) / 2 ^ 455 ≤ 1 / 4 := by norm_num
  have hQ0 := abs_nonneg H
  have m1 : nof fm * |H| ≤ |H| := mul_le_of_le_one_left hQ0 n1
  have m0 : 0 ≤ nof fm * |H| := mul_nonneg n0 hQ0
  have m2 : nof fm * val c ≤ 1 := (mul_le_of_le_one_left hc0 n1).trans hc1
  have m3 : 0 ≤ nof fm * val c := mul_nonneg n0 hc0
  have hq2 : |val n / val d| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val n / val d) H
    linarith only [this, r3, hQ1, h460, m1, m2, hQ0]
  have f3 := div_fin f1 f2 hdp.ne' (big (hq2.trans (by norm_num)))
  have r4 := rn1 (val n / val d)
  rw [← div_val f2 f3] at r4
  have h1 : (1 : ℝ) / 2 ^ 455 * 2 + 1 / 2 ^ 1070 ≤ 1 / 2 ^ 450 := by norm_num
  refine ⟨f3, ?_, fun hc => ?_⟩
  · have t := abs_sub_le (val (n / d)) (val n / val d) H
    have t2 := abs_sub_abs_le_abs_sub (val n / val d) H
    linarith only [t, t2, r3, r4, h1, hQ0, m0, m1, m2, m3]
  · rw [hc, zero_mul, zero_mul, sub_zero, zero_add] at eH
    rw [z1 hc, z2 hc, ← eH] at r4
    have h0 : (0 : ℝ) < 1 / 2 ^ 455 := by positivity
    linarith only [r4, h1, h0]

/-- `g·h` is `±h`, exactly. -/
theorem sign_mul {g h : Binary64} (fg : Fin64 g) (fh : Fin64 h) (hg : |val g| = 1)
    (hh : |val h| ≤ 1) : Fin64 (g * h) ∧ val (g * h) = val g * val h := by
  have hb : |val g * val h| ≤ 2 ^ 64 := by
    rw [abs_mul, hg, one_mul]; exact hh.trans (by norm_num)
  obtain ⟨f, v⟩ := mul_ok fg fh hb
  refine ⟨f, ?_⟩
  rw [v]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hg with h1 | h1 <;> rw [h1]
  · rw [one_mul]; exact roundAt_of_onGrid (onGrid_val fh)
  · rw [neg_one_mul]; exact roundAt_of_onGrid (onGrid_neg (onGrid_val fh))

end Mathri.Atan2.Row
