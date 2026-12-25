/-
`cot x`, `1/sin x` and `1/cos x` for `0 < x ≤ 2^-12`: the enclosures behind the path of the binary32
programs there, relative to `r = 1/x`:

    1/x - x/3 - x³/8 ≤ cot x ≤ 1/x - x/3
    1/x + x/6 ≤ 1/sin x ≤ 1/x + x/6 + x³/8
    1 < 1/cos x < 1 + 2^-24
-/
module

public import Mathri.Real.SinTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

@[expose] public section

namespace Mathri.Special.Cot

/-- `x - x³/6 ≤ sin x ≤ x - x³/6 + x⁵/120`. -/
private theorem sin_encl {x : ℝ} (h0 : 0 < x) :
    x - x ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 := Mathri.Real.abs_sin_sub_self_le x
  have h2 := Mathri.Real.abs_sin_sub_taylor_le x 4
  have e : ∑ i ∈ Finset.range (4 + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
      x - x ^ 3 / 6 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
    ring
  rw [e, abs_of_pos h0] at h2
  rw [abs_of_pos h0] at h1
  have f5 : (((4 + 1).factorial : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [f5] at h2
  constructor
  · linarith only [(abs_le.1 h1).1]
  · linarith only [(abs_le.1 h2).2]

private theorem sin_pos' {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [h1, Real.two_le_pi])

theorem cot_small {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) :
    1 / x - x / 3 - x ^ 3 / 8 ≤ Real.cot x ∧ Real.cot x ≤ 1 / x - x / 3 := by
  have hs := sin_pos' h0 h1
  obtain ⟨s1, s2⟩ := sin_encl h0
  have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have c2 := (abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_pos h0]; linarith only [h1]))).2
  rw [abs_of_pos h0] at c2
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith only [h0, h1]
  have p4 : 0 < x ^ 4 := by positivity
  have hA0 : 0 ≤ 1 - x ^ 2 / 3 - x ^ 4 / 8 := by nlinarith only [hx2, sq_nonneg x]
  have hB0 : 0 ≤ 1 - x ^ 2 / 3 := by linarith only [hx2]
  rw [Real.cot_eq_cos_div_sin]
  constructor
  · rw [le_div_iff₀ hs]
    have e : 1 / x - x / 3 - x ^ 3 / 8 = (1 - x ^ 2 / 3 - x ^ 4 / 8) / x := by field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ h0]
    have h2 := mul_le_mul_of_nonneg_left s2 hA0
    have h3 := mul_le_mul_of_nonneg_right c1 h0.le
    have e2 : (1 - x ^ 2 / 3 - x ^ 4 / 8) * (x - x ^ 3 / 6 + x ^ 5 / 120) =
        (1 - x ^ 2 / 2) * x - x * x ^ 4 * (11 / 180 - x ^ 2 * (13 / 720) + x ^ 4 / 960) := by ring
    have h4 : 0 ≤ x * x ^ 4 * (11 / 180 - x ^ 2 * (13 / 720) + x ^ 4 / 960) :=
      mul_nonneg (by positivity) (by linarith only [hx2, p4])
    linarith only [h2, h3, e2, h4]
  · rw [div_le_iff₀ hs]
    have e : 1 / x - x / 3 = (1 - x ^ 2 / 3) / x := by field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ h0]
    have h2 := mul_le_mul_of_nonneg_left s1 hB0
    have h3 := mul_le_mul_of_nonneg_right c2 h0.le
    have e2 : (1 - x ^ 2 / 3) * (x - x ^ 3 / 6) = (1 - x ^ 2 / 2) * x + x ^ 4 * x / 18 := by ring
    have h4 : 0 < x ^ 4 * x := by positivity
    linarith only [h2, h3, e2, h4]

theorem csc_small {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) :
    1 / x + x / 6 ≤ 1 / Real.sin x ∧ 1 / Real.sin x ≤ 1 / x + x / 6 + x ^ 3 / 8 := by
  have hs := sin_pos' h0 h1
  obtain ⟨s1, s2⟩ := sin_encl h0
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith only [h0, h1]
  have p4 : 0 < x ^ 4 := by positivity
  constructor
  · rw [le_div_iff₀ hs]
    have e : 1 / x + x / 6 = (1 + x ^ 2 / 6) / x := by field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ h0, one_mul]
    have h2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 1 + x ^ 2 / 6 by positivity)
    have e2 : (1 + x ^ 2 / 6) * (x - x ^ 3 / 6 + x ^ 5 / 120) =
        x - x * x ^ 4 * (7 / 360 - x ^ 2 / 720) := by ring
    have h4 : 0 ≤ x * x ^ 4 * (7 / 360 - x ^ 2 / 720) :=
      mul_nonneg (by positivity) (by linarith only [hx2])
    linarith only [h2, e2, h4]
  · rw [div_le_iff₀ hs]
    have e : 1 / x + x / 6 + x ^ 3 / 8 = (1 + x ^ 2 / 6 + x ^ 4 / 8) / x := by field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ h0, one_mul]
    have h2 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 1 + x ^ 2 / 6 + x ^ 4 / 8 by positivity)
    have e2 : (1 + x ^ 2 / 6 + x ^ 4 / 8) * (x - x ^ 3 / 6) =
        x + x * x ^ 4 * (7 / 72 - x ^ 2 / 48) := by ring
    have h4 : 0 ≤ x * x ^ 4 * (7 / 72 - x ^ 2 / 48) :=
      mul_nonneg (by positivity) (by linarith only [hx2])
    linarith only [h2, e2, h4]

theorem sec_small {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) :
    1 < 1 / Real.cos x ∧ 1 / Real.cos x < 1 + 1 / 2 ^ 24 := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ 1 / 2 ^ 24 := by nlinarith only [h0, h1]
  have hc : 0 < Real.cos x := by linarith only [c1, hx2]
  have c2 := (abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_pos h0]; linarith only [h1]))).2
  rw [abs_of_pos h0] at c2
  have p2 : 0 < x ^ 2 := by positivity
  have p4 : x ^ 4 ≤ x ^ 2 := by nlinarith only [p2, hx2]
  constructor
  · rw [lt_div_iff₀ hc]; linarith only [c2, p2, p4]
  · rw [div_lt_iff₀ hc]; nlinarith only [c1, hx2]

/-! ## The binary64 values on reals

`r` is `1/x` rounded; `t` is the correction `x·w ± r·2^-50` with `w` near `1/3` or `1/6`. -/

/-- The corrections: `t` is within `2^-51·x + 2^-100·R + 5e` of `x·q + 2^-50·r`, for `w` within
`2^-53` of `q ≤ 1/3`. -/
private theorem corr {x w q r a b t e R : ℝ} (h0 : 0 < x) (hR0 : 0 < R) (he0 : 0 ≤ e)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 3) (hw : |w - q| ≤ 1 / 2 ^ 53) (hr : |r| ≤ 2 * R)
    (ha : |a - x * w| ≤ 1 / 2 ^ 53 * |x * w| + e) (hb : |b - r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 53 * |r * (1 / 2 ^ 50)| + e)
    (ht : |t - (a + b)| ≤ 1 / 2 ^ 53 * |a + b| + e) :
    |t - (x * q + r * (1 / 2 ^ 50))| ≤ 1 / 2 ^ 51 * x + 1 / 2 ^ 100 * R + 5 * e := by
  have hxw : |x * w - x * q| ≤ 1 / 2 ^ 53 * x := by
    rw [← mul_sub, abs_mul, abs_of_pos h0]
    linarith only [mul_le_mul_of_nonneg_left hw h0.le]
  have hxq : |x * q| ≤ x / 3 := by
    rw [abs_of_nonneg (mul_nonneg h0.le hq0)]
    linarith only [mul_le_mul_of_nonneg_left hq h0.le]
  have hxw2 : |x * w| ≤ x / 2 := by
    have := abs_sub_abs_le_abs_sub (x * w) (x * q)
    linarith only [this, hxw, hxq, h0]
  have hrs : |r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 49 * R := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 50)]
    linarith only [hr]
  have h1 : |(a + b) - (x * q + r * (1 / 2 ^ 50))| ≤
      1 / 2 ^ 52 * x + 1 / 2 ^ 102 * R + 2 * e := by
    have := abs_add_le (a - x * w) (x * w - x * q)
    have h2 := abs_add_le ((a - x * w) + (x * w - x * q)) (b - r * (1 / 2 ^ 50))
    rw [show a - x * w + (x * w - x * q) + (b - r * (1 / 2 ^ 50)) =
      (a + b) - (x * q + r * (1 / 2 ^ 50)) by ring] at h2
    linarith only [this, h2, ha, hb, hxw, hxw2, h0, hrs]
  have h3 : |a + b| ≤ x / 2 + 1 / 2 ^ 48 * R + 2 * e := by
    have := abs_sub_abs_le_abs_sub (a + b) (x * q + r * (1 / 2 ^ 50))
    have h4 := abs_add_le (x * q) (r * (1 / 2 ^ 50))
    linarith only [this, h4, h1, hxq, hrs, h0, hR0]
  have := abs_add_le (t - (a + b)) ((a + b) - (x * q + r * (1 / 2 ^ 50)))
  rw [show t - (a + b) + ((a + b) - (x * q + r * (1 / 2 ^ 50))) =
    t - (x * q + r * (1 / 2 ^ 50)) by ring] at this
  linarith only [this, ht, h1, h3, h0, he0, hR0]

private theorem scale {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) :
    4096 ≤ 1 / x ∧ x ≤ 1 / 2 ^ 24 * (1 / x) ∧ x ^ 3 ≤ 1 / 2 ^ 48 * (1 / x) := by
  have hRb : 4096 ≤ 1 / x := by rw [le_div_iff₀ h0]; linarith only [h1]
  refine ⟨hRb, by linarith only [h1, hRb], ?_⟩
  have : x ^ 3 ≤ (1 / 4096) ^ 3 := pow_le_pow_left₀ h0.le h1 3
  have e : ((1 : ℝ) / 4096) ^ 3 = 1 / 2 ^ 48 * 4096 := by norm_num
  linarith only [this, e, hRb]

/-- The program's `y = r - (x·w + r·2^-50)`, each operation within `2^-53` relatively, lies in
`[cot x·(1 - 2^-49), cot x)`. -/
theorem cot_small_real {x w r a b t y e : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 150)
    (hw : |w - 1 / 3| ≤ 1 / 2 ^ 53) (hr : |r - 1 / x| ≤ 1 / 2 ^ 53 * (1 / x) + e)
    (ha : |a - x * w| ≤ 1 / 2 ^ 53 * |x * w| + e) (hb : |b - r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 53 * |r * (1 / 2 ^ 50)| + e)
    (ht : |t - (a + b)| ≤ 1 / 2 ^ 53 * |a + b| + e) (hy : |y - (r - t)| ≤ 1 / 2 ^ 53 * |r - t| + e) :
    0 < Real.cot x ∧ 0 < y ∧ y < Real.cot x ∧
      Real.cot x - 1 / 2 ^ 49 * Real.cot x ≤ y := by
  obtain ⟨c1, c2⟩ := cot_small h0 h1
  obtain ⟨hRb, hx1, hx3⟩ := scale h0 h1
  set R := 1 / x with hR
  have hR0 : 0 < R := by linarith only [hRb]
  have heR : e ≤ 1 / 2 ^ 150 * R := by linarith only [he, hRb]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hr2 : |r| ≤ 2 * R := abs_le.2 ⟨by linarith only [r1, heR, hR0], by linarith only [r2, heR, hR0]⟩
  obtain ⟨t1, t2⟩ := abs_le.1 (corr h0 hR0 he0 (by norm_num) le_rfl hw hr2 ha hb ht)
  have hrt : |r - t| ≤ (1 + 1 / 2 ^ 20) * R := abs_le.2
    ⟨by linarith only [r1, r2, t1, t2, heR, hR0, hx1, h0],
      by linarith only [r1, r2, t1, t2, heR, hR0, hx1, h0]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  have hc : 0 < Real.cot x := by linarith only [c1, hx1, hx3, hR0]
  refine ⟨hc, by linarith only [y1, r1, r2, t1, t2, heR, hR0, hx1, h0, hrt], ?_, ?_⟩
  · linarith only [y2, r1, r2, t1, t2, heR, hR0, hx1, h0, hrt, c1, hx3]
  · linarith only [y1, r1, r2, t1, t2, heR, hR0, hx1, h0, hrt, c2]

/-- The program's `y = r + (x·w + r·2^-50)`, each operation within `2^-53` relatively, lies in
`(csc x, csc x·(1 + 2^-49)]`. -/
theorem csc_small_real {x w r a b t y e : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4096) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 150)
    (hw : |w - 1 / 6| ≤ 1 / 2 ^ 53) (hr : |r - 1 / x| ≤ 1 / 2 ^ 53 * (1 / x) + e)
    (ha : |a - x * w| ≤ 1 / 2 ^ 53 * |x * w| + e) (hb : |b - r * (1 / 2 ^ 50)| ≤ 1 / 2 ^ 53 * |r * (1 / 2 ^ 50)| + e)
    (ht : |t - (a + b)| ≤ 1 / 2 ^ 53 * |a + b| + e) (hy : |y - (r + t)| ≤ 1 / 2 ^ 53 * |r + t| + e) :
    0 < 1 / Real.sin x ∧ 1 / Real.sin x < y ∧
      y ≤ 1 / Real.sin x + 1 / 2 ^ 49 * (1 / Real.sin x) := by
  obtain ⟨c1, c2⟩ := csc_small h0 h1
  obtain ⟨hRb, hx1, hx3⟩ := scale h0 h1
  set R := 1 / x with hR
  have hR0 : 0 < R := by linarith only [hRb]
  have heR : e ≤ 1 / 2 ^ 150 * R := by linarith only [he, hRb]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hr2 : |r| ≤ 2 * R := abs_le.2 ⟨by linarith only [r1, heR, hR0], by linarith only [r2, heR, hR0]⟩
  obtain ⟨t1, t2⟩ := abs_le.1 (corr h0 hR0 he0 (by norm_num) (by norm_num) hw hr2 ha hb ht)
  have hrt : |r + t| ≤ (1 + 1 / 2 ^ 20) * R := abs_le.2
    ⟨by linarith only [r1, r2, t1, t2, heR, hR0, hx1, h0],
      by linarith only [r1, r2, t1, t2, heR, hR0, hx1, h0]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  refine ⟨by linarith only [c1, hR0, h0], ?_, ?_⟩
  · linarith only [y1, r1, r2, t1, t2, heR, hR0, hx1, h0, hrt, c2, hx3]
  · linarith only [y2, r1, r2, t1, t2, heR, hR0, hx1, h0, hrt, c1]

end Mathri.Special.Cot
