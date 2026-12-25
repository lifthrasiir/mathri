/-
The half-angle kernel of the table-free `asinh`, `acosh` and `atanh`, on real numbers, for either format:

    F = k·λ/2·log 2 + λ·artanh s
    t = s·s,  m = (λs)·t,  i = fma(m, Q(t), λs),  y = fma(k, c, i)        c ≈ λ/2·log 2

`λ = 1` for `atanh`, `2` for `asinh` and `acosh`. `F` is `λ/2·log(2^k·z)` with `s = (z - 1)/(z + 1)`: no
table, one division, and near `0`, where `k = 0`, an `s` of small relative error, so that the result has one.

`Rel u r x` is a rounding: `|r - x| ≤ u·|x|`. The two formats differ in `u` and in the polynomial alone.

* `half_inner`: `i` is within `(ε + 1.32u)·λ|s|` of `λ·artanh s`, `ε` the relative error of the polynomial;
* `half_atanh`: `atanh`'s result, `4u`;
* `half_zero`, `half_big`: `asinh`'s and `acosh`'s for `k = 0` and `k ≥ 1`, `8u`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Asinh

/-- `r` is `x` up to a relative error `u`. -/
abbrev Rel (u r x : ℝ) : Prop := |r - x| ≤ u * |x|

theorem Rel.abs_le {u r x : ℝ} (h : Rel u r x) : |r| ≤ (1 + u) * |x| := by
  have := abs_sub_abs_le_abs_sub r x
  linarith only [this, h]

/-- `artanh` is `C`-Lipschitz on `[-m, m]`, for `C·(1 - m²) ≥ 1`. -/
theorem artanh_lip' {m C a b : ℝ} (hm : m < 1) (hC : 1 ≤ C * (1 - m * m)) (ha : |a| ≤ m) (hb : |b| ≤ m) :
    |Real.artanh a - Real.artanh b| ≤ C * |a - b| := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans ha
  have hmm : m * m < 1 := by
    have := mul_le_mul_of_nonneg_left hm.le hm0; linarith only [this, hm]
  have e : ∀ x ∈ Set.Icc (-m) m,
      Real.artanh x = 1 / 2 * (Real.log (1 + x) - Real.log (1 - x)) := by
    intro x hx
    rw [Real.artanh_eq_half_log ⟨by linarith only [hx.1, hm], by linarith only [hx.2, hm]⟩,
      Real.log_div (by linarith only [hx.1, hm]) (by linarith only [hx.2, hm])]
  have hd : ∀ x ∈ Set.Icc (-m) m,
      HasDerivWithinAt (fun x => 1 / 2 * (Real.log (1 + x) - Real.log (1 - x)))
        (1 / 2 * (1 / (1 + x) - -1 / (1 - x))) (Set.Icc (-m) m) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    exact (((h1.log (by linarith only [hx.1, hm])).sub (h2.log (by linarith only [hx.2, hm]))).const_mul
      (1 / 2)).hasDerivWithinAt
  have hb' : ∀ x ∈ Set.Icc (-m) m,
      ‖1 / 2 * (1 / (1 + x) - -1 / (1 - x))‖ ≤ C := by
    intro x hx
    have p1 : 0 < 1 + x := by linarith only [hx.1, hm]
    have p2 : 0 < 1 - x := by linarith only [hx.2, hm]
    have hx2 : x * x ≤ m * m := by
      rw [← abs_mul_abs_self]
      exact mul_le_mul (abs_le.2 hx) (abs_le.2 hx) (abs_nonneg _) hm0
    have h3 : 1 / 2 * (1 / (1 + x) - -1 / (1 - x)) = 1 / (1 - x * x) := by
      have h4 : 1 - x * x ≠ 0 := by linarith only [hx2, hmm]
      rw [div_sub_div _ _ p1.ne' p2.ne', ← mul_div_assoc,
        div_eq_div_iff (mul_pos p1 p2).ne' h4]
      ring
    rw [h3, Real.norm_eq_abs, abs_of_pos (by apply div_pos one_pos; linarith only [hx2, hmm]),
      div_le_iff₀ (by linarith only [hx2, hmm])]
    have hC0 : 0 ≤ C := by
      by_contra hc; push Not at hc
      have := mul_neg_of_neg_of_pos hc (show 0 < 1 - m * m by linarith only [hmm])
      linarith only [this, hC]
    have := mul_le_mul_of_nonneg_left hx2 hC0
    linarith only [this, hC]
  have := (convex_Icc (-m) m).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb'
    (abs_le.1 hb) (abs_le.1 ha)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [e a (abs_le.1 ha), e b (abs_le.1 hb)]
  exact this

/-- `artanh` is `1.09`-Lipschitz on `[-0.28, 0.28]`. -/
theorem artanh_lip {a b : ℝ} (ha : |a| ≤ 28 / 100) (hb : |b| ≤ 28 / 100) :
    |Real.artanh a - Real.artanh b| ≤ 109 / 100 * |a - b| :=
  artanh_lip' (by norm_num) (by norm_num) ha hb

theorem artanh_abs_le {a : ℝ} (ha : |a| ≤ 28 / 100) : |Real.artanh a| ≤ 109 / 100 * |a| := by
  have := artanh_lip ha (b := 0) (by norm_num)
  rwa [Real.artanh_zero, sub_zero, sub_zero] at this

/-- `artanh s ≥ s` for `0 ≤ s`. -/
theorem le_artanh {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : s ≤ Real.artanh s := by
  rw [Real.artanh_eq_half_log ⟨by linarith only [h0], h1.le⟩]
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := s) (by rw [abs_of_nonneg h0]; exact h1)
  have h2 := sum_le_hasSum (Finset.range 1) (fun k _ => by positivity) h
  rw [Finset.sum_range_one] at h2
  rw [Real.log_div (by linarith only [h0]) (by linarith only [h1])]
  norm_num at h2
  linarith only [h2]

/-- **The inner part**: `i = fma(m, q, λs)`, `m = (λs)·t`, `t = s·s`, is within `(ε + 1.32u)·λ|s|` of
`λ·artanh s`, for a `q` within `3u` of a `p` with `s + s³·p` within `ε·|s|` of `artanh s`. -/
theorem half_inner {u ε L s t m q p i : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hL : 0 ≤ L)
    (hs : |s| ≤ 2735 / 10000) (ht : Rel u t (s * s)) (hm : Rel u m (L * s * t))
    (hq : |q - p| ≤ 3 * u) (hq1 : |q| ≤ 36 / 100) (hp : |s + s * (s * s) * p - Real.artanh s| ≤ ε * |s|)
    (hi : Rel u i (m * q + L * s)) : |i - L * Real.artanh s| ≤ (ε + 132 / 100 * u) * (L * |s|) := by
  set S := |s| with hS
  have hS0 : 0 ≤ S := abs_nonneg s
  have hss : |s * s| = S * S := by rw [abs_mul]
  have hSS : S * S ≤ 2735 / 10000 * (2735 / 10000) := mul_le_mul hs hs hS0 (by norm_num)
  have hSS0 : 0 ≤ S * S := mul_nonneg hS0 hS0
  have huu : u * u ≤ u / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_left hu1 hu0; linarith only [this]
  have hLS : 0 ≤ L * S := mul_nonneg hL hS0
  have aLs : |L * s| = L * S := by rw [abs_mul, abs_of_nonneg hL]
  -- `m` against `λ·s³`
  rw [Rel, hss] at ht
  have bt : |t| ≤ (1 + u) * (S * S) := by
    have := Rel.abs_le (u := u) (r := t) (x := s * s) (by rw [Rel, hss]; exact ht); rwa [hss] at this
  have em : |m - L * s * (s * s)| ≤ 201 / 100 * u * (L * S * (S * S)) := by
    have e : m - L * s * (s * s) = (m - L * s * t) + L * s * (t - s * s) := by ring
    have h1 := abs_add_le (m - L * s * t) (L * s * (t - s * s))
    rw [← e, abs_mul (L * s), aLs] at h1
    rw [Rel, abs_mul, aLs] at hm
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bt hLS) hu0
    have h3 := mul_le_mul_of_nonneg_left ht hLS
    have h4 := mul_nonneg hLS hSS0
    have h5 := mul_le_mul_of_nonneg_right huu h4
    have h6 := mul_nonneg hu0 h4
    linarith only [h1, hm, h2, h3, h5, h6]
  -- `m·q` against `λ·s³·p`
  have e1 : |m * q - L * s * (s * s) * p| ≤ 38 / 10 * u * (L * S * (S * S)) := by
    have e : m * q - L * s * (s * s) * p = (m - L * s * (s * s)) * q + L * s * (s * s) * (q - p) := by ring
    rw [e]
    have h1 := abs_add_le ((m - L * s * (s * s)) * q) (L * s * (s * s) * (q - p))
    rw [abs_mul, abs_mul (L * s * (s * s)), abs_mul (L * s), aLs, hss] at h1
    have h4 := mul_nonneg hLS hSS0
    have h2 := mul_le_mul em hq1 (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hq h4
    have h6 := mul_nonneg hu0 h4
    linarith only [h1, h2, h3, h6]
  have bmq : |m * q| ≤ 27 / 1000 * (L * S) := by
    have h1 := abs_sub_abs_le_abs_sub m (L * s * (s * s))
    rw [abs_mul (L * s), aLs, hss] at h1
    have h4 := mul_nonneg hLS hSS0
    have h5 := mul_le_mul_of_nonneg_right hu1 h4
    have h2 : |m| ≤ 1001 / 1000 * (L * S * (S * S)) := by linarith only [h1, em, h5, h4]
    rw [abs_mul]
    have h3 := mul_le_mul h2 hq1 (abs_nonneg _) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hSS hLS
    linarith only [h3, h6, hLS]
  have bi : |m * q + L * s| ≤ 1027 / 1000 * (L * S) := by
    have := abs_add_le (m * q) (L * s); rw [aLs] at this; linarith only [this, bmq]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left bi hu0)
  have hp' : |L * (s + s * (s * s) * p - Real.artanh s)| ≤ L * (ε * S) := by
    rw [abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left hp hL
  have e : i - L * Real.artanh s = (i - (m * q + L * s)) + (m * q - L * s * (s * s) * p) +
      L * (s + s * (s * s) * p - Real.artanh s) := by ring
  rw [e]
  have a1 := abs_add_le ((i - (m * q + L * s)) + (m * q - L * s * (s * s) * p))
    (L * (s + s * (s * s) * p - Real.artanh s))
  have a2 := abs_add_le (i - (m * q + L * s)) (m * q - L * s * (s * s) * p)
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSS hLS) hu0
  have h8 := mul_nonneg hu0 hLS
  linarith only [a1, a2, hi', e1, hp', h7, h8]

/-- **The last rounding**: `y = fma(k, c, i)` against `F = K + A`, `K ≈ k·c`, `A ≈ i`. -/
theorem half_end {u w y K' K i A F : ℝ} (hu0 : 0 ≤ u) (hF : F = K + A) (hF0 : 0 ≤ F)
    (hu1 : u ≤ 1 / 2 ^ 20) (hw : w ≤ 1 / 2 ^ 10) (hK : |K' - K| ≤ 48 / 100 * u * F) (hi : |i - A| ≤ w * F)
    (hy : Rel u y (K' + i)) : |y - F| ≤ (w + 149 / 100 * u) * F := by
  have e : K' + i - F = (K' - K) + (i - A) := by rw [hF]; ring
  have h1 : |K' + i - F| ≤ (w + 48 / 100 * u) * F := by
    rw [e]; have := abs_add_le (K' - K) (i - A); linarith only [this, hK, hi]
  have h2 := abs_sub_abs_le_abs_sub (K' + i) F
  rw [abs_of_nonneg hF0] at h2
  have h3 : |K' + i| ≤ 1002 / 1000 * F := by
    have h4 := mul_le_mul_of_nonneg_right hw hF0
    have h5 := mul_le_mul_of_nonneg_right hu1 hF0
    linarith only [h1, h2, h4, h5, hF0]
  have h6 := hy.trans (mul_le_mul_of_nonneg_left h3 hu0)
  have := abs_sub_le y (K' + i) F
  have h7 := mul_nonneg hu0 hF0
  linarith only [this, h6, h1, h7]

/-- **The kernel from an `s` near `s0`**: `i` against `λ·artanh s0`, for a relative error `η` of `s` and
`κ` of the inner part. -/
theorem half_arg {κ η L s s0 i : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hη : η ≤ 1 / 2 ^ 12)
    (hs0 : |s0| ≤ 2733 / 10000) (hs : |s - s0| ≤ η * |s0|)
    (hi : |s| ≤ 2735 / 10000 → |i - L * Real.artanh s| ≤ κ * (L * |s|)) :
    |i - L * Real.artanh s0| ≤ (1001 / 1000 * κ + 109 / 100 * η) * (L * |s0|) := by
  have h0 := abs_nonneg s0
  have h1 : |s| ≤ 1001 / 1000 * |s0| := by
    have := abs_sub_abs_le_abs_sub s s0
    have h2 := mul_le_mul_of_nonneg_right hη h0
    linarith only [this, hs, h2, h0]
  have h26 : |s| ≤ 2735 / 10000 := by
    have := abs_sub_abs_le_abs_sub s s0
    have h2 := mul_le_mul_of_nonneg_right hη h0
    linarith only [this, hs, h2, hs0]
  have k1 := hi h26
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hL) hκ
  have k3 := mul_le_mul_of_nonneg_left ((artanh_lip (h26.trans (by norm_num))
    (hs0.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left hs (by norm_num))) hL
  have e : i - L * Real.artanh s0 = (i - L * Real.artanh s) + L * (Real.artanh s - Real.artanh s0) := by
    ring
  rw [e]
  have a1 := abs_add_le (i - L * Real.artanh s) (L * (Real.artanh s - Real.artanh s0))
  rw [abs_mul L, abs_of_nonneg hL] at a1
  linarith only [a1, k1, k2, k3]

/-- A quotient of two rounded numbers, rounded. -/
theorem rel_div {u n d x1 x2 s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hx : 0 < x2) (hn : Rel u n x1)
    (hd : Rel u d x2) (hs : Rel u s (n / d)) : |s - x1 / x2| ≤ 302 / 100 * u * |x1 / x2| := by
  rw [Rel, abs_of_pos hx] at hd
  have hux := mul_le_mul_of_nonneg_right hu1 hx.le
  have hd0 : 999 / 1000 * x2 ≤ d := by linarith only [(abs_le.1 hd).1, hux, hx]
  have hdp : 0 < d := lt_of_lt_of_le (by linarith only [hx]) hd0
  have h1 := abs_nonneg x1
  have e : n / d - x1 / x2 = ((n - x1) * x2 - x1 * (d - x2)) / (d * x2) := by
    field_simp; ring
  have b : |n / d - x1 / x2| ≤ 2 * u * |x1| / d := by
    rw [e, abs_div, abs_of_pos (mul_pos hdp hx), div_le_div_iff₀ (mul_pos hdp hx) hdp]
    have a1 := abs_sub ((n - x1) * x2) (x1 * (d - x2))
    rw [abs_mul, abs_mul, abs_of_pos hx] at a1
    have a2 := mul_le_mul_of_nonneg_right hn hx.le
    have a3 := mul_le_mul_of_nonneg_left hd h1
    have a4 := mul_le_mul_of_nonneg_right (a1.trans (by linarith only [a2, a3] :
      |n - x1| * x2 + |x1| * |d - x2| ≤ 2 * u * |x1| * x2)) hdp.le
    linarith only [a4]
  have b2 : 2 * u * |x1| / d ≤ 2003 / 1000 * u * |x1 / x2| := by
    rw [abs_div, abs_of_pos hx, ← mul_div_assoc, div_le_div_iff₀ hdp hx]
    have := mul_le_mul_of_nonneg_left hd0 (mul_nonneg hu0 h1)
    linarith only [this, mul_nonneg (mul_nonneg hu0 h1) hx.le]
  have b3 := b.trans b2
  have hq := abs_nonneg (x1 / x2)
  have b4 : |n / d| ≤ 1001 / 1000 * |x1 / x2| := by
    have := abs_sub_abs_le_abs_sub (n / d) (x1 / x2)
    have h2 := mul_le_mul_of_nonneg_right hu1 hq
    linarith only [this, b3, h2, hq]
  have b5 := hs.trans (mul_le_mul_of_nonneg_left b4 hu0)
  have := abs_sub_le s (n / d) (x1 / x2)
  linarith only [this, b5, b3, mul_nonneg hu0 hq]

/-- The same with an error of its own for each number. -/
theorem rel_div' {u un ud n d x1 x2 s : ℝ} (hu0 : 0 ≤ u) (hn0 : 0 ≤ un)
    (hn1 : un ≤ 1 / 2 ^ 18) (hd0' : 0 ≤ ud) (hd1 : ud ≤ 1 / 2 ^ 18) (hx : 0 < x2) (hn : Rel un n x1)
    (hd : Rel ud d x2) (hs : Rel u s (n / d)) : |s - x1 / x2| ≤ 1001 / 1000 * (un + ud + u) * |x1 / x2| := by
  rw [Rel, abs_of_pos hx] at hd
  have hux := mul_le_mul_of_nonneg_right hd1 hx.le
  have hd0 : 9999 / 10000 * x2 ≤ d := by linarith only [(abs_le.1 hd).1, hux, hx]
  have hdp : 0 < d := lt_of_lt_of_le (by linarith only [hx]) hd0
  have h1 := abs_nonneg x1
  have hw : 0 ≤ un + ud := add_nonneg hn0 hd0'
  have e : n / d - x1 / x2 = ((n - x1) * x2 - x1 * (d - x2)) / (d * x2) := by
    field_simp; ring
  have b : |n / d - x1 / x2| ≤ (un + ud) * |x1| / d := by
    rw [e, abs_div, abs_of_pos (mul_pos hdp hx), div_le_div_iff₀ (mul_pos hdp hx) hdp]
    have a1 := abs_sub ((n - x1) * x2) (x1 * (d - x2))
    rw [abs_mul, abs_mul, abs_of_pos hx] at a1
    have a2 := mul_le_mul_of_nonneg_right hn hx.le
    have a3 := mul_le_mul_of_nonneg_left hd h1
    have a4 := mul_le_mul_of_nonneg_right (a1.trans (by linarith only [a2, a3] :
      |n - x1| * x2 + |x1| * |d - x2| ≤ (un + ud) * |x1| * x2)) hdp.le
    linarith only [a4]
  have b2 : (un + ud) * |x1| / d ≤ 10002 / 10000 * (un + ud) * |x1 / x2| := by
    rw [abs_div, abs_of_pos hx, ← mul_div_assoc, div_le_div_iff₀ hdp hx]
    have := mul_le_mul_of_nonneg_left hd0 (mul_nonneg hw h1)
    linarith only [this, mul_nonneg (mul_nonneg hw h1) hx.le]
  have b3 := b.trans b2
  have hq := abs_nonneg (x1 / x2)
  have b4 : |n / d| ≤ 1001 / 1000 * |x1 / x2| := by
    have := abs_sub_abs_le_abs_sub (n / d) (x1 / x2)
    have h2 := mul_le_mul_of_nonneg_right (show un + ud ≤ 1 / 2 ^ 17 by linarith only [hn1, hd1]) hq
    linarith only [this, b3, h2, hq]
  have b5 := hs.trans (mul_le_mul_of_nonneg_left b4 hu0)
  have := abs_sub_le s (n / d) (x1 / x2)
  linarith only [this, b5, b3, mul_nonneg hw hq]

theorem Rel.mono {u v r x : ℝ} (h : Rel u r x) (huv : u ≤ v) : Rel v r x :=
  h.trans (mul_le_mul_of_nonneg_right huv (abs_nonneg x))

/-- A rounding of a rounded number. -/
theorem Rel.trans' {u v r y x : ℝ} (hu0 : 0 ≤ u) (hv : v ≤ 1 / 2 ^ 18) (h1 : Rel u r y)
    (h2 : Rel v y x) : Rel (1001 / 1000 * u + v) r x := by
  have h3 := abs_sub_abs_le_abs_sub y x
  have h0 := abs_nonneg x
  have h4 := mul_le_mul_of_nonneg_right hv h0
  have h5 := h1.trans (mul_le_mul_of_nonneg_left (show |y| ≤ 1001 / 1000 * |x| by
    linarith only [h3, h2, h4, h0]) hu0)
  have := abs_sub_le r y x
  rw [Rel]; linarith only [this, h5, h2]

/-- A square root halves a relative error. -/
theorem rel_sqrt {v a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hv : v ≤ 1 / 2 ^ 18) (h : Rel v a b) :
    Rel (501 / 1000 * v) (√a) (√b) := by
  have hq : 0 < √b := Real.sqrt_pos.2 hb
  have hq2 : √b * √b = b := Real.mul_self_sqrt hb.le
  have hp : 0 ≤ √a := Real.sqrt_nonneg a
  have hp2 : √a * √a = a := Real.mul_self_sqrt ha
  rw [Rel, abs_of_pos hb] at h
  have hv0 : 0 ≤ v := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc hb
    linarith only [this, h, abs_nonneg (a - b)]
  have hvb := mul_le_mul_of_nonneg_right hv hb.le
  have h1 : 999 / 1000 * √b ≤ √a := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (999 / 1000 * √b) ^ 2 = 999 / 1000 * (999 / 1000) * b := by rw [mul_pow, sq (√b), hq2]; ring
    rw [this]; linarith only [(abs_le.1 h).1, hvb, hb]
  have e : |a - b| = |√a - √b| * (√a + √b) := by
    rw [← abs_of_nonneg (add_nonneg hp hq.le), ← abs_mul, ← hp2, ← hq2]
    congr 1; rw [hp2, hq2]; ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  rw [Rel, abs_of_pos hq]
  have h2 := mul_le_mul_of_nonneg_left (show 1999 / 1000 * √b ≤ √a + √b by linarith only [h1])
    (abs_nonneg (√a - √b))
  rw [e] at h
  have h3 : |√a - √b| * √b ≤ 501 / 1000 * v * √b * √b := by
    have h4 := mul_nonneg hv0 (mul_nonneg hq.le hq.le)
    have h5 : v * (√b * √b) = v * b := by rw [hq2]
    linarith only [h, h2, h4, h5]
  exact le_of_mul_le_mul_right h3 hq

/-- The logarithm of a rounded number. -/
theorem rel_log {v X Y : ℝ} (hY : 0 < Y) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 18) (h : Rel v X Y) :
    0 < X ∧ |Real.log X - Real.log Y| ≤ 1001 / 1000 * v := by
  rw [Rel, abs_of_pos hY] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hvY := mul_le_mul_of_nonneg_right hv hY.le
  have hX : 999 / 1000 * Y ≤ X := by linarith only [h1, hvY, hY]
  have hXp : 0 < X := lt_of_lt_of_le (by linarith only [hY]) hX
  refine ⟨hXp, ?_⟩
  have k1 := Real.log_le_sub_one_of_pos (div_pos hXp hY)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hY hXp)
  rw [Real.log_div hXp.ne' hY.ne'] at k1
  rw [Real.log_div hY.ne' hXp.ne'] at k2
  have m1 : X / Y - 1 ≤ v := by rw [div_sub_one hY.ne', div_le_iff₀ hY]; exact h2
  have m2 : Y / X - 1 ≤ 1001 / 1000 * v := by
    rw [div_sub_one hXp.ne', div_le_iff₀ hXp]
    have h3 : 9999 / 10000 * Y ≤ X := by linarith only [h1, hvY, hY]
    have := mul_le_mul_of_nonneg_left h3 hv0
    linarith only [this, h1, mul_nonneg hv0 hY.le]
  rw [abs_le]; constructor <;> linarith only [k1, k2, m1, m2, hv0]

/-! ## The reductions -/

/-- `log(2^k·z)/2 = k·log 2/2 + artanh((z - 1)/(z + 1))`. -/
theorem half_split {z : ℝ} (hz : 0 < z) (k : ℤ) :
    Real.log (2 ^ k * z) / 2 = k * Real.log 2 / 2 + Real.artanh ((z - 1) / (z + 1)) := by
  have h1 : 0 < z + 1 := by linarith only [hz]
  rw [Real.log_mul (zpow_pos (by norm_num) _).ne' hz.ne', Real.log_zpow, Real.artanh_eq_half_log
    ⟨by rw [le_div_iff₀ h1]; linarith only [hz], by rw [div_le_iff₀ h1]; linarith only [hz]⟩]
  have : (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z := by
    have h2 : (1 : ℝ) - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp; ring
    have h3 : (1 : ℝ) + (z - 1) / (z + 1) = 2 * z / (z + 1) := by field_simp; ring
    rw [h2, h3]; field_simp
  rw [this]; ring

/-- The size of `s0 = (z - 1)/(z + 1)` against the result, for `z ∈ [zl, 1.751]` and `k ≥ 1`. -/
theorem half_ratio {z s0 F ρ zl σ : ℝ} {k : ℤ} (hzl : zl ≤ z) (hz2 : z ≤ 1751 / 1000) (hk : 1 ≤ k)
    (hs : s0 = (z - 1) / (z + 1)) (hzl0 : 76 / 100 ≤ zl) (hσ : 1 - zl ≤ σ * (1 + zl)) (hσ1 : σ ≤ 14 / 100)
    (hρ : 441 / 1000 ≤ ρ) (hρσ : σ ≤ ρ * (3465 / 10000 - 102 / 100 * σ))
    (hF : F = k * Real.log 2 / 2 + Real.artanh s0) :
    |s0| ≤ 2733 / 10000 ∧ |s0| ≤ ρ * F ∧ 0 < F := by
  have hz0 : 0 < z + 1 := by linarith only [hzl, hzl0]
  have hl := Real.log_two_gt_d9
  have hkL : 3465 / 10000 ≤ k * Real.log 2 / 2 := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right h1 (by linarith only [hl] : 0 ≤ Real.log 2)
    linarith only [this, hl]
  have hs1 : s0 ≤ 273 / 1000 := by
    rw [hs, div_le_iff₀ hz0]; linarith only [hz2]
  rcases le_total 1 z with h1 | h1
  · have hs0 : 0 ≤ s0 := by rw [hs]; exact div_nonneg (by linarith only [h1]) hz0.le
    have h2 := le_artanh hs0 (by linarith only [hs1])
    rw [abs_of_nonneg hs0]
    have hF0 : 3465 / 10000 + s0 ≤ F := by rw [hF]; linarith only [hkL, h2]
    refine ⟨by linarith only [hs1], ?_, by linarith only [hF0, hs0]⟩
    have h3 := mul_le_mul_of_nonneg_left hF0 (by linarith only [hρ] : 0 ≤ ρ)
    have h4 := mul_le_mul_of_nonneg_right hρ (by linarith only [hs0] : 0 ≤ 3465 / 10000 + s0)
    linarith only [h3, h4, hs1]
  · have hs0 : s0 ≤ 0 := by rw [hs]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hz0.le
    have hs2 : -s0 ≤ σ := by
      rw [hs, ← neg_div, div_le_iff₀ hz0]
      have h0 : 0 ≤ 1 + σ := by
        have : 0 ≤ 1 - z := by linarith only [h1]
        by_contra hc; push Not at hc
        have h5 : σ * (1 + zl) ≤ -1 * (1 + zl) :=
          mul_le_mul_of_nonneg_right (by linarith only [hc]) (by linarith only [hzl0])
        linarith only [h5, hσ, this, hzl, h1]
      have := mul_le_mul_of_nonneg_left hzl h0
      linarith only [this, hσ]
    rw [abs_of_nonpos hs0]
    have hσ0 : 0 ≤ σ := by linarith only [hs2, hs0]
    have h2 := artanh_lip' (m := 14 / 100) (C := 102 / 100) (a := s0) (b := 0) (by norm_num) (by norm_num)
      (by rw [abs_of_nonpos hs0]; linarith only [hs2, hσ1]) (by norm_num)
    rw [Real.artanh_zero, sub_zero, sub_zero, abs_of_nonpos hs0] at h2
    have h3 := (abs_le.1 h2).1
    have hF0 : 3465 / 10000 - 102 / 100 * σ ≤ F := by rw [hF]; linarith only [hkL, h3, hs2]
    have h4 := mul_le_mul_of_nonneg_left hF0 (by linarith only [hρ] : 0 ≤ ρ)
    refine ⟨?_, by linarith only [h4, hρσ, hs2], by linarith only [hF0, hσ1]⟩
    have : 1 - zl ≤ 24 / 100 := by linarith only [hzl0]
    have h6 : -s0 * (z + 1) = 1 - z := by rw [hs]; field_simp; ring
    have h7 : 176 / 100 * -s0 ≤ -s0 * (z + 1) := by
      have := mul_le_mul_of_nonneg_left (show 176 / 100 ≤ z + 1 by linarith only [hzl, hzl0])
        (by linarith only [hs0] : 0 ≤ -s0)
      linarith only [this]
    linarith only [h6, h7, hzl, hzl0]

/-! ## The three functions -/

/-- `kc` against `k·λ/2·log 2`, for a constant good to `0.31u`. -/
theorem half_const {u c C F : ℝ} {k : ℝ} (hk : 0 ≤ k) (hu0 : 0 ≤ u) (hc : |c - C| ≤ 31 / 100 * u * C)
    (hF : k * C ≤ 153 / 100 * F) : |k * c - k * C| ≤ 48 / 100 * u * F := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hk]
  have h1 := mul_le_mul_of_nonneg_left hc hk
  have h2 := mul_le_mul_of_nonneg_left hF hu0
  have h3 := (mul_nonneg hk (abs_nonneg (c - C))).trans h1
  linarith only [h1, h2, h3]

/-- **`atanh`** (`λ = 1`), `k ≥ 1`. -/
theorem half_atanh {u κ η y c s s0 i z F : ℝ} {k : ℤ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2 ^ 12) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 12) (hk : 1 ≤ k) (hz1 : 799 / 1000 ≤ z)
    (hz2 : z ≤ 1751 / 1000) (hs0 : s0 = (z - 1) / (z + 1))
    (hF : F = k * Real.log 2 / 2 + Real.artanh s0)
    (hc : |c - Real.log 2 / 2| ≤ 31 / 100 * u * (Real.log 2 / 2)) (hs : |s - s0| ≤ η * |s0|)
    (hi : |s| ≤ 2735 / 10000 → |i - 1 * Real.artanh s| ≤ κ * (1 * |s|)) (hy : Rel u y (k * c + i)) :
    |y - F| ≤ ((1001 / 1000 * κ + 109 / 100 * η) * (482 / 1000) + 149 / 100 * u) * F := by
  obtain ⟨b1, b2, b3⟩ := half_ratio (ρ := 482 / 1000) (σ := 1118 / 10000) hz1 hz2 hk hs0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF
  have ha := half_arg hκ zero_le_one hη b1 hs hi
  rw [one_mul, one_mul] at ha
  have h0 : 0 ≤ 1001 / 1000 * κ + 109 / 100 * η := by positivity
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast (by omega : 0 ≤ k)
  refine half_end hu0 (K := k * (Real.log 2 / 2)) (A := Real.artanh s0) (by rw [hF]; ring) b3.le hu1
    (by linarith only [hκ1, hη]) (half_const hk' hu0 hc ?_) (ha.trans ?_) hy
  · have := (abs_le.1 (artanh_abs_le (b1.trans (by norm_num)))).1
    linarith only [this, hF, b2, b3]
  · have := mul_le_mul_of_nonneg_left b2 h0
    linarith only [this]

/-- **`asinh` and `acosh`** (`λ = 2`), `k ≥ 1`: `s` from an `X` with `|log X - G| ≤ β`, `X = 2^k·z`,
`z ∈ [0.8125, 1.625]`, the quotient within `η`. -/
theorem half_big {u κ η β y c s i X z G : ℝ} {k : ℤ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2 ^ 12) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 12) (hβ : β ≤ 1 / 2 ^ 12) (hk : 1 ≤ k)
    (hz1 : 8125 / 10000 ≤ z) (hz2 : z ≤ 1625 / 1000) (hX : X = 2 ^ k * z) (hG : |Real.log X - G| ≤ β)
    (hc : |c - Real.log 2| ≤ 31 / 100 * u * Real.log 2)
    (hs : |s - (z - 1) / (z + 1)| ≤ η * |(z - 1) / (z + 1)|)
    (hi : |s| ≤ 2735 / 10000 → |i - 2 * Real.artanh s| ≤ κ * (2 * |s|)) (hy : Rel u y (k * c + i)) :
    |y - G| ≤ ((1001 / 1000 * κ + 109 / 100 * η) * (441 / 1000) + 151 / 100 * u + 209 / 100 * β) * G ∧
      48 / 100 ≤ G := by
  have hz0 : 0 < z := by linarith only [hz1]
  have hsp := half_split hz0 k
  rw [← hX] at hsp
  obtain ⟨b1, b2, b3⟩ := half_ratio (ρ := 441 / 1000) (σ := 1035 / 10000) hz1 (hz2.trans (by norm_num)) hk
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
  set s0 := (z - 1) / (z + 1)
  have ha := half_arg hκ zero_le_two hη b1 hs hi
  have h0 : 0 ≤ 1001 / 1000 * κ + 109 / 100 * η := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_two_gt_d9
  have e0 := (abs_le.1 (artanh_abs_le (b1.trans (by norm_num)))).1
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hG
  -- the size of `log X`
  have hXG : 4850 / 10000 ≤ Real.log X := by
    have h1 : Real.log (1625 / 1000) ≤ Real.log X := by
      refine Real.log_le_log (by norm_num) ?_
      rw [hX]
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
      have := mul_le_mul h2 hz1 (by norm_num) (zpow_pos (by norm_num) _).le
      norm_num at this; linarith only [this]
    have h3 : (4850 / 10000 : ℝ) ≤ Real.log (1625 / 1000) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_bound' (x := 4850 / 10000) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact h3.trans h1
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  have hG0 : 48 / 100 ≤ G := by linarith only [hXG, g2, hβ]
  refine ⟨?_, hG0⟩
  have hF := half_end hu0 (F := Real.log X) (K := k * Real.log 2) (A := 2 * Real.artanh s0)
    (w := (1001 / 1000 * κ + 109 / 100 * η) * (441 / 1000)) (by linarith only [hsp])
    (by linarith only [hXG]) hu1 (by linarith only [hκ1, hη])
    (half_const (by linarith only [hk1]) hu0 hc (by linarith only [hsp, e0, b2, hXG]))
    (ha.trans (by
      have := mul_le_mul_of_nonneg_left b2 h0
      linarith only [this])) hy
  set W := (1001 / 1000 * κ + 109 / 100 * η) * (441 / 1000) + 149 / 100 * u with hW
  have hW0 : 0 ≤ W := by positivity
  have hW1 : W ≤ 1 / 2 ^ 11 := by linarith only [hW, hκ1, hη, hu1]
  have h5 : W * Real.log X ≤ W * G + W * β := by
    have := mul_le_mul_of_nonneg_left (show Real.log X ≤ G + β by linarith only [g2]) hW0
    linarith only [this]
  have h6 := mul_le_mul_of_nonneg_right hW1 hβ0
  have h7 := mul_le_mul_of_nonneg_left hG0 hβ0
  have h8 := mul_nonneg hu0 (show 0 ≤ G by linarith only [hG0])
  have := abs_sub_le y (Real.log X) G
  have e : ((1001 / 1000 * κ + 109 / 100 * η) * (441 / 1000) + 151 / 100 * u + 209 / 100 * β) * G =
      W * G + 2 / 100 * (u * G) + 209 / 100 * (β * G) := by rw [hW]; ring
  rw [e]
  clear_value W
  have h9 : β ≤ 100 / 48 * (β * G) := by linarith only [h7]
  linarith only [this, hF, h5, h6, h9, h8, hG, hβ0]

/-- **`k = 0`**: `F = λ·artanh s0`, for `λ ∈ {1, 2}` and any constant `c`. -/
theorem half_zero {u κ η L y c s s0 i F : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2 ^ 12) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 12) (hL : 0 ≤ L) (h0 : 0 ≤ s0)
    (h1 : s0 ≤ 2733 / 10000) (hF : F = L * Real.artanh s0) (hs : |s - s0| ≤ η * |s0|)
    (hi : |s| ≤ 2735 / 10000 → |i - L * Real.artanh s| ≤ κ * (L * |s|)) (hy : Rel u y (0 * c + i)) :
    |y - F| ≤ (1001 / 1000 * κ + 109 / 100 * η + 149 / 100 * u) * F := by
  have a0 : |s0| = s0 := abs_of_nonneg h0
  have ha := half_arg hκ hL hη (by rw [a0]; exact h1) hs hi
  have h2 := le_artanh h0 (by linarith only [h1])
  have h3 : L * |s0| ≤ F := by rw [a0, hF]; exact mul_le_mul_of_nonneg_left h2 hL
  have hF0 : 0 ≤ F := le_trans (mul_nonneg hL (abs_nonneg _)) h3
  have h4 : 0 ≤ 1001 / 1000 * κ + 109 / 100 * η := by positivity
  refine half_end hu0 (K := 0) (A := L * Real.artanh s0) (by rw [hF]; ring) hF0 hu1
    (by linarith only [hκ1, hη]) ?_ (ha.trans (mul_le_mul_of_nonneg_left h3 h4)) hy
  rw [zero_mul, sub_zero, abs_zero]; positivity

end Mathri.Asinh
