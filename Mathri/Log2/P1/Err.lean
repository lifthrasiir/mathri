/-
The error of the `p1` kernels of `log2` and `log`, binary32 and binary64 alike, on real numbers:
every rounding is within `u·|a| + η` of its argument `a`.

The kernel, in base `b` with `L = log b` (`log 2` or `1`), on `x = 2^k·z` with `1 + w* = z·R`:

    w  = RN(z·R - 1)                             within u·|w*| + η of w*
    s  = k·CH + Lh                               exact
    lo = RN(k·CL + Ll)
    t  = RN(w·C0 + RN(RN(w·w)·q + lo))           q ≈ Q(w), P(w) = C0 + w·Q(w) ≈ log(1 + w)/(L·w)
    y  = RN(s + t)

* `p1_tail`: `t` against `w·P(w) + lo`.
* `log_one_add_sub`: `log(1 + w) - log(1 + w*)` against `w - w*`.
* `p1_sum`: `s + t` against `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, `λ ≈ -log R/L`, adding up
  the errors of the tables, of `CH + CL ≈ log_b 2`, of `P`, of the roundings.
* `p1_round`: a last rounding of a sum within `0.99·u·|y|` of `y` keeps it within `2u·|y|`.
* Helpers: one rounding against a bound (`rnd_abs`), a product of two approximations
  (`mul_close`), the decomposition of `log_b x` (`lq_decomp`), `|log z|` on `[0.7, 1.41]`
  (`abs_log_le`).
-/
module

public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

/-- **The tail**: `t = RN(w·C0 + m)`, `m = RN(w2·q + lo)`, `w2 = RN(w·w)`, `q` within `εq` of
`Q`, against `w·(C0 + w·Q) + lo`. -/
theorem p1_tail {u η w C0 Q q w2 lo m t εq : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 20) (hη : 0 ≤ η)
    (hQ : |Q| ≤ 1) (hεq0 : 0 ≤ εq) (hεq : εq ≤ 1 / 2 ^ 20)
    (h2 : |w2 - w * w| ≤ u * |w * w| + η) (hq : |q - Q| ≤ εq)
    (hm : |m - (w2 * q + lo)| ≤ u * |w2 * q + lo| + η)
    (ht : |t - (w * C0 + m)| ≤ u * |w * C0 + m| + η) :
    |t - (w * (C0 + w * Q) + lo)| ≤
      u * |w * (C0 + w * Q) + lo| + (3 * u + 11 / 10 * εq) * (w * w) + 11 / 10 * u * |lo| +
        4 * η := by
  have hww : 0 ≤ w * w := mul_self_nonneg w
  rw [abs_of_nonneg hww] at h2
  set V := w * (C0 + w * Q) + lo
  have hq1 : |q| ≤ 1 + εq := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  -- `e3 = w2·q - w²·Q`
  have e3 : |w2 * q - w * w * Q| ≤ (1 + εq) * (u * (w * w) + η) + εq * (w * w) := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww]
    have a1 : |w2 - w * w| * |q| ≤ (u * (w * w) + η) * (1 + εq) :=
      mul_le_mul h2 hq1 (abs_nonneg _) (by positivity)
    have a2 : w * w * |q - Q| ≤ w * w * εq := mul_le_mul_of_nonneg_left hq hww
    linarith only [a1, a2]
  set E3 := (1 + εq) * (u * (w * w) + η) + εq * (w * w)
  have hE3 : 0 ≤ E3 := by positivity
  -- `e2 = m - (w2·q + lo)`
  have hwq : |w2 * q + lo| ≤ w * w + |lo| + E3 := by
    have e : w2 * q + lo = w * w * Q + lo + (w2 * q - w * w * Q) := by ring
    rw [e]
    have b1 := abs_add_le (w * w * Q + lo) (w2 * q - w * w * Q)
    have b2 := abs_add_le (w * w * Q) lo
    have b3 : |w * w * Q| ≤ w * w := by
      rw [abs_mul, abs_of_nonneg hww]; exact mul_le_of_le_one_right hww hQ
    linarith only [b1, b2, b3, e3]
  have e2 : |m - (w2 * q + lo)| ≤ u * (w * w + |lo| + E3) + η :=
    hm.trans (by have := mul_le_mul_of_nonneg_left hwq hu0; linarith only [this])
  set E2 := u * (w * w + |lo| + E3) + η
  -- the last rounding
  have hm' : |w * C0 + m| ≤ |V| + E2 + E3 := by
    have e : w * C0 + m = V + (m - (w2 * q + lo)) + (w2 * q - w * w * Q) := by
      simp only [V]; ring
    rw [e]
    have := abs_add_le (V + (m - (w2 * q + lo))) (w2 * q - w * w * Q)
    have := abs_add_le V (m - (w2 * q + lo))
    linarith only [this, ‹|V + (m - (w2 * q + lo)) + (w2 * q - w * w * Q)| ≤ _›, e2, e3]
  have e1 : |t - (w * C0 + m)| ≤ u * (|V| + E2 + E3) + η :=
    ht.trans (by have := mul_le_mul_of_nonneg_left hm' hu0; linarith only [this])
  have hsplit : t - V = (t - (w * C0 + m)) + (m - (w2 * q + lo)) + (w2 * q - w * w * Q) := by
    simp only [V]; ring
  rw [hsplit]
  have c1 := abs_add_le ((t - (w * C0 + m)) + (m - (w2 * q + lo))) (w2 * q - w * w * Q)
  have c2 := abs_add_le (t - (w * C0 + m)) (m - (w2 * q + lo))
  -- the second-order terms
  have hu2 : u * u ≤ u / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_left hu hu0; linarith only [this]
  have huε : u * εq ≤ εq / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hu hεq0; linarith only [this]
  have hεu : εq * u ≤ u / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hεq hu0; linarith only [this]
  have hεη : εq * η ≤ η / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hεq hη; linarith only [this]
  have huη : u * η ≤ η / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hu hη; linarith only [this]
  -- `E3 ≤ (u + u·εq + εq)·w² + (1 + εq)·η`, `E2 ≤ u·w² + u·|lo| + u·E3 + η`
  have hE3' : E3 ≤ (u + u / 2 ^ 20 + εq) * (w * w) + (η + η / 2 ^ 20) := by
    have : εq * u * (w * w) ≤ u / 2 ^ 20 * (w * w) := mul_le_mul_of_nonneg_right hεu hww
    have e : E3 = u * (w * w) + εq * u * (w * w) + εq * (w * w) + η + εq * η := by
      simp only [E3]; ring
    linarith only [e, this, hεη]
  have huE3 : u * E3 ≤ (u / 2 ^ 19 + εq / 2 ^ 20) * (w * w) + η / 2 ^ 19 := by
    have := mul_le_mul_of_nonneg_left hE3' hu0
    have a1 : u * ((u + u / 2 ^ 20 + εq) * (w * w)) ≤ (u / 2 ^ 20 + u / 2 ^ 40 + εq / 2 ^ 20) *
        (w * w) := by
      have : u * (u + u / 2 ^ 20 + εq) ≤ u / 2 ^ 20 + u / 2 ^ 40 + εq / 2 ^ 20 := by
        nlinarith only [hu2, huε]
      nlinarith only [this, hww]
    have a2 : u * (η + η / 2 ^ 20) ≤ η / 2 ^ 20 + η / 2 ^ 40 := by nlinarith only [huη]
    have hu40 : u / 2 ^ 40 * (w * w) ≤ u / 2 ^ 20 * (w * w) := by
      apply mul_le_mul_of_nonneg_right _ hww; linarith only [hu0]
    linarith only [this, a1, a2, hu40, hη]
  have hE2 : E2 ≤ u * (w * w) + u * |lo| + u * E3 + η := by simp only [E2]; linarith only []
  have huE2 : u * E2 ≤ u / 2 ^ 20 * (w * w) + u / 2 ^ 20 * |lo| + u * E3 / 2 ^ 20 + η / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_left hE2 hu0
    have a1 : u * (u * (w * w)) ≤ u / 2 ^ 20 * (w * w) := by nlinarith only [hu2, hww]
    have a2 : u * (u * |lo|) ≤ u / 2 ^ 20 * |lo| := by nlinarith only [hu2, abs_nonneg lo]
    have a3 : u * (u * E3) ≤ u * E3 / 2 ^ 20 := by nlinarith only [hu2, hE3, hu0, hu]
    linarith only [this, a1, a2, a3, huη]
  have hlo0 := abs_nonneg lo
  have hεw : εq / 2 ^ 20 * (w * w) ≤ εq / 10 * (w * w) := by
    apply mul_le_mul_of_nonneg_right _ hww; linarith only [hεq0]
  have huw : u / 2 ^ 20 * (w * w) ≤ u / 10 * (w * w) := by
    apply mul_le_mul_of_nonneg_right _ hww; linarith only [hu0]
  have hul : u / 2 ^ 20 * |lo| ≤ u / 10 * |lo| := by
    apply mul_le_mul_of_nonneg_right _ hlo0; linarith only [hu0]
  have huE3' : u * E3 / 2 ^ 20 ≤ u * E3 := by
    have := mul_nonneg hu0 hE3; linarith only [this]
  have hE3w : E3 ≤ (u + u / 10 + εq) * (w * w) + (η + η / 2 ^ 20) := by
    have : u / 2 ^ 20 * (w * w) ≤ u / 10 * (w * w) := huw
    linarith only [hE3', this]
  linarith only [c1, c2, e1, e2, e3, huE2, huE3, hE3w, hεw, huw, hul, huE3', hη]

/-- `log (1 + a) - log (1 + b)` against `a - b`. -/
theorem log_one_add_sub {a b W : ℝ} (ha : |a| ≤ W) (hb : |b| ≤ W) (hW : W < 1) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| / (1 - W) := by
  have hW0 : 0 < 1 - W := by linarith only [hW]
  have ha1 : 1 - W ≤ 1 + a := by have := neg_abs_le a; linarith only [this, ha]
  have hb1 : 1 - W ≤ 1 + b := by have := neg_abs_le b; linarith only [this, hb]
  have hpa : 0 < 1 + a := hW0.trans_le ha1
  have hpb : 0 < 1 + b := hW0.trans_le hb1
  have hx : 0 < (1 + a) / (1 + b) := div_pos hpa hpb
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hx
  rw [← Real.log_div hpa.ne' hpb.ne']
  have u1 : (1 + a) / (1 + b) - 1 = (a - b) / (1 + b) := by field_simp; ring
  have u2 : 1 - 1 / ((1 + a) / (1 + b)) = (a - b) / (1 + a) := by field_simp; ring
  rw [u1] at l2; rw [u2] at l1
  have hd := abs_nonneg (a - b)
  have v1 : |a - b| / (1 + b) ≤ |a - b| / (1 - W) := div_le_div_of_nonneg_left hd hW0 hb1
  have v2 : |a - b| / (1 + a) ≤ |a - b| / (1 - W) := div_le_div_of_nonneg_left hd hW0 ha1
  have w1 : (a - b) / (1 + b) ≤ |a - b| / (1 + b) :=
    div_le_div_of_nonneg_right (le_abs_self _) hpb.le
  have w2 : -(|a - b| / (1 + a)) ≤ (a - b) / (1 + a) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hpa.le
  rw [abs_le]; constructor <;> linarith only [l1, l2, v1, v2, w1, w2]

/-- **The sum** `s + t` against `log_b x = k·Lb + λ + log(1 + w*)/L`, with the errors of `w` (`Ew`),
`lo` (`Elo`) and the tail (`Et`) given: the errors of `CH + CL ≈ Lb` (`εC`), of the table (`εT`),
of `lo`, of the tail, of `P` (`φ`) and of `w`. -/
theorem p1_sumE {L Lb k CH CL Lh Ll lam ws w lo t P0 W φ εC εT Ew Elo Et : ℝ} (hL : 0 < L)
    (hW : W < 1) (hw : |w - ws| ≤ Ew) (hwW : |w| ≤ W) (hwsW : |ws| ≤ W)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|) (hlo : |lo - (k * CL + Ll)| ≤ Elo)
    (ht : |t - (w * P0 + lo)| ≤ Et) (hC : |k * (CH + CL - Lb)| ≤ εC) (hT : |Lh + Ll - lam| ≤ εT) :
    |(k * CH + Lh) + t - (k * Lb + lam + Real.log (1 + ws) / L)| ≤
      εC + εT + Elo + Et + φ * |w| + Ew / (1 - W) / L := by
  have hl := log_one_add_sub hwW hwsW hW
  have hl' : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤ Ew / (1 - W) / L := by
    rw [← sub_div, abs_div, abs_of_pos hL]
    refine div_le_div_of_nonneg_right (hl.trans ?_) hL.le
    exact div_le_div_of_nonneg_right hw (by linarith only [hW])
  have e : (k * CH + Lh) + t - (k * Lb + lam + Real.log (1 + ws) / L) =
      k * (CH + CL - Lb) + (Lh + Ll - lam) + (lo - (k * CL + Ll)) + (t - (w * P0 + lo)) +
        (w * P0 - Real.log (1 + w) / L) + (Real.log (1 + w) / L - Real.log (1 + ws) / L) := by ring
  rw [e]
  have a1 := abs_add_le (k * (CH + CL - Lb) + (Lh + Ll - lam) + (lo - (k * CL + Ll)) +
    (t - (w * P0 + lo)) + (w * P0 - Real.log (1 + w) / L))
    (Real.log (1 + w) / L - Real.log (1 + ws) / L)
  have a2 := abs_add_le (k * (CH + CL - Lb) + (Lh + Ll - lam) + (lo - (k * CL + Ll)) +
    (t - (w * P0 + lo))) (w * P0 - Real.log (1 + w) / L)
  have a3 := abs_add_le (k * (CH + CL - Lb) + (Lh + Ll - lam) + (lo - (k * CL + Ll)))
    (t - (w * P0 + lo))
  have a4 := abs_add_le (k * (CH + CL - Lb) + (Lh + Ll - lam)) (lo - (k * CL + Ll))
  have a5 := abs_add_le (k * (CH + CL - Lb)) (Lh + Ll - lam)
  linarith only [a1, a2, a3, a4, a5, hC, hT, hlo, ht, hP, hl']

/-- **The sum** `s + t` against `log_b x = k·Lb + λ + log(1 + w*)/L`: `p1_sumE` with one rounding
for `w` and `lo`, and the tail of `p1_tail` (`γ = 3u + 1.1·εq`, `|w| ≤ W`). -/
theorem p1_sum {u η L Lb k CH CL Lh Ll lam ws w lo t P0 W φ εC εT γ : ℝ} (hL : 0 < L) (hW : W < 1)
    (hw : |w - ws| ≤ u * |ws| + η) (hwW : |w| ≤ W) (hwsW : |ws| ≤ W)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlo : |lo - (k * CL + Ll)| ≤ u * |k * CL + Ll| + η)
    (ht : |t - (w * P0 + lo)| ≤ u * |w * P0 + lo| + γ * (w * w) + 11 / 10 * u * |lo| + 4 * η)
    (hC : |k * (CH + CL - Lb)| ≤ εC) (hT : |Lh + Ll - lam| ≤ εT) :
    |(k * CH + Lh) + t - (k * Lb + lam + Real.log (1 + ws) / L)| ≤
      εC + εT + (u * |k * CL + Ll| + η) + (u * |w * P0 + lo| + γ * (w * w) + 11 / 10 * u * |lo| +
        4 * η) + φ * |w| + (u * |ws| + η) / (1 - W) / L :=
  p1_sumE hL hW hw hwW hwsW hP hlo ht hC hT

/-- **The last rounding**: within `u·|v| + η` of a sum `v` within `E` of `y`, with
`E + η ≤ 0.99·u·|y|`, the result is within `2u·|y|`. -/
theorem p1_round {u η y v r E : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 20) (hη : 0 ≤ η) (hv : |v - y| ≤ E)
    (hr : |r - v| ≤ u * |v| + η) (hE : E + η ≤ 99 / 100 * u * |y|) : |r - y| ≤ 2 * u * |y| := by
  have hy0 := abs_nonneg y
  have h1 : |v| ≤ |y| + E := by have := abs_sub_abs_le_abs_sub v y; linarith only [this, hv]
  have h2 : u * |v| ≤ u * (|y| + E) := mul_le_mul_of_nonneg_left h1 hu0
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hv
  have h3 : u * E ≤ E / 2 ^ 20 := by have := mul_le_mul_of_nonneg_right hu hE0; linarith only [this]
  have h4 : E ≤ 99 / 100 * u * |y| := by
    linarith only [hE, hη]
  have h5 : E / 2 ^ 20 ≤ 1 / 100 * u * |y| := by
    have := mul_nonneg hu0 hy0; linarith only [h4, this]
  have := abs_sub_le r v y
  linarith only [this, hr, hv, h2, h3, h5, hE]

/-! ## Helpers -/

/-- One rounding of `X` within `u·B + η`, from `|X| ≤ B`. -/
theorem rnd_abs {u η x X B : ℝ} (hu : 0 ≤ u) (h : |x - X| ≤ u * |X| + η) (hX : |X| ≤ B) :
    |x - X| ≤ u * B + η :=
  h.trans (by have := mul_le_mul_of_nonneg_left hX hu; linarith only [this])

/-- `|a·b - A·B|` from the errors of `a` and `b`. -/
theorem mul_close {a b A B ea eb BA BB : ℝ} (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb)
    (hA : |A| ≤ BA) (hB : |b| ≤ BB) : |a * b - A * B| ≤ ea * BB + BA * eb := by
  have e : a * b - A * B = (a - A) * b + A * (b - B) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a - A| * |b| ≤ ea * BB := mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |A| * |b - B| ≤ BA * eb := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
  linarith only [h1, h2]

/-- `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, for `x = z·2^k` and `1 + w* = z·r`. -/
theorem lq_decomp {X z r L : ℝ} {k : ℤ} (hz : 0 < z) (hr : 0 < r) (hX : z * 2 ^ k = X) :
    Real.log X / L = k * (Real.log 2 / L) + -Real.log r / L + Real.log (1 + (z * r - 1)) / L := by
  rw [← hX, Real.log_mul hz.ne' (zpow_ne_zero k (by norm_num)), Real.log_zpow,
    show 1 + (z * r - 1) = z * r by ring, Real.log_mul hz.ne' hr.ne']
  ring

/-- `|log z|` on `[0.7, 1.41]`. -/
theorem abs_log_le {z : ℝ} (h1 : 7 / 10 ≤ z) (h2 : z ≤ 141 / 100) : |Real.log z| ≤ 43 / 100 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith only [h1] : (0 : ℝ) < z)
  have : 1 / z ≤ 143 / 100 := by rw [div_le_iff₀ (by linarith only [h1])]; nlinarith
  rw [abs_le]; constructor <;> linarith only [l1, this, h2, l2]

end Mathri.Log2
