/-
The argument `X + T` of the logarithm with one division, on real numbers, every operation within
`2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.Log.RndM`), as in any rounding mode:

* `rootM_real`: `r = √sh`, `n = (sh - r²) + sl`, `i = 0.5/r`: `r + n·i` is within `2^-100·q` of `q = √S`;
* `sumM_real`: `X = b + s` and `T = n·i + (s - (X - b))`: `X + T` is within `2^-98·Z` of `Z`;
* `quotM_real`: `X = n/D` and `T = (remainder)·((X + 1)/2)` for `Z = (1 + x)/(1 - x)`.
-/
module

public import Mathri.Log.F64.AnyMode.CrErr

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log

set_option exponentiation.threshold 2000

/-- `r` against `q = √S`. -/
private theorem rootM_r {q s s1 r : ℝ} (hq : 1 / 2 ^ 30 ≤ q) (hs1 : 0 ≤ s1) (hs : s1 * s1 = s)
    (h : |s - q * q| ≤ 41 / 10 / 2 ^ 53 * (q * q)) (hr : RndM r s1) :
    |r - q| ≤ 41 / 10 / 2 ^ 53 * q ∧ 99 / 100 * q ≤ r ∧ r ≤ 101 / 100 * q := by
  have hq0 : 0 < q := by linarith only [hq]
  have e : |s - q * q| = |s1 - q| * (s1 + q) := by
    rw [← hs, show s1 * s1 - q * q = (s1 - q) * (s1 + q) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ s1 + q by linarith only [hs1, hq0])]
  rw [e] at h
  have k1 : |s1 - q| ≤ 41 / 10 / 2 ^ 53 * q := by
    have h2 := mul_le_mul_of_nonneg_left (show q ≤ s1 + q by linarith only [hs1]) (abs_nonneg (s1 - q))
    exact le_of_mul_le_mul_right (by linarith only [h, h2]) hq0
  have k2 : |s1 - q| ≤ 207 / 100 / 2 ^ 53 * q := by
    have h2 := mul_le_mul_of_nonneg_left (show 199 / 100 * q ≤ s1 + q by
      linarith only [(abs_le.1 k1).1, hq0]) (abs_nonneg (s1 - q))
    have h3 : |s1 - q| * q ≤ 207 / 100 / 2 ^ 53 * q * q := by
      linarith only [h, h2, mul_pos hq0 hq0]
    exact le_of_mul_le_mul_right h3 hq0
  rw [RndM, abs_of_nonneg hs1] at hr
  have k3 : |r - q| ≤ 41 / 10 / 2 ^ 53 * q := by
    have := abs_sub_le r s1 q
    linarith only [this, hr, k2, (abs_le.1 k2).2, hq]
  exact ⟨k3, by linarith only [(abs_le.1 k3).1, hq0], by linarith only [(abs_le.1 k3).2, hq0]⟩

/-- **The root**: `r + n·i` against `q`. -/
theorem rootM_real {q s s1 sl r e n i : ℝ} (hq : 1 / 2 ^ 30 ≤ q) (hq' : q ≤ 2 ^ 30)
    (hs1 : 0 ≤ s1) (hs : s1 * s1 = s)
    (h : |s - q * q| ≤ 41 / 10 / 2 ^ 53 * (q * q)) (hl : |s + sl - q * q| ≤ 1 / 2 ^ 101 * (q * q))
    (hr : RndM r s1) (he : RndM e (-r * r + s)) (hn : RndM n (e + sl)) (hi : RndM i (1 / 2 / r)) :
    |r - q| ≤ 41 / 10 / 2 ^ 53 * q ∧ 99 / 100 * q ≤ r ∧ r ≤ 101 / 100 * q ∧
      |r + n * i - q| ≤ 1 / 2 ^ 100 * q ∧ |n * i| ≤ 42 / 10 / 2 ^ 53 * q := by
  obtain ⟨k1, hr0, hr1⟩ := rootM_r hq hs1 hs h hr
  refine ⟨k1, hr0, hr1, ?_⟩
  have hq0 : 0 < q := by linarith only [hq]
  have hrp : 0 < r := by linarith only [hr0, hq0]
  have hqq : 0 < q * q := mul_pos hq0 hq0
  have hqq1 : 1 / 2 ^ 60 ≤ q * q := by
    have := mul_le_mul hq hq (by norm_num) hq0.le; linarith only [this]
  -- `D = q² - r²`
  have bD : |q * q - r * r| ≤ 821 / 100 / 2 ^ 53 * (q * q) := by
    rw [show q * q - r * r = -((r - q) * (r + q)) by ring, abs_neg, abs_mul,
      abs_of_pos (show 0 < r + q by linarith only [hrp, hq0])]
    have := mul_le_mul k1 (show r + q ≤ 2001 / 1000 * q by linarith only [(abs_le.1 k1).2, hq0])
      (by linarith only [hrp, hq0]) (by positivity)
    linarith only [this, hqq]
  have b0 : |-r * r + s| ≤ 124 / 10 / 2 ^ 53 * (q * q) := by
    have := abs_add_le (q * q - r * r) (s - q * q)
    rw [show q * q - r * r + (s - q * q) = -r * r + s by ring] at this
    linarith only [this, bD, h, hqq]
  obtain ⟨e1, -⟩ := he.abs_le b0
  have d1 : |e + sl - (q * q - r * r)| ≤ 13 / 2 ^ 105 * (q * q) + 16 / 2 ^ 105 * (q * q) := by
    have := abs_add_le (e - (-r * r + s)) (s + sl - q * q)
    rw [show e - (-r * r + s) + (s + sl - q * q) = e + sl - (q * q - r * r) by ring] at this
    linarith only [this, e1, hl, hqq1]
  have b1 : |e + sl| ≤ 822 / 100 / 2 ^ 53 * (q * q) := by
    have := abs_sub_abs_le_abs_sub (e + sl) (q * q - r * r)
    linarith only [this, d1, bD, hqq]
  obtain ⟨e2, b2⟩ := hn.abs_le b1
  have d2 : |n - (q * q - r * r)| ≤ 38 / 2 ^ 105 * (q * q) := by
    have := abs_sub_le n (e + sl) (q * q - r * r)
    linarith only [this, e2, d1, hqq1]
  have b2' : |n| ≤ 823 / 100 / 2 ^ 53 * (q * q) := by linarith only [b2, hqq1]
  -- `i`, against `1/(2r)`
  set j := 1 / 2 / r with hj
  have hj0 : 0 < j := by positivity
  have hjr : j * r = 1 / 2 := by rw [hj]; field_simp
  have hjq : j * q ≤ 5001 / 10000 := by
    have := mul_le_mul_of_nonneg_left (show 9999 / 10000 * q ≤ r by
      linarith only [(abs_le.1 k1).1, hq0]) hj0.le
    linarith only [this, hjr]
  have hjqq : j * (q * q) ≤ 5001 / 10000 * q := by
    have := mul_le_mul_of_nonneg_right hjq hq0.le; linarith only [this]
  rw [RndM, abs_of_pos hj0] at hi
  have d3 : |n * i - (q * q - r * r) * j| ≤ 24 / 2 ^ 105 * q := by
    have e : n * i - (q * q - r * r) * j = n * (i - j) + (n - (q * q - r * r)) * j := by ring
    rw [e]
    have h1 := abs_add_le (n * (i - j)) ((n - (q * q - r * r)) * j)
    rw [abs_mul, abs_mul, abs_of_pos hj0] at h1
    have m1 := mul_le_mul b2' hi (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right d2 hj0.le
    have hq2 := mul_le_mul_of_nonneg_left hq' hq0.le
    linarith only [h1, m1, m2, hjqq, hq2, hq0]
  have bDj : |(q * q - r * r) * j| ≤ 411 / 100 / 2 ^ 53 * q := by
    rw [abs_mul, abs_of_pos hj0]
    have := mul_le_mul_of_nonneg_right bD hj0.le
    linarith only [this, hjqq, hq0]
  have nw : |r + (q * q - r * r) * j - q| ≤ 5 / 2 ^ 105 * q := by
    have e : r + (q * q - r * r) * j - q = (r - q) * (r - q) * j := by
      have : r = 2 * (j * r) * r := by rw [hjr]; ring
      have h2 : q = 2 * (j * r) * q := by rw [hjr]; ring
      calc r + (q * q - r * r) * j - q
          = 2 * (j * r) * r + (q * q - r * r) * j - 2 * (j * r) * q := by rw [← this, ← h2]
        _ = _ := by ring
    rw [e, abs_mul, abs_of_pos hj0, ← abs_mul_abs_self (r - q), abs_mul, abs_abs]
    have m1 := mul_le_mul k1 k1 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right m1 hj0.le
    linarith only [m2, hjqq, hq0]
  constructor
  · have e : r + n * i - q = (n * i - (q * q - r * r) * j) + (r + (q * q - r * r) * j - q) := by
      ring
    rw [e]
    have := abs_add_le (n * i - (q * q - r * r) * j) (r + (q * q - r * r) * j - q)
    linarith only [this, d3, nw, hq0]
  · have := abs_sub_abs_le_abs_sub (n * i) ((q * q - r * r) * j)
    linarith only [this, d3, bDj, hq0]

/-- **The sum** `b + s + n·i` as `X + T`, `t0 = s - (X - b)` rounded once. -/
theorem sumM_real {b s p X t0 T Z : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hZ1 : 1 ≤ Z)
    (hZ : |b + s + p - Z| ≤ 9 / 8 / 2 ^ 99 * Z) (hp : |p| ≤ 42 / 10 / 2 ^ 53 * Z)
    (hX : RndM X (b + s)) (h0 : RndM t0 (b + s - X)) (hT : RndM T (p + t0)) :
    999 / 1000 * Z ≤ X ∧ X ≤ 1001 / 1000 * Z ∧ |T| ≤ 13 / 2 / 2 ^ 53 * X ∧
      |X + T - Z| ≤ Z / 2 ^ 98 := by
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rw [RndM, abs_of_nonneg (by linarith only [hb, hs] : 0 ≤ b + s)] at hX
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have bX : |b + s - X| ≤ 201 / 100 / 2 ^ 53 * Z := by
    rw [abs_sub_comm]; linarith only [hX, z2, p1, hZ1]
  obtain ⟨e0, b0⟩ := h0.abs_le bX
  have b1 : |p + t0| ≤ 622 / 100 / 2 ^ 53 * Z := by
    have := abs_add_le p t0; linarith only [this, hp, b0, hZ1]
  obtain ⟨e1, b2⟩ := hT.abs_le b1
  have l1 : 9999 / 10000 * Z ≤ X := by linarith only [x1, z1, p2, hZ1]
  refine ⟨by linarith only [l1, hZ1], by linarith only [x2, z2, p1, hZ1], by linarith only [b2, l1, hZ1], ?_⟩
  have e : X + T - Z = (T - (p + t0)) + (t0 - (b + s - X)) + (b + s + p - Z) := by ring
  rw [e]
  have a1 := abs_add_le ((T - (p + t0)) + (t0 - (b + s - X))) (b + s + p - Z)
  have a2 := abs_add_le (T - (p + t0)) (t0 - (b + s - X))
  linarith only [a1, a2, e1, e0, hZ, hZ1]

/-- `q` and `1/(1 - x)` for `atanh`, from the rounded numerator and denominator. -/
private theorem quotM_q {N M n D X c : ℝ} (hN : 1 / 2 ^ 54 ≤ N) (hM : 1 / 2 ^ 54 ≤ M)
    (hNM : N + M = 2)
    (hn : RndM n N) (hD : RndM D M) (hX : RndM X (n / D)) (hc : RndM c (1 / 2 * X + 1 / 2)) :
    0 < D ∧ |X * M - N| ≤ 302 / 100 / 2 ^ 52 * N ∧ |n - X * D| ≤ 101 / 100 / 2 ^ 52 * N ∧
      |c * M - 1| ≤ 41 / 10 / 2 ^ 52 := by
  rw [RndM, show |N| = N from abs_of_pos (by linarith only [hN])] at hn
  rw [RndM, show |M| = M from abs_of_pos (by linarith only [hM])] at hD
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have hD0 : 0 < D := by linarith only [d1, hM]
  have hn0 : 0 < n := by linarith only [n1, hN]
  rw [RndM, abs_of_pos (div_pos hn0 hD0)] at hX
  have k1 : |n - X * D| ≤ 101 / 100 / 2 ^ 52 * N := by
    have e : n - X * D = -((X - n / D) * D) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hD0]
    have := mul_le_mul_of_nonneg_right hX hD0.le
    have e2 : (n / D / 2 ^ 52 + 1 / 2 ^ 199) * D = n / 2 ^ 52 + D / 2 ^ 199 := by field_simp
    rw [e2] at this
    linarith only [this, n2, d2, hN, hM, hNM]
  obtain ⟨r1, r2⟩ := abs_le.1 k1
  have hX0 : 0 < X := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hD0.le
    linarith only [this, r2, n1, hN]
  -- `X·(D - M)`
  have hXM0 : 0 ≤ X * M := mul_nonneg hX0.le (by linarith only [hM])
  have k2 : |X * (D - M)| ≤ 1001 / 1000 / 2 ^ 52 * (X * M) := by
    rw [abs_mul, abs_of_pos hX0]
    have h1 := mul_le_mul_of_nonneg_left
      (show |D - M| ≤ 1001 / 1000 / 2 ^ 52 * M by linarith only [hD, hM]) hX0.le
    linarith only [h1]
  obtain ⟨t1, t2⟩ := abs_le.1 k2
  have hXM : X * M ≤ 1001 / 1000 * N := by
    linarith only [t1, r1, n2, hN, show X * (D - M) = X * D - X * M by ring]
  have k3 : |X * M - N| ≤ 302 / 100 / 2 ^ 52 * N := by
    have e : X * M - N = -(n - X * D) + (n - N) - X * (D - M) := by ring
    rw [e]
    have a1 := abs_sub (-(n - X * D) + (n - N)) (X * (D - M))
    have a2 := abs_add_le (-(n - X * D)) (n - N)
    rw [abs_neg] at a2
    linarith only [a1, a2, k1, hn, k2, hXM, hN]
  refine ⟨hD0, k3, k1, ?_⟩
  -- `c`
  rw [RndM, abs_of_pos (by linarith only [hX0] : 0 < 1 / 2 * X + 1 / 2)] at hc
  have hM0 : 0 < M := by linarith only [hM]
  have h1 : |(c - (1 / 2 * X + 1 / 2)) * M| ≤ 1001 / 1000 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hM0]
    have h2 := mul_le_mul_of_nonneg_right hc hM0.le
    have e : ((1 / 2 * X + 1 / 2) / 2 ^ 52 + 1 / 2 ^ 199) * M =
        1 / 2 * (X * M + M) / 2 ^ 52 + M / 2 ^ 199 := by ring
    rw [e] at h2
    linarith only [h2, (abs_le.1 k3).2, hNM, hN, hM]
  have e : c * M - 1 = (c - (1 / 2 * X + 1 / 2)) * M + 1 / 2 * (X * M - N) := by
    have : N = 2 - M := by linarith only [hNM]
    rw [this]; ring
  rw [e]
  have a1 := abs_add_le ((c - (1 / 2 * X + 1 / 2)) * M) (1 / 2 * (X * M - N))
  rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a1
  linarith only [a1, h1, k3, hNM, hM]

/-- **The quotient** `(1 + x)/(1 - x)` as `X + T`: `N = 1 + x`, `M = 1 - x`. -/
theorem quotM_real {N M n nl D dl X r1 r2 s c T : ℝ} (hN : 1 / 2 ^ 54 ≤ N) (hM : 1 / 2 ^ 54 ≤ M)
    (hNM : N + M = 2) (hn : RndM n N) (hnl : RndM nl (N - n)) (hD : RndM D M)
    (hdl : RndM dl (M - D)) (hX : RndM X (n / D)) (h1 : RndM r1 (-X * D + n))
    (h2 : RndM r2 (-X * dl + nl)) (hs : RndM s (r1 + r2)) (hc : RndM c (1 / 2 * X + 1 / 2))
    (hT : RndM T (s * c)) :
    999 / 1000 * (N / M) ≤ X ∧ X ≤ 1001 / 1000 * (N / M) ∧ |T| ≤ 13 / 2 / 2 ^ 53 * X ∧
      |X + T - N / M| ≤ N / M / 2 ^ 98 := by
  obtain ⟨hD0, k1, k2, k3⟩ := quotM_q hN hM hNM hn hD hX hc
  have hN0 : 0 < N := by linarith only [hN]
  have hM0 : 0 < M := by linarith only [hM]
  obtain ⟨x1, x2⟩ := abs_le.1 k1
  have hX0 : 0 < X := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hM0.le
    linarith only [this, x1, hN0]
  -- `nl` and `dl`
  have hn' : |N - n| ≤ 1001 / 1000 / 2 ^ 52 * N := by
    rw [RndM, abs_of_pos hN0] at hn; rw [abs_sub_comm]; linarith only [hn, hN]
  have hD' : |M - D| ≤ 1001 / 1000 / 2 ^ 52 * M := by
    rw [RndM, abs_of_pos hM0] at hD; rw [abs_sub_comm]; linarith only [hD, hM]
  obtain ⟨en, bn⟩ := hnl.abs_le hn'
  obtain ⟨ed, bd⟩ := hdl.abs_le hD'
  have bXdl : |X * dl| ≤ 1003 / 1000 / 2 ^ 52 * N := by
    rw [abs_mul, abs_of_pos hX0]
    have := mul_le_mul_of_nonneg_left (show |dl| ≤ 1002 / 1000 / 2 ^ 52 * M by
      linarith only [bd, hM]) hX0.le
    linarith only [this, x2, hN0]
  have bXe : |X * (dl - (M - D))| ≤ 1003 / 1000 / 2 ^ 104 * N := by
    rw [abs_mul, abs_of_pos hX0]
    have := mul_le_mul_of_nonneg_left (show |dl - (M - D)| ≤ 1002 / 1000 / 2 ^ 104 * M by
      linarith only [ed, hM]) hX0.le
    linarith only [this, x2, hN0]
  -- `r1`, `r2`, `s`
  rw [show -X * D + n = n - X * D by ring] at h1
  obtain ⟨e1, b1⟩ := h1.abs_le k2
  have b2' : |-X * dl + nl| ≤ 2006 / 1000 / 2 ^ 52 * N := by
    rw [show -X * dl + nl = nl - X * dl by ring]
    have := abs_sub nl (X * dl); linarith only [this, bn, bXdl, hN]
  obtain ⟨e2, b2⟩ := h2.abs_le b2'
  have b3' : |r1 + r2| ≤ 302 / 100 / 2 ^ 52 * N := by
    have := abs_add_le r1 r2; linarith only [this, b1, b2, hN]
  obtain ⟨e3, b3⟩ := hs.abs_le b3'
  have es : |s - (N - X * M)| ≤ 81 / 10 / 2 ^ 104 * N := by
    have e : s - (N - X * M) = (s - (r1 + r2)) + (r1 - (n - X * D)) + (r2 - (-X * dl + nl)) +
        (nl - (N - n)) - X * (dl - (M - D)) := by ring
    rw [e]
    have a1 := abs_sub ((s - (r1 + r2)) + (r1 - (n - X * D)) + (r2 - (-X * dl + nl)) +
        (nl - (N - n))) (X * (dl - (M - D)))
    have a2 := abs_add_le ((s - (r1 + r2)) + (r1 - (n - X * D)) + (r2 - (-X * dl + nl)))
      (nl - (N - n))
    have a3 := abs_add_le ((s - (r1 + r2)) + (r1 - (n - X * D))) (r2 - (-X * dl + nl))
    have a4 := abs_add_le (s - (r1 + r2)) (r1 - (n - X * D))
    linarith only [a1, a2, a3, a4, e1, e2, e3, en, bXe, hN]
  have bs : |s| ≤ 303 / 100 / 2 ^ 52 * N := by linarith only [b3, hN]
  -- `c` and `T`, times `M`
  obtain ⟨c1, c2⟩ := abs_le.1 k3
  have hcM : |c * M| ≤ 1001 / 1000 := by
    rw [abs_le]; constructor <;> linarith only [c1, c2]
  have hTM : |(T - s * c) * M| ≤ 304 / 100 / 2 ^ 104 * N := by
    rw [abs_mul, abs_of_pos hM0]
    have h1 := mul_le_mul_of_nonneg_right hT hM0.le
    have e : (|s * c| / 2 ^ 52 + 1 / 2 ^ 199) * M = |s| * |c * M| / 2 ^ 52 + M / 2 ^ 199 := by
      rw [abs_mul, abs_mul, abs_of_pos hM0]; ring
    rw [e] at h1
    have h2 := mul_le_mul bs hcM (abs_nonneg _) (by positivity)
    linarith only [h1, h2, hN, hNM]
  have hE : |(X + T) * M - N| ≤ 25 / 2 ^ 104 * N := by
    have e : (X + T) * M - N = (T - s * c) * M + s * (c * M - 1) + (s - (N - X * M)) := by ring
    rw [e]
    have a1 := abs_add_le ((T - s * c) * M + s * (c * M - 1)) (s - (N - X * M))
    have a2 := abs_add_le ((T - s * c) * M) (s * (c * M - 1))
    rw [abs_mul s] at a2
    have h2 := mul_le_mul bs k3 (abs_nonneg _) (by positivity)
    linarith only [a1, a2, h2, hTM, es, hN0]
  have bTM : |T| * M ≤ 312 / 100 / 2 ^ 52 * N := by
    have e : T * M = ((X + T) * M - N) - (X * M - N) := by ring
    have a := abs_sub ((X + T) * M - N) (X * M - N)
    rw [← e, abs_mul, abs_of_pos hM0] at a
    linarith only [a, hE, k1, hN0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hM0]; linarith only [x1, hN0]
  · rw [← mul_div_assoc, le_div_iff₀ hM0]; linarith only [x2, hN0]
  · refine le_of_mul_le_mul_right ?_ hM0
    linarith only [bTM, x1, hN0]
  · have e : X + T - N / M = ((X + T) * M - N) / M := by field_simp
    rw [e, abs_div, abs_of_pos hM0, div_le_iff₀ hM0,
      show N / M / 2 ^ 98 * M = N / 2 ^ 98 by field_simp]
    linarith only [hE, hN0]

end Mathri.Asinh
