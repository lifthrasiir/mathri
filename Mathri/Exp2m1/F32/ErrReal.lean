/-
The error analysis of the binary32 `exp2m1` kernel (`Mathri.Exp2m1.mainM`) on real numbers, every
operation rounded in any mode (within `2^-52·|z| + 2^-1074` of its exact result `z`).

With `X = a + r`, `|r| ≤ 1/64`, `1/128 ≤ |X|`, `-26 ≤ X`, `G = 2^a`, `F = 2^X - 1` and
`Q = 2^r - 1`: from a table `th + tl` within `2^-98·G` of `G`, `|tl| ≤ 2^-52·th`, and `q` within
`2·2^-52·|r|` of `Q`,

    hi = th - 1,  p = th·q,  lo = p + tl,  y = hi + lo        (each rounded)

is within `2^-47·|F|` of `F` (`main_real`). The cancellation of `th - 1` against `th·q` costs
little: away from `0`, `2^X ≤ 190·|F|` (`Mathri.Exp2m1.two_rpow_le_abs_sub_one`), so `|r|·2^X`,
`|G - 1|` and `G·|Q|` are all a few `|F|`.
-/
module

public import Mathri.Exp2m1.Real

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.Real

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The main path on real numbers.** -/
theorem main_real {X a r G th tl q hi p lo y : ℝ} (hX : 1 / 128 ≤ |X|) (hXlo : -26 ≤ X)
    (hXa : X = a + r) (hr : |r| ≤ 1 / 64) (hG : G = (2 : ℝ) ^ a)
    (hT : |th + tl - G| ≤ G / 2 ^ 98) (htl : |tl| ≤ th / 2 ^ 52) (hth0 : 0 < th)
    (hq : |q - ((2 : ℝ) ^ r - 1)| ≤ 2 / 2 ^ 52 * |r|)
    (ehi : |hi - (th - 1)| ≤ 1 / 2 ^ 52 * |th - 1| + 1 / 2 ^ 1074)
    (ep : |p - th * q| ≤ 1 / 2 ^ 52 * |th * q| + 1 / 2 ^ 1074)
    (elo : |lo - (p + tl)| ≤ 1 / 2 ^ 52 * |p + tl| + 1 / 2 ^ 1074)
    (ey : |y - (hi + lo)| ≤ 1 / 2 ^ 52 * |hi + lo| + 1 / 2 ^ 1074) :
    |y - ((2 : ℝ) ^ X - 1)| ≤ 1 / 2 ^ 47 * |(2 : ℝ) ^ X - 1| := by
  set F := (2 : ℝ) ^ X - 1 with hFd
  set Q := (2 : ℝ) ^ r - 1 with hQd
  set A := |F| with hAd
  set E := (2 : ℝ) ^ X with hEd
  have hE0 : 0 < E := two_rpow_pos X
  have hB : E ≤ 190 * A := two_rpow_le_abs_sub_one hX
  have hA0 : 0 < A := by linarith only [hB, hE0]
  have hr0 := abs_nonneg r
  -- |r|·2^X ≤ 2.97·A
  have hrE : |r| * E ≤ 297 / 100 * A := by
    have : |r| * E ≤ 1 / 64 * E := mul_le_mul_of_nonneg_right hr hE0.le
    linarith only [hA0, hAd, this, hB]
  -- G = 2^X·2^(-r)
  have hGE : G = E * (2 : ℝ) ^ (-r) := by
    rw [hG, hEd, ← two_rpow_add]; congr 1; linarith only [hA0, hAd, hXa]
  have hr' : |-r| ≤ 1 / 64 := by rw [abs_neg]; exact hr
  obtain ⟨hm1, hm2⟩ := two_rpow_small hr'
  have hmr := abs_two_rpow_sub_one_le hr'
  rw [abs_neg] at hmr
  have hG0 : 0 < G := by rw [hG]; exact two_rpow_pos a
  have hGE1 : G ≤ 1012 / 1000 * E := by
    rw [hGE]; exact mul_le_mul_of_nonneg_left hm2 hE0.le |>.trans (le_of_eq (by ring))
  -- |G - 2^X| ≤ 0.71·|r|·2^X
  have hGX : |G - E| ≤ 71 / 100 * (|r| * E) := by
    rw [hGE, show E * (2 : ℝ) ^ (-r) - E = E * ((2 : ℝ) ^ (-r) - 1) by ring, abs_mul,
      abs_of_pos hE0]
    have := mul_le_mul_of_nonneg_left hmr hE0.le
    linarith only [hA0, hAd, this]
  have hG1 : |G - 1| ≤ 312 / 100 * A := by
    have e : G - 1 = (G - E) + F := by rw [hFd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hA0, hAd, hGX, hrE]
  have hQ : |Q| ≤ 71 / 100 * |r| := abs_two_rpow_sub_one_le hr
  have hGr : G * |r| ≤ 301 / 100 * A := by
    have := mul_le_mul_of_nonneg_right hGE1 hr0
    linarith only [hA0, hAd, this, hrE]
  -- th close to G
  have hth1 : th ≤ G * (1 + 1 / 2 ^ 50) := by
    have h1 := (abs_le.1 hT).2
    have h2 := (abs_le.1 htl).1
    nlinarith only [hA0, hAd, h1, h2, hG0, hth0]
  have hthG : |th - G| ≤ G / 2 ^ 51 := by
    have e : th - G = (th + tl - G) - tl := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    have : th / 2 ^ 52 ≤ G * (1 + 1 / 2 ^ 50) / 2 ^ 52 := by
      exact div_le_div_of_nonneg_right hth1 (by positivity)
    nlinarith only [hA0, hAd, hT, htl, this, hG0]
  have hGA : G ≤ 193 * A := by linarith only [hA0, hAd, hGE1, hB]
  have hth1A : |th - 1| ≤ 313 / 100 * A := by
    have e : th - 1 = (th - G) + (G - 1) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : G / 2 ^ 51 ≤ 193 * A / 2 ^ 51 := div_le_div_of_nonneg_right hGA (by positivity)
    nlinarith only [hA0, hAd, hthG, hG1, this, hA0]
  -- q, th·q
  have hq1 : |q| ≤ 711 / 1000 * |r| := by
    have e : q = (q - Q) + Q := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    nlinarith only [hA0, hAd, hq, hQ, hr0]
  have hthr : th * |r| ≤ 302 / 100 * A := by
    have := mul_le_mul_of_nonneg_right hth1 hr0
    nlinarith only [hA0, hAd, this, hGr, hr0, hA0]
  have hthq : |th * q| ≤ 215 / 100 * A := by
    rw [abs_mul, abs_of_pos hth0]
    have := mul_le_mul_of_nonneg_left hq1 hth0.le
    nlinarith only [hA0, hAd, this, hthr]
  have hη : 1 / 2 ^ 1074 ≤ A / 2 ^ 1000 := by
    have h26 : (2 : ℝ) ^ (-26 : ℝ) ≤ E := two_rpow_le hXlo
    have : (2 : ℝ) ^ (-26 : ℝ) = 1 / 2 ^ 26 := by
      rw [show (-26 : ℝ) = ((-26 : ℤ) : ℝ) by norm_num, two_rpow_int]; norm_num
    rw [this] at h26
    have : 1 / 2 ^ 26 / 190 ≤ A := by linarith only [hA0, hAd, h26, hB]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 26 / 190 / 2 ^ 1000 := by norm_num
    have h3 : 1 / 2 ^ 26 / 190 / 2 ^ 1000 ≤ A / 2 ^ 1000 :=
      div_le_div_of_nonneg_right this (by positivity)
    linarith only [hA0, hAd, h2, h3]
  have hp : |p| ≤ 216 / 100 * A := by
    have : 1 / 2 ^ 52 * |th * q| ≤ 1 / 2 ^ 52 * (215 / 100 * A) :=
      mul_le_mul_of_nonneg_left hthq (by norm_num)
    have := abs_sub_abs_le_abs_sub p (th * q)
    nlinarith only [hA0, hAd, ep, this, hthq, hη, hA0]
  have htlA : |tl| ≤ A / 2 ^ 40 := by
    have : th / 2 ^ 52 ≤ G * (1 + 1 / 2 ^ 50) / 2 ^ 52 :=
      div_le_div_of_nonneg_right hth1 (by positivity)
    nlinarith only [hA0, hAd, htl, this, hGA, hA0]
  have hptl : |p + tl| ≤ 217 / 100 * A := by
    refine (abs_add_le _ _).trans ?_; nlinarith only [hA0, hAd, hp, htlA, hA0]
  -- the exact part: (th - 1) + tl + th·Q against F = (G - 1) + G·Q
  have hGQ : G * |Q| ≤ 215 / 100 * A := by
    have := mul_le_mul_of_nonneg_left hQ hG0.le
    nlinarith only [hA0, hAd, this, hGr]
  have hex : |(th - 1) + tl + th * Q - F| ≤ 5 / 2 ^ 52 * A := by
    have hFG : F = (G - 1) + G * Q := by
      rw [hFd, hQd, hEd, hGE]
      have : (2 : ℝ) ^ (-r) * 2 ^ r = 1 := by rw [← two_rpow_add, neg_add_cancel, Real.rpow_zero]
      linear_combination (-(2 : ℝ) ^ X) * this
    have e : (th - 1) + tl + th * Q - F = (th + tl - G) + (th - G) * Q := by rw [hFG]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 : |th - G| * |Q| ≤ G / 2 ^ 51 * |Q| := mul_le_mul_of_nonneg_right hthG (abs_nonneg _)
    have h2' : G / 2 ^ 51 * |Q| = G * |Q| / 2 ^ 51 := by ring
    have h3 : G / 2 ^ 98 ≤ 193 * A / 2 ^ 98 := div_le_div_of_nonneg_right hGA (by positivity)
    have h4 : G * |Q| / 2 ^ 51 ≤ 215 / 100 * A / 2 ^ 51 := div_le_div_of_nonneg_right hGQ (by positivity)
    nlinarith only [hA0, hAd, hT, h2, h2', h3, h4, hA0]
  have hqQ : th * |q - Q| ≤ 2 / 2 ^ 52 * (302 / 100 * A) := by
    have := mul_le_mul_of_nonneg_left hq hth0.le
    have h2 : th * (2 / 2 ^ 52 * |r|) = 2 / 2 ^ 52 * (th * |r|) := by ring
    rw [h2] at this
    have h3 : 2 / 2 ^ 52 * (th * |r|) ≤ 2 / 2 ^ 52 * (302 / 100 * A) :=
      mul_le_mul_of_nonneg_left hthr (by norm_num)
    linarith only [hA0, hAd, this, h3]
  -- everything but the last rounding
  have hrest : |hi + lo - F| ≤ 1 / 2 ^ 52 * (313 / 100 * A) + 1 / 2 ^ 52 * (217 / 100 * A) +
      1 / 2 ^ 52 * (215 / 100 * A) + 2 / 2 ^ 52 * (302 / 100 * A) + 5 / 2 ^ 52 * A + 3 * (A / 2 ^ 1000) := by
    have e : hi + lo - F = (hi - (th - 1)) + (lo - (p + tl)) + (p - th * q) + th * (q - Q) +
        ((th - 1) + tl + th * Q - F) := by ring
    rw [e]
    have a1 := abs_add_le ((hi - (th - 1)) + (lo - (p + tl)) + (p - th * q) + th * (q - Q))
      ((th - 1) + tl + th * Q - F)
    have a2 := abs_add_le ((hi - (th - 1)) + (lo - (p + tl)) + (p - th * q)) (th * (q - Q))
    have a3 := abs_add_le ((hi - (th - 1)) + (lo - (p + tl))) (p - th * q)
    have a4 := abs_add_le (hi - (th - 1)) (lo - (p + tl))
    have a5 : |th * (q - Q)| = th * |q - Q| := by rw [abs_mul, abs_of_pos hth0]
    have b1 : 1 / 2 ^ 52 * |th - 1| ≤ 1 / 2 ^ 52 * (313 / 100 * A) :=
      mul_le_mul_of_nonneg_left hth1A (by norm_num)
    have b2 : 1 / 2 ^ 52 * |p + tl| ≤ 1 / 2 ^ 52 * (217 / 100 * A) :=
      mul_le_mul_of_nonneg_left hptl (by norm_num)
    have b3 : 1 / 2 ^ 52 * |th * q| ≤ 1 / 2 ^ 52 * (215 / 100 * A) :=
      mul_le_mul_of_nonneg_left hthq (by norm_num)
    linarith only [hA0, hAd, a1, a2, a3, a4, a5, b1, b2, b3, ehi, elo, ep, hqQ, hex, hη]
  have hsum : |hi + lo| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub (hi + lo) F
    nlinarith only [hA0, hAd, this, hrest, hA0]
  have e : y - F = (y - (hi + lo)) + (hi + lo - F) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have b : 1 / 2 ^ 52 * |hi + lo| ≤ 1 / 2 ^ 52 * (2 * A) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  nlinarith only [hA0, hAd, ey, b, hrest, hη, hA0]

/-- **The scaled table**: from `h + l` within `2^-100·(h + l)` of `T`, `|l| ≤ 2^-53·h`, and `tl` the
rounding of `l·s`, `h·s + tl` is within `2^-98·T·s` of `T·s` and `|tl| ≤ 2^-52·h·s`. -/
theorem tab_real {h l T s tl : ℝ} (hs : 0 < s) (h1 : 1 ≤ h) (hl : |l| ≤ h / 2 ^ 53)
    (hhl : |h + l - T| ≤ (h + l) / 2 ^ 100)
    (etl : |tl - l * s| ≤ 1 / 2 ^ 52 * |l * s| + 1 / 2 ^ 1074)
    (hη : 1 / 2 ^ 1074 ≤ s / 2 ^ 1000) :
    |h * s + tl - T * s| ≤ T * s / 2 ^ 98 ∧ |tl| ≤ h * s / 2 ^ 52 := by
  have hl' := abs_le.1 hl
  have hhl' := abs_le.1 hhl
  have hT1 : h / 2 ≤ T := by linarith only [hhl'.2, hl'.1, h1]
  have hT2 : h + l ≤ 2 * T := by linarith only [hhl'.2, hl'.1, h1]
  have hls : |l * s| ≤ h * s / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos hs]
    have := mul_le_mul_of_nonneg_right hl hs.le
    linarith only [this]
  have hsη : 1 / 2 ^ 1074 ≤ h * s / 2 ^ 1000 := by
    have : s / 2 ^ 1000 ≤ h * s / 2 ^ 1000 :=
      div_le_div_of_nonneg_right (by nlinarith only [h1, hs]) (by positivity)
    linarith only [hη, this]
  constructor
  · have e : h * s + tl - T * s = (h + l - T) * s + (tl - l * s) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hs]
    have a1 : |h + l - T| * s ≤ (h + l) / 2 ^ 100 * s := mul_le_mul_of_nonneg_right hhl hs.le
    have a2 : (h + l) / 2 ^ 100 * s ≤ 2 * T * s / 2 ^ 100 := by
      have := mul_le_mul_of_nonneg_right hT2 hs.le
      have e1 : (h + l) / 2 ^ 100 * s = (h + l) * s / 2 ^ 100 := by ring
      rw [e1]; exact div_le_div_of_nonneg_right this (by positivity)
    have a3 : 1 / 2 ^ 52 * |l * s| ≤ 1 / 2 ^ 52 * (h * s / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hls (by norm_num)
    have hTs : h * s ≤ 2 * T * s := by nlinarith only [hT1, hs]
    nlinarith only [a1, a2, a3, etl, hsη, hTs, hs, h1]
  · have := abs_sub_abs_le_abs_sub tl (l * s)
    have a3 : 1 / 2 ^ 52 * |l * s| ≤ 1 / 2 ^ 52 * (h * s / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hls (by norm_num)
    have hp : 0 < h * s := by nlinarith only [h1, hs]
    nlinarith only [this, etl, hls, a3, hsη, hp]

end Mathri.Exp2m1
