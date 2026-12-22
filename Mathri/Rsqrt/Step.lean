/-
One Newton step for `1/√x` on reals (`step_err`), for any format: from a seed `y` with `x·y²` in
`[a, b]`, the step `y·(c1 - x·y²/2)`, computed within `d` in its factor, is within `e + √b·d` of
`1/√x` relatively, when `√u·(c1 - u/2)` is within `e` of `1` on `[a, b]` (`hg`). Shared by the
binary32 and binary64 bit-trick programs.
-/
module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Rsqrt

/-- **One Newton step**, on reals: `y·r` is within `(e + √b·d)/√X` of `1/√X`. -/
theorem step_err {X y r c1 a b e d : ℝ} (hX : 0 < X) (hy : 0 < y)
    (hu1 : a ≤ X * y ^ 2) (hu2 : X * y ^ 2 ≤ b)
    (hg : ∀ u : ℝ, a ≤ u → u ≤ b → |Real.sqrt u * (c1 - u / 2) - 1| ≤ e)
    (hr : |r - (c1 - X * y ^ 2 / 2)| ≤ d) :
    |y * r - (Real.sqrt X)⁻¹| ≤ (e + Real.sqrt b * d) * (Real.sqrt X)⁻¹ := by
  set q := c1 - X * y ^ 2 / 2 with hq
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hs : Real.sqrt (X * y ^ 2) = y * Real.sqrt X := by
    rw [Real.sqrt_mul hX.le, Real.sqrt_sq hy.le, mul_comm]
  have hgs := hg _ hu1 hu2
  rw [hs] at hgs
  have hsb : y * Real.sqrt X ≤ Real.sqrt b := by
    rw [← hs]; exact Real.sqrt_le_sqrt hu2
  have hd : 0 ≤ d := (abs_nonneg _).trans hr
  have e1 : y * r - (Real.sqrt X)⁻¹ =
      (Real.sqrt X)⁻¹ * ((y * Real.sqrt X * q - 1) + y * Real.sqrt X * (r - q)) := by
    field_simp
    ring
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hsX), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hsX).le
  refine (abs_add_le _ _).trans ?_
  have h2 : |y * Real.sqrt X * (r - q)| ≤ Real.sqrt b * d := by
    rw [abs_mul, abs_of_pos (mul_pos hy hsX)]
    exact mul_le_mul hsb hr (abs_nonneg _) ((mul_pos hy hsX).le.trans hsb)
  linarith only [hgs, h2]

/-- A rounded `t` of `w`, with `w` within `ε` of `v`: `t` is within `ε + u·(|v| + ε) + η` of `v`. -/
theorem rnd_prop {t w v u η ε : ℝ} (hu : 0 ≤ u) (hw : |w - v| ≤ ε) (ht : |t - w| ≤ u * |w| + η) :
    |t - v| ≤ ε + u * (|v| + ε) + η := by
  have h1 : |w| ≤ |v| + ε := by
    have := abs_sub_abs_le_abs_sub w v
    linarith only [this, hw]
  have h2 : u * |w| ≤ u * (|v| + ε) := mul_le_mul_of_nonneg_left h1 hu
  have e : t - v = (t - w) + (w - v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ht, hw, h2]

/-- **The first roundings of the step**, on reals, without an FMA: `h ≈ X/2` and `t1 ≈ h·y`
(each within `u` relatively and `η` absolutely) give `t1·y` within `1.1u` of `P = X·y²/2`, for
`X·y²` in `[0.932, 1.07]`, `y ≤ Y`, `3η·Y² ≤ u/100`, `u ≤ 2^-20`. -/
theorem chain1 {X y h t1 u η Y : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20)
    (hη : 0 ≤ η) (hY1 : 1 ≤ Y) (hY : 3 * η * Y ^ 2 ≤ u / 100) (hy0 : 0 < y) (hyY : y ≤ Y)
    (hX : 0 < X) (hu0 : 233 / 250 ≤ X * y ^ 2) (hu0' : X * y ^ 2 ≤ 107 / 100)
    (e0 : |h - X / 2| ≤ u * |X / 2| + η) (e1 : |t1 - h * y| ≤ u * |h * y| + η) :
    |t1 * y - X * y ^ 2 / 2| ≤ 11 / 10 * u := by
  set A := X * y / 2 with hA
  set P := X * y ^ 2 / 2 with hP
  clear_value A P
  have hAy : A * y = P := by rw [hA, hP]; ring
  have hA0 : 0 < A := by rw [hA]; positivity
  have hP1 : 233 / 500 ≤ P := by rw [hP]; linarith only [hu0]
  have hP2 : P ≤ 107 / 200 := by rw [hP]; linarith only [hu0']
  have hP0 : 0 < P := by linarith only [hP1]
  have hy2 : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy0.le hyY 2
  have hy1 : y ≤ Y ^ 2 := by nlinarith only [hyY, hY1]
  have hηy2 : η * y ^ 2 ≤ η * Y ^ 2 := mul_le_mul_of_nonneg_left hy2 hη
  have hηy : η * y ≤ η * Y ^ 2 := mul_le_mul_of_nonneg_left hy1 hη
  have hηY : 0 ≤ η * Y ^ 2 := by positivity
  have s1 : |h * y - A| ≤ u * A + η * y := by
    have : h * y - A = y * (h - X / 2) := by rw [hA]; ring
    rw [this, abs_mul, abs_of_pos hy0]
    have h' : |h - X / 2| ≤ u * (X / 2) + η := by
      rwa [abs_of_pos (by positivity : (0 : ℝ) < X / 2)] at e0
    calc y * |h - X / 2| ≤ y * (u * (X / 2) + η) := mul_le_mul_of_nonneg_left h' hy0.le
      _ = u * A + η * y := by rw [hA]; ring
  have s2 := rnd_prop hu s1 e1
  rw [abs_of_pos hA0] at s2
  have s3 : |t1 * y - P| ≤ y * ((u * A + η * y) + u * (A + (u * A + η * y)) + η) := by
    have : t1 * y - P = y * (t1 - A) := by rw [← hAy]; ring
    rw [this, abs_mul, abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_left s2 hy0.le
  have e3' : y * ((u * A + η * y) + u * (A + (u * A + η * y)) + η) =
      2 * u * P + u * u * P + η * y ^ 2 * (1 + u) + η * y := by
    rw [← hAy]; ring
  rw [e3'] at s3
  have huu : u * u ≤ u / 1000000 := by
    have h1 : u * u ≤ u * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left (hu1.trans (by norm_num)) hu
    linarith only [h1]
  have huP : u * P ≤ u * (107 / 200) := mul_le_mul_of_nonneg_left hP2 hu
  have huuP : u * u * P ≤ u * u := by
    have : P ≤ 1 := by linarith only [hP2]
    nlinarith only [this, mul_nonneg hu hu]
  have h1 : η * y ^ 2 * (1 + u) ≤ 2 * (η * Y ^ 2) := by
    have : (1 + u) ≤ 2 := by linarith only [hu1, hu, (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)]
    nlinarith only [hηy2, hη, hu, this, mul_nonneg hη (sq_nonneg y)]
  have h2 : 2 * u * P = 2 * (u * P) := by ring
  refine s3.trans ?_
  linarith only [h1, hηy, hY, huu, huP, huuP, hu, h2]

/-- **The third rounding of the step**: `t2 ≈ t1·y` within `u` relatively and `η` absolutely, with
`t1·y` within `1.1u` of `P = X·y²/2 ∈ [0.466, 0.535]`, gives `t2` within `1.7u` of `P`, and
`c1 - t2` within `1.05` in absolute value, for `3/2 ≤ c1 ≤ 3/2 + 2^-10`. -/
theorem chain2 {P t1y t2 c1 u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) (hη : η ≤ u / 300)
    (hc0 : 3 / 2 ≤ c1) (hc1 : c1 ≤ 3 / 2 + 1 / 2 ^ 10)
    (hP1 : 233 / 500 ≤ P) (hP2 : P ≤ 107 / 200) (s3 : |t1y - P| ≤ 11 / 10 * u)
    (e2 : |t2 - t1y| ≤ u * |t1y| + η) :
    |t2 - P| ≤ 17 / 10 * u ∧ |c1 - t2| ≤ 21 / 20 := by
  have s4 := rnd_prop hu s3 e2
  rw [abs_of_pos (by linarith only [hP1] : (0 : ℝ) < P)] at s4
  have huu : u * u ≤ u / 1000000 := by
    have h1 : u * u ≤ u * (1 / 1000000) :=
      mul_le_mul_of_nonneg_left (hu1.trans (by norm_num)) hu
    linarith only [h1]
  have h1 : u * (P + 11 / 10 * u) ≤ u * (107 / 200 + 11 / 10 * u) :=
    mul_le_mul_of_nonneg_left (by linarith only [hP2]) hu
  have h2 : 11 / 10 * u + u * (P + 11 / 10 * u) ≤ 17 / 10 * u - η := by
    have : u * (P + 11 / 10 * u) = u * P + 11 / 10 * (u * u) := by ring
    have h3 : u * P ≤ u * (107 / 200) := mul_le_mul_of_nonneg_left hP2 hu
    linarith only [this, h3, huu, hη, hu]
  have hε : |t2 - P| ≤ 17 / 10 * u := by
    have hP0 : (0 : ℝ) < P := by linarith only [hP1]
    have h5 : u * (|P| + |t1y - P|) ≤ u * (P + 11 / 10 * u) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_pos hP0]; linarith only [s3]) hu
    linarith only [s4, h2, s3, h5, hη, hu]
  refine ⟨hε, ?_⟩
  have hh : c1 - t2 = (c1 - P) - (t2 - P) := by ring
  rw [hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by linarith only [hc0, hP2] : (0 : ℝ) < c1 - P)]
  have : 17 / 10 * u ≤ 1 / 100 := by
    have : u ≤ 1 / 2 ^ 20 := hu1
    norm_num at this ⊢; linarith only [this]
  linarith only [hc1, hP1, hε, this, (by norm_num : (1 : ℝ) / 2 ^ 10 ≤ 1 / 1000)]

/-- **The last rounding of the step**: `r ≈ c1 - t2`, with `t2` within `1.7u` of `P ∈ [0.466,
0.535]` and `c1 - t2` below `1.05`, gives `r` within `3u` of `c1 - P`. -/
theorem chain3 {P t2 r c1 u η : ℝ} (hu : 0 ≤ u) (hη : η ≤ u / 300)
    (hct : |c1 - t2| ≤ 21 / 20) (s4 : |t2 - P| ≤ 17 / 10 * u)
    (e3 : |r - (c1 - t2)| ≤ u * |c1 - t2| + η) :
    |r - (c1 - P)| ≤ 3 * u := by
  have hh : r - (c1 - P) = (r - (c1 - t2)) + (P - t2) := by ring
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  have h1 : |P - t2| ≤ 17 / 10 * u := by rw [abs_sub_comm]; exact s4
  have hu3 : u * |c1 - t2| ≤ u * (21 / 20) := mul_le_mul_of_nonneg_left hct hu
  linarith only [e3, h1, hu3, hη, hu]

/-- `(√u·(c1 - u/2))²` on `[0.932, 1.07]`, for `c1 = 3/2 + 7408/2^23` (the word `0x3fc01cf0`). -/
private theorem g_sq (u : ℝ) (h1 : 233 / 250 ≤ u) (h2 : u ≤ 107 / 100) :
    (1 - 93 / 100000) ^ 2 ≤ u * (3 / 2 + 7408 / 8388608 - u / 2) ^ 2 ∧
      u * (3 / 2 + 7408 / 8388608 - u / 2) ^ 2 ≤ (1 + 93 / 100000) ^ 2 := by
  have a1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have a2 := mul_nonneg a1 (sub_nonneg.2 h2)
  have a3 := mul_nonneg a1 (sub_nonneg.2 h1)
  constructor
  · nlinarith only [a1, sq_nonneg (u - 1), a2, a3]
  · nlinarith only [a1, sq_nonneg (u - 1), a2, a3]

/-- **The Newton factor of the bit-trick seeds**: `√u·(c1 - u/2)` is within `0.00093` of `1` on
`u ∈ [0.932, 1.07]`, for `c1 = 3/2 + 7408/2^23`. -/
theorem g_bound (u : ℝ) (h1 : 233 / 250 ≤ u) (h2 : u ≤ 107 / 100) :
    |Real.sqrt u * (3 / 2 + 7408 / 8388608 - u / 2) - 1| ≤ 93 / 100000 := by
  obtain ⟨hl, hh⟩ := g_sq u h1 h2
  have hu0 : 0 ≤ u := by linarith only [h1]
  have hq : 0 ≤ 3 / 2 + 7408 / 8388608 - u / 2 := by linarith only [h2]
  have hv : 0 ≤ Real.sqrt u * (3 / 2 + 7408 / 8388608 - u / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) hq
  have hsq : (Real.sqrt u * (3 / 2 + 7408 / 8388608 - u / 2)) ^ 2 =
      u * (3 / 2 + 7408 / 8388608 - u / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu0]
  rw [← hsq] at hl hh
  rw [abs_le]
  constructor
  · have := (pow_le_pow_iff_left₀ (by norm_num) hv (two_ne_zero)).1 hl
    linarith only [this]
  · have := (pow_le_pow_iff_left₀ hv (by norm_num) (two_ne_zero)).1 hh
    linarith only [this]

end Mathri.Rsqrt
