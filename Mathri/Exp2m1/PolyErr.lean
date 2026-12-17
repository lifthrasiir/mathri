/-
The rounding errors of the binary32 `exp2m1` polynomials on real numbers, every operation within
`2u·|z| + 2η` of its exact result (any rounding mode, `Mathri.F64.roundAtM_err`):

* `p2_real`: Horner's `P2(z) = c2 + z·(c3 + … + z·c7)` within `2^-54` of the exact one, for
  `|z| ≤ 1/64`;
* `q_real`: `q = z·(c1 + z·P2)` within `1.5·2^-52·|z|` of the exact one; with the approximation
  (`Mathri.Exp2m1.poly7_approx`) within `2·2^-52·|z|` of `2^z - 1` (`q_err`);
* `tiny_real`: `y = d·c1h + d·(c1l + d·P2)` (the first product exact) within `2^-51·|2^d - 1|`
  of `2^d - 1`, for `|d| ≤ 1/128`.

The last rounding of `q` and those of the tiny path are absolute in `η`: they need `2η` below
`|z|·2^-900`, which holds for a nonzero binary32 and for a nonzero multiple of `2^-30`.
-/
module

public import Mathri.Exp2m1.Real
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64

set_option exponentiation.threshold 2000

/-- A product `m ≈ r·a` with `a` within `e` of `A`. -/
private theorem horner_mul {U H r a A m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hA : |A| ≤ B) (hm : |m - r * a| ≤ U * |r * a| + H) :
    |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]
    have : |a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub a A; linarith only [this, ha, hA]
    exact mul_le_mul hr this (abs_nonneg _) hR
  have h3 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - r * A = (m - r * a) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

/-- A sum `a ≈ c + m` with `m` within `e` of `M`. -/
private theorem horner_add {U H c m M a e B : ℝ} (hU : 0 ≤ U) (hm : |m - M| ≤ e) (hcM : |c + M| ≤ B)
    (ha : |a - (c + m)| ≤ U * |c + m| + H) :
    |a - (c + M)| ≤ e + U * (B + e) + H := by
  have h2 : |c + m| ≤ B + e := by
    have e' : c + m = (c + M) + (m - M) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hm, hcM])
  have h3 : U * |c + m| ≤ U * (B + e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : a - (c + M) = (a - (c + m)) + (m - M) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [ha, hm, h3]

/-- `P2(z) = c2 + z·(c3 + z·(c4 + z·(c5 + z·(c6 + z·c7))))`. -/
def p2R (c2 c3 c4 c5 c6 c7 z : ℝ) : ℝ := c2 + z * (c3 + z * (c4 + z * (c5 + z * (c6 + z * c7))))

theorem poly7_eq (c1 c2 c3 c4 c5 c6 c7 z : ℝ) :
    poly7 c1 c2 c3 c4 c5 c6 c7 z = c1 + z * p2R c2 c3 c4 c5 c6 c7 z := rfl

/-- The size of `P2` on `|z| ≤ 1/64`. -/
theorem p2R_le {z c2 c3 c4 c5 c6 c7 : ℝ} (hz : |z| ≤ 1 / 64) (hc2 : |c2| ≤ 961 / 4000)
    (hc3 : |c3| ≤ 1 / 16) (hc4 : |c4| ≤ 1 / 100) (hc5 : |c5| ≤ 1 / 500) (hc6 : |c6| ≤ 1 / 5000)
    (hc7 : |c7| ≤ 1 / 50000) : |p2R c2 c3 c4 c5 c6 c7 z| ≤ 1 / 4 + 1 / 2 ^ 10 := by
  have b7 : |z * c7| ≤ 1 / 64 * (1 / 50000) := pm hz hc7
  have b6 : |c6 + z * c7| ≤ 1 / 5000 + 1 / 64 * (1 / 50000) :=
    (abs_add_le _ _).trans (by linarith only [hc6, b7])
  have b5 : |c5 + z * (c6 + z * c7)| ≤ 1 / 500 + 1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000)) :=
    (abs_add_le _ _).trans (by have := pm hz b6; linarith only [hc5, this])
  have b4 := (abs_add_le c4 _).trans (by have := pm hz b5; linarith only [hc4, this] :
    |c4| + |z * (c5 + z * (c6 + z * c7))| ≤ 1 / 100 + 1 / 64 * (1 / 500 + 1 / 64 * (1 / 5000 +
      1 / 64 * (1 / 50000))))
  have b3 := (abs_add_le c3 _).trans (by have := pm hz b4; linarith only [hc3, this] :
    |c3| + |z * (c4 + z * (c5 + z * (c6 + z * c7)))| ≤ 1 / 16 + 1 / 64 * (1 / 100 + 1 / 64 *
      (1 / 500 + 1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000)))))
  have b2 := (abs_add_le c2 _).trans (by have := pm hz b3; linarith only [hc2, this] :
    |c2| + |z * (c3 + z * (c4 + z * (c5 + z * (c6 + z * c7))))| ≤ 961 / 4000 + 1 / 64 * (1 / 16 +
      1 / 64 * (1 / 100 + 1 / 64 * (1 / 500 + 1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000))))))
  exact b2.trans (by norm_num)

/-- **Horner's `P2`** in any mode, on `|z| ≤ 1/64`: within `2^-54` of the exact one. -/
theorem p2_real {z c2 c3 c4 c5 c6 c7 m7 a6 m6 a5 m5 a4 m4 a3 m3 a2 : ℝ}
    (hz : |z| ≤ 1 / 64) (hc2 : |c2| ≤ 961 / 4000) (hc3 : |c3| ≤ 1 / 16) (hc4 : |c4| ≤ 1 / 100)
    (hc5 : |c5| ≤ 1 / 500) (hc6 : |c6| ≤ 1 / 5000) (hc7 : |c7| ≤ 1 / 50000)
    (em7 : |m7 - z * c7| ≤ 2 * u * |z * c7| + 2 * η)
    (ea6 : |a6 - (c6 + m7)| ≤ 2 * u * |c6 + m7| + 2 * η)
    (em6 : |m6 - z * a6| ≤ 2 * u * |z * a6| + 2 * η)
    (ea5 : |a5 - (c5 + m6)| ≤ 2 * u * |c5 + m6| + 2 * η)
    (em5 : |m5 - z * a5| ≤ 2 * u * |z * a5| + 2 * η)
    (ea4 : |a4 - (c4 + m5)| ≤ 2 * u * |c4 + m5| + 2 * η)
    (em4 : |m4 - z * a4| ≤ 2 * u * |z * a4| + 2 * η)
    (ea3 : |a3 - (c3 + m4)| ≤ 2 * u * |c3 + m4| + 2 * η)
    (em3 : |m3 - z * a3| ≤ 2 * u * |z * a3| + 2 * η)
    (ea2 : |a2 - (c2 + m3)| ≤ 2 * u * |c2 + m3| + 2 * η) :
    |a2 - p2R c2 c3 c4 c5 c6 c7 z| ≤ 1 / 2 ^ 54 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at em7 ea6 em6 ea5 em5 ea4 em4 ea3 em3 ea2
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  set P6 := c6 + z * c7 with hP6
  set P5 := c5 + z * P6 with hP5
  set P4 := c4 + z * P5 with hP4
  set P3 := c3 + z * P4 with hP3
  set P2 := c2 + z * P3 with hP2
  have b7 : |z * c7| ≤ 1 / 64 * (1 / 50000) := pm hz hc7
  have b6 : |P6| ≤ 1 / 5000 + 1 / 64 * (1 / 50000) :=
    (abs_add_le _ _).trans (by linarith only [hc6, b7])
  have b6' := pm hz b6
  have b5 : |P5| ≤ 1 / 500 + 1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000)) :=
    (abs_add_le _ _).trans (by linarith only [hc5, b6'])
  have b5' := pm hz b5
  have b4 : |P4| ≤ 1 / 100 + 1 / 64 * (1 / 500 + 1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000))) :=
    (abs_add_le _ _).trans (by linarith only [hc4, b5'])
  have b4' := pm hz b4
  have b3 : |P3| ≤ 1 / 16 + 1 / 64 * (1 / 100 + 1 / 64 * (1 / 500 + 1 / 64 * (1 / 5000 +
      1 / 64 * (1 / 50000)))) :=
    (abs_add_le _ _).trans (by linarith only [hc3, b4'])
  have b3' := pm hz b3
  have b2 : |P2| ≤ 961 / 4000 + 1 / 64 * (1 / 16 + 1 / 64 * (1 / 100 + 1 / 64 * (1 / 500 +
      1 / 64 * (1 / 5000 + 1 / 64 * (1 / 50000))))) :=
    (abs_add_le _ _).trans (by linarith only [hc2, b3'])
  have w : ∀ {a b : ℝ}, |a| ≤ 1 / 2 ^ 52 * b + 2 * η → |a| ≤ 1 / 2 ^ 52 * b + 1 / 2 ^ 1000 :=
    fun h => h.trans (add_le_add le_rfl hH)
  have s7 : |m7 - z * c7| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left b7 hU'
    have k : 1 / 2 ^ 52 * (1 / 64 * (1 / 50000)) + 1 / 2 ^ 1000 ≤ (1 : ℝ) / 2 ^ 70 := by norm_num
    linarith only [w em7, this, k]
  have s6 : |a6 - P6| ≤ 1 / 2 ^ 63 := (horner_add hU' s7 b6 (w ea6)).trans (by norm_num)
  have s6' : |m6 - z * P6| ≤ 1 / 2 ^ 68 := (horner_mul hU' hz s6 b6 (w em6)).trans (by norm_num)
  have s5 : |a5 - P5| ≤ 1 / 2 ^ 60 := (horner_add hU' s6' b5 (w ea5)).trans (by norm_num)
  have s5' : |m5 - z * P5| ≤ 1 / 2 ^ 65 := (horner_mul hU' hz s5 b5 (w em5)).trans (by norm_num)
  have s4 : |a4 - P4| ≤ 1 / 2 ^ 58 := (horner_add hU' s5' b4 (w ea4)).trans (by norm_num)
  have s4' : |m4 - z * P4| ≤ 1 / 2 ^ 63 := (horner_mul hU' hz s4 b4 (w em4)).trans (by norm_num)
  have s3 : |a3 - P3| ≤ 1 / 2 ^ 55 := (horner_add hU' s4' b3 (w ea3)).trans (by norm_num)
  have s3' : |m3 - z * P3| ≤ 1 / 2 ^ 60 := (horner_mul hU' hz s3 b3 (w em3)).trans (by norm_num)
  have e : p2R c2 c3 c4 c5 c6 c7 z = P2 := rfl
  rw [e]
  exact (horner_add hU' s3' b2 (w ea2)).trans (by norm_num)

/-- **`q = z·(c1 + z·P2)`** in any mode, from `P2` within `2^-54`: within `1.5·2^-52·|z|` of the
exact one, when the last product's `η` is below `|z|·2^-900`. -/
theorem q_real {z c1 P a t a1 q : ℝ} (hz : |z| ≤ 1 / 64) (hc1 : |c1| ≤ 7 / 10)
    (hP : |P| ≤ 1 / 4 + 1 / 2 ^ 10) (ha : |a - P| ≤ 1 / 2 ^ 54)
    (et : |t - z * a| ≤ 2 * u * |z * a| + 2 * η)
    (ea1 : |a1 - (c1 + t)| ≤ 2 * u * |c1 + t| + 2 * η)
    (eq : |q - z * a1| ≤ 2 * u * |z * a1| + |z| / 2 ^ 900) :
    |q - z * (c1 + z * P)| ≤ 3 / 2 / 2 ^ 52 * |z| := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at et ea1 eq
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have hz0 := abs_nonneg z
  have st := horner_mul hU' hz ha hP et
  have bt : |c1 + z * P| ≤ 7 / 10 + 1 / 64 * (1 / 4 + 1 / 2 ^ 10) :=
    (abs_add_le _ _).trans (by have := pm hz hP; linarith only [hc1, this])
  have s1 := horner_add hU' st bt ea1
  have hs1 : |a1 - (c1 + z * P)| ≤ 72 / 100 / 2 ^ 52 := by
    refine s1.trans ?_
    have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
    generalize 2 * η = H at hH hη0 ⊢
    norm_num
    linarith only [hH, hη0]
  have h1 : |z * a1 - z * (c1 + z * P)| ≤ |z| * (72 / 100 / 2 ^ 52) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hs1 hz0
  have hB : |a1| ≤ 71 / 100 := by
    have := abs_sub_abs_le_abs_sub a1 (c1 + z * P)
    have h' : (7 / 10 + 1 / 64 * (1 / 4 + 1 / 2 ^ 10) + 72 / 100 / 2 ^ 52 : ℝ) ≤ 71 / 100 := by
      norm_num
    linarith only [this, hs1, bt, h']
  have h2 : 1 / 2 ^ 52 * |z * a1| ≤ |z| * (1 / 2 ^ 52 * (71 / 100)) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hB hz0
    have e : 1 / 2 ^ 52 * (|z| * |a1|) = |z| * |a1| * (1 / 2 ^ 52) := by ring
    have e' : |z| * (1 / 2 ^ 52 * (71 / 100)) = |z| * (71 / 100) * (1 / 2 ^ 52) := by ring
    rw [e, e']; exact mul_le_mul_of_nonneg_right this (by norm_num)
  have e : q - z * (c1 + z * P) = (q - z * a1) + (z * a1 - z * (c1 + z * P)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have h3 : |z| * (72 / 100 / 2 ^ 52) + |z| * (1 / 2 ^ 52 * (71 / 100)) + |z| / 2 ^ 900 ≤
      3 / 2 / 2 ^ 52 * |z| := by
    have : (72 / 100 / 2 ^ 52 + 1 / 2 ^ 52 * (71 / 100) + 1 / 2 ^ 900 : ℝ) ≤ 3 / 2 / 2 ^ 52 := by
      norm_num
    have := mul_le_mul_of_nonneg_left this hz0
    linarith only [this]
  linarith only [eq, h1, h2, h3]

/-- **`q` against `2^z - 1`**: within `2·2^-52·|z|`, with the coefficients' check `Poly7OK` to
`2^-55`. -/
theorem q_err {c1 c2 c3 c4 c5 c6 c7 : ℚ} (h : Poly7OK c1 c2 c3 c4 c5 c6 c7 (1 / 2 ^ 55) = true)
    {z q : ℝ} (hz : |z| ≤ 1 / 64)
    (hq : |q - z * ((c1 : ℝ) + z * p2R c2 c3 c4 c5 c6 c7 z)| ≤ 3 / 2 / 2 ^ 52 * |z|) :
    |q - ((2 : ℝ) ^ z - 1)| ≤ 2 / 2 ^ 52 * |z| := by
  have ha := poly7_approx h hz
  rw [poly7_eq] at ha
  push_cast at ha
  have e : q - ((2 : ℝ) ^ z - 1) = (q - z * ((c1 : ℝ) + z * p2R c2 c3 c4 c5 c6 c7 z)) +
      (z * ((c1 : ℝ) + z * p2R c2 c3 c4 c5 c6 c7 z) - ((2 : ℝ) ^ z - 1)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hz0 := abs_nonneg z
  have : (1 / 2 ^ 55 + 1 / 2 ^ 60 : ℝ) * |z| ≤ 1 / 2 / 2 ^ 52 * |z| :=
    mul_le_mul_of_nonneg_right (by norm_num) hz0
  linarith only [hq, ha, this]

/-- **The tiny path's core** in any mode, on `|d| ≤ 1/128`: `d·c1h + m1`, `m1 ≈ d·(c1l + d·P2)`,
within `2^-56·|2^d - 1|` of `2^d - 1` (`d·c1h` exact), with the coefficients' check to `2^-62`
for `c1h + c1l`. -/
theorem tiny_core {c1h c1l c2 c3 c4 c5 c6 c7 : ℚ}
    (h : Poly7OK (c1h + c1l) c2 c3 c4 c5 c6 c7 (1 / 2 ^ 62) = true)
    (hc1l : |(c1l : ℝ)| ≤ 1 / 2 ^ 28)
    {d a m2 a1 m1 : ℝ} (hd : |d| ≤ 1 / 128) (hd0 : 2 * η ≤ |d| / 2 ^ 900)
    (ha : |a - p2R c2 c3 c4 c5 c6 c7 d| ≤ 1 / 2 ^ 54)
    (hP : |p2R c2 c3 c4 c5 c6 c7 d| ≤ 1 / 4 + 1 / 2 ^ 10)
    (em2 : |m2 - d * a| ≤ 2 * u * |d * a| + 2 * η)
    (ea1 : |a1 - (c1l + m2)| ≤ 2 * u * |(c1l : ℝ) + m2| + 2 * η)
    (em1 : |m1 - d * a1| ≤ 2 * u * |d * a1| + 2 * η) :
    |d * c1h + m1 - ((2 : ℝ) ^ d - 1)| ≤ 1 / 2 ^ 56 * |(2 : ℝ) ^ d - 1| := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at em2 ea1 em1
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have hd0' := abs_nonneg d
  have hd64 : |d| ≤ 1 / 64 := hd.trans (by norm_num)
  set P := p2R c2 c3 c4 c5 c6 c7 d with hPd
  set F := (2 : ℝ) ^ d - 1 with hFd
  have hdF : |d| ≤ 3 / 2 * |F| := abs_le_two_rpow_sub_one hd64
  have happ := poly7_approx h hd64
  rw [poly7_eq] at happ
  push_cast at happ
  rw [← hPd, ← hFd] at happ
  -- m2 against d·P
  have s2 : |m2 - d * P| ≤ |d| * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) +
      2 * η := by
    have h1 : |d * a - d * P| ≤ |d| * (1 / 2 ^ 54) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ha hd0'
    have h2 : |d * a| ≤ |d| * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ hd0'
      have := abs_sub_abs_le_abs_sub a P; linarith only [this, ha, hP]
    have h3 := mul_le_mul_of_nonneg_left h2 hU'
    have e : m2 - d * P = (m2 - d * a) + (d * a - d * P) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    nlinarith only [em2, h1, h3]
  -- the sum and the second product: small against |d|
  set S := (c1l : ℝ) + d * P with hS
  have hSb : |S| ≤ 1 / 2 ^ 28 + |d| * (1 / 4 + 1 / 2 ^ 10) := by
    refine (abs_add_le _ _).trans ?_
    have := pm (le_refl |d|) hP
    linarith only [hc1l, this]
  have s1 : |a1 - S| ≤ |d| * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) + 2 * η +
      1 / 2 ^ 52 * (1 / 2 ^ 28 + |d| * (1 / 4 + 1 / 2 ^ 10) +
        (|d| * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) + 2 * η)) + 2 * η :=
    horner_add hU' s2 hSb ea1
  have hs1 : |a1 - S| ≤ 1 / 2 ^ 59 := by
    have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
    have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
    have k1 : |d| * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) ≤
        1 / 128 * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) :=
      mul_le_mul_of_nonneg_right hd (by norm_num)
    have k2 : |d| * (1 / 4 + 1 / 2 ^ 10) ≤ 1 / 128 * (1 / 4 + 1 / 2 ^ 10) :=
      mul_le_mul_of_nonneg_right hd (by norm_num)
    have k3 : 1 / 2 ^ 52 * (1 / 2 ^ 28 + |d| * (1 / 4 + 1 / 2 ^ 10) +
        (|d| * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) + 2 * η)) ≤
        1 / 2 ^ 52 * (1 / 2 ^ 28 + 1 / 128 * (1 / 4 + 1 / 2 ^ 10) +
        (1 / 128 * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) + 1 / 2 ^ 1000)) :=
      mul_le_mul_of_nonneg_left (by linarith only [k1, k2, hη']) (by norm_num)
    have k4 : 1 / 128 * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) +
        1 / 2 ^ 1000 + 1 / 2 ^ 52 * (1 / 2 ^ 28 + 1 / 128 * (1 / 4 + 1 / 2 ^ 10) +
        (1 / 128 * (1 / 2 ^ 54 + 1 / 2 ^ 52 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54)) + 1 / 2 ^ 1000)) +
        1 / 2 ^ 1000 ≤ (1 / 2 ^ 59 : ℝ) := by norm_num
    linarith only [s1, k1, k3, k4, hη']
  have ha1 : |a1| ≤ 1 / 2 ^ 27 + |d| * (1 / 2) := by
    have := abs_sub_abs_le_abs_sub a1 S
    have k : |d| * (1 / 4 + 1 / 2 ^ 10) ≤ |d| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by norm_num) hd0'
    have k' : (1 / 2 ^ 28 + 1 / 2 ^ 59 : ℝ) ≤ 1 / 2 ^ 27 := by norm_num
    linarith only [this, hs1, hSb, k, k']
  -- m1 against d·S
  have sm1 : |m1 - d * S| ≤ |d| * |a1 - S| + 1 / 2 ^ 52 * (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) +
      2 * η := by
    have h1 : |d * a1 - d * S| = |d| * |a1 - S| := by rw [← mul_sub, abs_mul]
    have h2 : 1 / 2 ^ 52 * |d * a1| ≤ 1 / 2 ^ 52 * (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha1 hd0') hU'
    have e : m1 - d * S = (m1 - d * a1) + (d * a1 - d * S) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em1, h1, h2]
  -- y against d·(c1h + c1l + d·P)
  have hT : d * c1h + d * S = d * ((c1h : ℝ) + c1l + d * P) := by rw [hS]; ring
  have hF0 : 0 ≤ |F| := abs_nonneg F
  -- every small term against |d|·2^-60
  have hsmall : |d| * |a1 - S| + 1 / 2 ^ 52 * (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) + 2 * η ≤
      |d| * (1 / 2 ^ 58) := by
    have hη : 2 * η ≤ |d| * (1 / 2 ^ 900) := by linarith only [hd0]
    have h1 : |d| * |a1 - S| ≤ |d| * (1 / 2 ^ 59) := mul_le_mul_of_nonneg_left hs1 hd0'
    have k : 1 / 2 ^ 27 + |d| * (1 / 2) ≤ 1 / 2 ^ 27 + 1 / 128 * (1 / 2) := by
      have := mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      linarith only [this]
    have h2 : 1 / 2 ^ 52 * (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) ≤
        |d| * (1 / 2 ^ 52 * (1 / 2 ^ 27 + 1 / 128 * (1 / 2))) := by
      have := mul_le_mul_of_nonneg_left k hd0'
      have e : 1 / 2 ^ 52 * (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) =
          (|d| * (1 / 2 ^ 27 + |d| * (1 / 2))) * (1 / 2 ^ 52) := by ring
      have e' : |d| * (1 / 2 ^ 52 * (1 / 2 ^ 27 + 1 / 128 * (1 / 2))) =
          (|d| * (1 / 2 ^ 27 + 1 / 128 * (1 / 2))) * (1 / 2 ^ 52) := by ring
      rw [e, e']; exact mul_le_mul_of_nonneg_right this (by norm_num)
    have h3 : (1 / 2 ^ 59 + 1 / 2 ^ 52 * (1 / 2 ^ 27 + 1 / 128 * (1 / 2)) + 1 / 2 ^ 900 : ℝ) ≤
        1 / 2 ^ 58 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left h3 hd0'
    have e : |d| * (1 / 2 ^ 59 + 1 / 2 ^ 52 * (1 / 2 ^ 27 + 1 / 128 * (1 / 2)) + 1 / 2 ^ 900) =
        |d| * (1 / 2 ^ 59) + |d| * (1 / 2 ^ 52 * (1 / 2 ^ 27 + 1 / 128 * (1 / 2))) +
          |d| * (1 / 2 ^ 900) := by ring
    linarith only [h1, h2, hη, h4, e]
  have hTF : |d * c1h + m1 - F| ≤ |d| * (1 / 2 ^ 58) + (1 / 2 ^ 62 + 1 / 2 ^ 60) * |d| := by
    have e : d * c1h + m1 - F = (m1 - d * S) + (d * ((c1h : ℝ) + c1l + d * P) - F) := by
      rw [← hT]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [sm1, hsmall, happ]
  have hdd : |d| * (1 / 2 ^ 58) + (1 / 2 ^ 62 + 1 / 2 ^ 60) * |d| ≤ |F| * (1 / 2 ^ 56) := by
    have e : |d| * (1 / 2 ^ 58) + (1 / 2 ^ 62 + 1 / 2 ^ 60) * |d| =
        |d| * (1 / 2 ^ 58 + 1 / 2 ^ 62 + 1 / 2 ^ 60) := by ring
    have k : |d| * (1 / 2 ^ 58 + 1 / 2 ^ 62 + 1 / 2 ^ 60) ≤ 3 / 2 * |F| * (1 / 2 ^ 58 + 1 / 2 ^ 62 +
        1 / 2 ^ 60) := mul_le_mul_of_nonneg_right hdF (by norm_num)
    have e' : 3 / 2 * |F| * (1 / 2 ^ 58 + 1 / 2 ^ 62 + 1 / 2 ^ 60) =
        |F| * (3 / 2 * (1 / 2 ^ 58 + 1 / 2 ^ 62 + 1 / 2 ^ 60)) := by ring
    have k' : |F| * (3 / 2 * (1 / 2 ^ 58 + 1 / 2 ^ 62 + 1 / 2 ^ 60)) ≤ |F| * (1 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left (by norm_num) hF0
    linarith only [e, k, e', k']
  rw [mul_comm (1 / 2 ^ 56 : ℝ)]
  linarith only [hTF, hdd]

/-- **The tiny path** in any mode, on `|d| ≤ 1/128`: `y = d·c1h + d·(c1l + d·P2)`, the first
product exact, within `2^-51·|2^d - 1|` of `2^d - 1`, with the coefficients' check to `2^-62` for
`c1h + c1l`. -/
theorem tiny_real {c1h c1l c2 c3 c4 c5 c6 c7 : ℚ}
    (h : Poly7OK (c1h + c1l) c2 c3 c4 c5 c6 c7 (1 / 2 ^ 62) = true)
    (hc1l : |(c1l : ℝ)| ≤ 1 / 2 ^ 28)
    {d a m2 a1 m1 m0 y : ℝ} (hd : |d| ≤ 1 / 128) (hd0 : 2 * η ≤ |d| / 2 ^ 900)
    (ha : |a - p2R c2 c3 c4 c5 c6 c7 d| ≤ 1 / 2 ^ 54)
    (hP : |p2R c2 c3 c4 c5 c6 c7 d| ≤ 1 / 4 + 1 / 2 ^ 10)
    (hm0 : m0 = d * c1h)
    (em2 : |m2 - d * a| ≤ 2 * u * |d * a| + 2 * η)
    (ea1 : |a1 - (c1l + m2)| ≤ 2 * u * |(c1l : ℝ) + m2| + 2 * η)
    (em1 : |m1 - d * a1| ≤ 2 * u * |d * a1| + 2 * η)
    (ey : |y - (m0 + m1)| ≤ 2 * u * |m0 + m1| + 2 * η) :
    |y - ((2 : ℝ) ^ d - 1)| ≤ 1 / 2 ^ 51 * |(2 : ℝ) ^ d - 1| := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at ey
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  set F := (2 : ℝ) ^ d - 1 with hFd
  have hdF : |d| ≤ 3 / 2 * |F| := abs_le_two_rpow_sub_one (hd.trans (by norm_num))
  have hF0 : 0 ≤ |F| := abs_nonneg F
  have hTF' := tiny_core h hc1l hd hd0 ha hP em2 ea1 em1
  rw [← hFd, ← hm0] at hTF'
  have hdd : |m0 + m1 - F| ≤ |F| * (1 / 2 ^ 56) := by rw [mul_comm]; exact hTF'
  have hm : |m0 + m1| ≤ |F| * (1 + 1 / 2 ^ 56) := by
    have := abs_sub_abs_le_abs_sub (m0 + m1) F
    have e : |F| * (1 + 1 / 2 ^ 56) = |F| + |F| * (1 / 2 ^ 56) := by ring
    linarith only [this, hdd, e]
  have hη : 2 * η ≤ |F| * (1 / 2 ^ 890) := by
    have : |d| / 2 ^ 900 ≤ 3 / 2 * |F| / 2 ^ 900 := div_le_div_of_nonneg_right hdF (by positivity)
    have e : 3 / 2 * |F| / 2 ^ 900 = |F| * (3 / 2 / 2 ^ 900) := by ring
    have k : |F| * (3 / 2 / 2 ^ 900) ≤ |F| * (1 / 2 ^ 890) :=
      mul_le_mul_of_nonneg_left (by norm_num) hF0
    linarith only [hd0, this, e, k]
  have e : y - F = (y - (m0 + m1)) + (m0 + m1 - F) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have h5 := mul_le_mul_of_nonneg_left hm hU'
  have e2 : 1 / 2 ^ 52 * (|F| * (1 + 1 / 2 ^ 56)) + |F| * (1 / 2 ^ 890) + |F| * (1 / 2 ^ 56) =
      |F| * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 56) + 1 / 2 ^ 890 + 1 / 2 ^ 56) := by ring
  have k : |F| * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 56) + 1 / 2 ^ 890 + 1 / 2 ^ 56) ≤ 1 / 2 ^ 51 * |F| := by
    rw [mul_comm (1 / 2 ^ 51 : ℝ)]; exact mul_le_mul_of_nonneg_left (by norm_num) hF0
  linarith only [ey, h5, hdd, hη, e2, k]

end Mathri.Exp2m1
