/-
The error of the binary32 `log2` kernels in any rounding mode, on real numbers: each rounding is
within `2u·|z| + 2η` of its exact value `z` (`Mathri.F64.roundAtM_err`), twice the bound of
round-to-nearest.

The last two operations, `t = p + Ll` and `y = (k + Lh) + t`, give the bound against
`ℓ = k + λ + log2 (1 + w)`, relative to `|ℓ|`: `6·u + 1.1·A` near `1` (`l2NearM`), where `|w|` is
at most `1.1·|ℓ|`, and `3·u + A/8` when `|ℓ| ≥ 1/32` (`l2FarM`), for a tail whose approximation
`p` is within `A·|w| + 4η` of `log2 (1 + w)`. In round-to-nearest they are `2.7·u + 1.1·A` and
`1.2·u + A/8` (`Mathri.Log2.l2NearA`, `Mathri.Log2.l2FarA`).
-/
module

import Mathri.Log2.F32.Err
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

open Mathri.F64

/-- **Near `1`, in any mode**: the last two operations, with `|w| ≤ 1.1·|ℓ|`, the table's
contributions small against `|ℓ|`, and the tail's approximation `p` within `A·|w| + 4η` of
`log2 (1 + w)`. -/
theorem l2NearM {ℓ ℓ1 lam w p t s0 y ll lh k A : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2 ^ 20)
    (hw : |w| ≤ 11 / 10 * |ℓ|) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ A * |w| + 4 * η)
    (hll : |ll| ≤ |ℓ| / 2 ^ 30) (hlam : |lh + ll - lam| ≤ |ℓ| / 2 ^ 60)
    (et : |t - (p + ll)| ≤ 2 * u * |p + ll| + 2 * η)
    (ey : |y - (s0 + t)| ≤ 2 * u * |s0 + t| + 2 * η) :
    |y - ℓ| ≤ (6 * u + 11 / 10 * A) * |ℓ| + 16 * η := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at et ey
  rw [u_eq]
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  generalize η = E at hη0 hη1 hp et ey ⊢
  have hℓ0 := abs_nonneg ℓ
  have hAw : A * |w| ≤ A * (11 / 10 * |ℓ|) := mul_le_mul_of_nonneg_left hw hA0
  have hAℓ : A * |ℓ| ≤ 1 / 2 ^ 20 * |ℓ| := mul_le_mul_of_nonneg_right hA hℓ0
  have a3 : |p - ℓ1| ≤ 11 / 10 * (A * |ℓ|) + 4 * E := by linarith only [hp, hAw]
  have hpl : |p + ll| ≤ 16 / 10 * |ℓ| + 4 * E := by
    have e : p + ll = ℓ1 + (p - ℓ1) + ll := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le ℓ1 (p - ℓ1)
    linarith only [this, hll, a3, hAℓ, hw, hℓ1, hℓ0]
  have hst : |s0 + t| ≤ |ℓ| + |t - (p + ll)| + |p - ℓ1| + |lh + ll - lam| := by
    have e : s0 + t = ℓ + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by rw [hℓ, hs0]; ring
    rw [e]; exact abs_add4 _ _ _ _
  have e : y - ℓ = (y - (s0 + t)) + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by
    rw [hℓ, hs0]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have a1 : 1 / 2 ^ 52 * |p + ll| ≤ 1 / 2 ^ 52 * (16 / 10 * |ℓ| + 4 * E) :=
    mul_le_mul_of_nonneg_left hpl (by norm_num)
  have a2 : |t - (p + ll)| ≤ 1 / 2 ^ 52 * (16 / 10 * |ℓ| + 4 * E) + 2 * E := by
    linarith only [et, a1]
  have a6 : |s0 + t| ≤ |ℓ| * (1 + 1 / 2 ^ 19) + 7 * E := by
    linarith only [hst, a2, a3, hAℓ, hlam, hℓ0, hη0]
  have a7 : 1 / 2 ^ 52 * |s0 + t| ≤ 1 / 2 ^ 52 * (|ℓ| * (1 + 1 / 2 ^ 19) + 7 * E) :=
    mul_le_mul_of_nonneg_left a6 (by norm_num)
  have e2 : (6 * (1 / 9007199254740992) + 11 / 10 * A) * |ℓ| =
      6 * (1 / 9007199254740992) * |ℓ| + 11 / 10 * (A * |ℓ|) := by ring
  rw [e2]
  linarith only [ey, a7, a2, a3, hlam, hℓ0, hη0, hη1]

/-- **Away from `1`, in any mode**: the last two operations, with `|ℓ| ≥ 1/32`, `|w| ≤ 1/256`, and
the tail's approximation `p` within `A·|w| + 4η` of `log2 (1 + w)`. -/
theorem l2FarM {ℓ ℓ1 lam w p t s0 y ll lh k A : ℝ}
    (hℓ : ℓ = k + lam + ℓ1) (hs0 : s0 = k + lh) (hℓ0 : 1 / 32 ≤ |ℓ|) (hA0 : 0 ≤ A)
    (hA : A ≤ 1 / 2 ^ 20)
    (hw : |w| ≤ 1 / 256) (hℓ1 : |ℓ1| ≤ 1449 / 1000 * |w|)
    (hp : |p - ℓ1| ≤ A * |w| + 4 * η)
    (hll : |ll| ≤ 1 / 2 ^ 44) (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 90)
    (et : |t - (p + ll)| ≤ 2 * u * |p + ll| + 2 * η)
    (ey : |y - (s0 + t)| ≤ 2 * u * |s0 + t| + 2 * η) :
    |y - ℓ| ≤ (3 * u + A / 8) * |ℓ| + 16 * η := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at et ey
  rw [u_eq]
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  generalize η = E at hη0 hη1 hp et ey ⊢
  have hw0 := abs_nonneg w
  have hAw : A * |w| ≤ A * (1 / 256) := mul_le_mul_of_nonneg_left hw hA0
  have hAℓ : A * (1 / 32) ≤ A * |ℓ| := mul_le_mul_of_nonneg_left hℓ0 hA0
  have a3 : |p - ℓ1| ≤ A / 256 + 4 * E := by linarith only [hp, hAw]
  have hpl : |p + ll| ≤ 1 / 170 + 4 * E := by
    have e : p + ll = ℓ1 + (p - ℓ1) + ll := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le ℓ1 (p - ℓ1)
    linarith only [this, hll, a3, hA, hw, hℓ1, hw0]
  have hst : |s0 + t| ≤ |ℓ| + |t - (p + ll)| + |p - ℓ1| + |lh + ll - lam| := by
    have e : s0 + t = ℓ + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by rw [hℓ, hs0]; ring
    rw [e]; exact abs_add4 _ _ _ _
  have e : y - ℓ = (y - (s0 + t)) + (t - (p + ll)) + (p - ℓ1) + (lh + ll - lam) := by
    rw [hℓ, hs0]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have a1 : 1 / 2 ^ 52 * |p + ll| ≤ 1 / 2 ^ 52 * (1 / 170 + 4 * E) :=
    mul_le_mul_of_nonneg_left hpl (by norm_num)
  have a2 : |t - (p + ll)| ≤ 1 / 2 ^ 52 * (1 / 170 + 4 * E) + 2 * E := by
    linarith only [et, a1]
  have a6 : |s0 + t| ≤ |ℓ| + 1 / 2 ^ 27 + 7 * E := by
    linarith only [hst, a2, a3, hA, hlam, hη0, hη1]
  have a7 : 1 / 2 ^ 52 * |s0 + t| ≤ 1 / 2 ^ 52 * (|ℓ| + 1 / 2 ^ 27 + 7 * E) :=
    mul_le_mul_of_nonneg_left a6 (by norm_num)
  have e2 : (3 * (1 / 9007199254740992) + A / 8) * |ℓ| =
      3 * (1 / 9007199254740992) * |ℓ| + (A * |ℓ|) / 8 := by ring
  rw [e2]
  linarith only [ey, a7, a2, a3, hAℓ, hlam, hℓ0, hη0, hη1]

end Mathri.Log2
