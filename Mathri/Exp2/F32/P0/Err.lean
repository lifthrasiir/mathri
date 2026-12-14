/-
The error of the binary32 `exp2` core with FMA (`Mathri.Exp2.e2CoreFmaM`) in any rounding mode, on
real numbers: Horner's scheme with one FMA per step, each within `U·|z| + H` of its exact result
(`U = 2u`, `H = 2η`, `Mathri.F64.roundAtM_err`), on `|r| ≤ 1/63` (`e2PolyFmaM_real`, the bound of
the FMA-free `e2PolyM_real`); the last step `te·q + te`, rounded once (`e2TotalFmaM_real`); and the
kernel against `2^X` from the core against `2^(k/64 + r)` (`e2Ker_close`).
-/
module

public import Mathri.Exp2.F32.Kernel
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Horner
import Mathri.Exp2.F32.AnyMode.Red

@[expose] public section

namespace Mathri.Exp2

set_option exponentiation.threshold 2000

open Mathri.F64

/-- The rounding error of the polynomial with FMA in any mode, on `|r| ≤ 1/63`. -/
theorem e2PolyFmaM_real {r c1 c2 c3 c4 c5 a4 a3 a2 a1 q : ℝ}
    (hr : |r| ≤ 1 / 63) (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16)
    (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512)
    (ea4 : |a4 - (r * c5 + c4)| ≤ 2 * u * |r * c5 + c4| + 2 * η)
    (ea3 : |a3 - (r * a4 + c3)| ≤ 2 * u * |r * a4 + c3| + 2 * η)
    (ea2 : |a2 - (r * a3 + c2)| ≤ 2 * u * |r * a3 + c2| + 2 * η)
    (ea1 : |a1 - (r * a2 + c1)| ≤ 2 * u * |r * a2 + c1| + 2 * η)
    (eq : |q - r * a1| ≤ 2 * u * |r * a1| + 2 * η) :
    |q - e2PolyR c1 c2 c3 c4 c5 r| ≤ 1 / 2 ^ 55 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at ea4 ea3 ea2 ea1 eq
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  set P4 := c4 + r * c5 with hP4
  set P3 := c3 + r * P4 with hP3
  set P2 := c2 + r * P3 with hP2
  set P1 := c1 + r * P2 with hP1
  have b5 : |r * c5| ≤ 1 / 63 * (1 / 512) := pm hr hc5
  have b4 : |P4| ≤ 1 / 64 + 1 / 63 * (1 / 512) := (abs_add_le _ _).trans (by linarith only [hc4, b5])
  have b4' : |r * P4| ≤ 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) := pm hr b4
  have b3 : |P3| ≤ 1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)) :=
    (abs_add_le _ _).trans (by linarith only [hc3, b4'])
  have b3' : |r * P3| ≤ 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) := pm hr b3
  have b2 : |P2| ≤ 1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512))) :=
    (abs_add_le _ _).trans (by linarith only [hc2, b3'])
  have b2' : |r * P2| ≤ 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    pm hr b2
  have b1 : |P1| ≤ 7 / 10 + 1 / 63 * (1 / 4 + 1 / 63 * (1 / 16 + 1 / 63 * (1 / 64 + 1 / 63 * (1 / 512)))) :=
    (abs_add_le _ _).trans (by linarith only [hc1, b2'])
  have s4 : |a4 - P4| ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 63 * (1 / 512)) + 2 * η := by
    have e' : r * c5 + c4 = P4 := by rw [hP4]; ring
    rw [e'] at ea4
    have := mul_le_mul_of_nonneg_left b4 hU'; linarith only [ea4, this]
  have s3 := horner_fma hU' hr s4 b3 ea3
  have s2 := horner_fma hU' hr s3 b2 ea2
  have s1 := horner_fma hU' hr s2 b1 ea1
  have s0 := horner_mul hU' hr s1 b1 eq
  have e : e2PolyR c1 c2 c3 c4 c5 r = r * P1 := by simp only [e2PolyR, hP1, hP2, hP3, hP4]
  rw [e]
  refine s0.trans ?_
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  generalize 2 * η = H at hH hη0 ⊢
  norm_num
  linarith only [hH, hη0]

/-- The last operation `te·q + te`, rounded once in any mode, and the table's error, against
`G·(1 + Q)`. -/
theorem e2TotalFmaM_real {A G Q q y ε : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hAG : |A - G| ≤ A / 2 ^ 53) (hQ : |Q| ≤ 1 / 45) (hq : |q - Q| ≤ ε) (hε : ε ≤ 1 / 2 ^ 47)
    (ey : |y - (A * q + A)| ≤ 2 * u * |A * q + A| + 2 * η) :
    |y - G * (1 + Q)| ≤ 1 / 2 ^ 46 * (G * (1 + Q)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at ey
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hq
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hq1 : |q| ≤ 1 / 44 := by have := abs_le_of_sub hq; linarith only [this, hQ, hε]
  have hAq : |A * q| ≤ A * (1 / 44) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq1 hA.le
  have hAε : A * ε ≤ A * (1 / 2 ^ 47) := mul_le_mul_of_nonneg_left hε hA.le
  have h1 : |A * q - A * Q| ≤ A * ε := by
    rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq hA.le
  have hAt : |A * q + A| ≤ A * (1 + 1 / 44) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]; linarith only [hAq]
  have hy1 : |y - A * (1 + Q)| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 44)) + 2 * η + A * ε := by
    have e : y - A * (1 + Q) = (y - (A * q + A)) + (A * q - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 52 * |A * q + A| ≤ 1 / 2 ^ 52 * (A * (1 + 1 / 44)) :=
      mul_le_mul_of_nonneg_left hAt (by norm_num)
    linarith only [ey, h1, this]
  have h1Q : |(A - G) * (1 + Q)| ≤ A / 2 ^ 53 * (1 + 1 / 45) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + Q)]
    exact mul_le_mul hAG (by linarith) (by linarith) (by positivity)
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith only [this]
  have hGQ : A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45) ≤ G * (1 + Q) :=
    mul_le_mul hG (by linarith only [hQ1]) (by norm_num) (le_trans (by positivity) hG)
  have e : y - G * (1 + Q) = (y - A * (1 + Q)) + (A - G) * (1 + Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hη' : 2 * η ≤ A * (1 / 2 ^ 199) := by
    have : A / 2 ^ 200 = A * (1 / 2 ^ 200) := by ring
    linarith only [hη, this, hA]
  have hGQ' : 1 / 2 ^ 46 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45)) ≤ 1 / 2 ^ 46 * (G * (1 + Q)) :=
    mul_le_mul_of_nonneg_left hGQ (by norm_num)
  have hfin : 1 / 2 ^ 52 * (A * (1 + 1 / 44)) + A * (1 / 2 ^ 199) + A * (1 / 2 ^ 47) +
      A / 2 ^ 53 * (1 + 1 / 45) ≤ 1 / 2 ^ 46 * (A * (1 - 1 / 2 ^ 53) * (1 - 1 / 45)) := by
    have : (1 / 2 ^ 52 * (1 + 1 / 44) + 1 / 2 ^ 199 + 1 / 2 ^ 47 + 1 / 2 ^ 53 * (1 + 1 / 45) : ℝ) ≤
        1 / 2 ^ 46 * ((1 - 1 / 2 ^ 53) * (1 - 1 / 45)) := by norm_num
    have h := mul_le_mul_of_nonneg_left this hA.le
    linarith only [h]
  linarith only [hy1, h1Q, hη', hAε, hfin, hGQ']

/-- A core within `2^-46` of `2^(k/64 + r)`, `k/64 + r` within `2^-56` of `X`: within `2^-45` of
`2^X`. -/
theorem e2Ker_close {y X Y : ℝ} (hd : |Y - X| ≤ 1 / 2 ^ 56)
    (hc : |y - (2 : ℝ) ^ Y| ≤ 1 / 2 ^ 46 * (2 : ℝ) ^ Y) :
    |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ X := by
  set A := (2 : ℝ) ^ Y with hAd
  set B := (2 : ℝ) ^ X with hBd
  have hB0 : 0 < B := Mathri.Real.two_rpow_pos _
  have hAB : A = B * 2 ^ (Y - X) := by
    rw [hBd, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hε := two_rpow_sub_one_small56 hd
  set ε := (2 : ℝ) ^ (Y - X) - 1 with hεd
  have hAB' : A - B = B * ε := by rw [hAB, hεd]; ring
  have hA : A ≤ B * (1 + 14 / 10 / 2 ^ 56) := by
    have : A = B + B * ε := by linarith
    rw [this]
    have : B * ε ≤ B * (14 / 10 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left ((le_abs_self ε).trans hε) hB0.le
    linarith
  have h2 : |A - B| ≤ B * (14 / 10 / 2 ^ 56) := by
    rw [hAB', abs_mul, abs_of_pos hB0]; exact mul_le_mul_of_nonneg_left hε hB0.le
  have h3 : 1 / 2 ^ 46 * A ≤ 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h4 := abs_sub_le y A B
  have h5 : (1 : ℝ) / 2 ^ 46 * (1 + 14 / 10 / 2 ^ 56) + 14 / 10 / 2 ^ 56 ≤ 1 / 2 ^ 45 := by norm_num
  have h6 : 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) + B * (14 / 10 / 2 ^ 56) ≤ 1 / 2 ^ 45 * B := by
    have := mul_le_mul_of_nonneg_right h5 hB0.le
    linarith only [this]
  linarith only [h4, hc, h2, h3, h6]

end Mathri.Exp2
