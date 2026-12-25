/-
The reduction of the cube root by the tables `R`, `G` (`Mathri.Cbrt.Data`), on reals: with `X = M·R[j]`
near `1` and `W = ∛(2^i·M)/G - 1`, `(1 + W)³` is within `2^-51` of `X` (`red_real`); so a value `P` whose
cube `(1 + P)³` is near `X` is near `W` (`near_of_cube`), whatever the polynomial.
-/
module

public import Mathri.Cbrt.Tab
public import Mathri.Real.Cbrt
import Mathri.Cbrt.Err

@[expose] public section

namespace Mathri.Cbrt

open Mathri.Real

/-- **The cube of `∛(c·M)/G` near `M·r`**, for `G³·r` within `e·c` of `c`. -/
theorem ratio_cube {r G M c e : ℝ} (hG : 0 < G) (r0 : 0 < r) (c0 : 0 < c)
    (hMr : |M * r - 1| ≤ 299 / 65536) (h : |G ^ 3 * r - c| ≤ e * c) (he : e ≤ 1 / 2 ^ 50) :
    |(cbrt (c * M) / G) ^ 3 - M * r| ≤ 102 / 100 * e := by
  have hMr' := abs_le.1 hMr
  have h' := abs_le.1 h
  have hec := mul_le_mul_of_nonneg_right he c0.le
  have hX : 0 < G ^ 3 * r := mul_pos (pow_pos hG 3) r0
  have hW3 : (cbrt (c * M) / G) ^ 3 * (G ^ 3 * r) = c * (M * r) := by
    have := hG.ne'
    rw [div_pow, cbrt_pow3]; field_simp
  set Y := cbrt (c * M) / G
  have e1 : (Y ^ 3 - M * r) * (G ^ 3 * r) = M * r * -(G ^ 3 * r - c) := by rw [sub_mul, hW3]; ring
  have h4 : |Y ^ 3 - M * r| * (G ^ 3 * r) ≤ 101 / 100 * (e * c) := by
    rw [← abs_of_pos hX, ← abs_mul, e1, abs_mul, abs_neg]
    refine mul_le_mul ?_ h (abs_nonneg _) (by norm_num)
    rw [abs_le]; constructor <;> linarith only [hMr'.1, hMr'.2]
  have h5 := mul_le_mul_of_nonneg_left
    (show 999 / 1000 * c ≤ G ^ 3 * r by linarith only [h'.1, hec, c0]) (abs_nonneg (Y ^ 3 - M * r))
  refine le_of_mul_le_mul_right ?_ c0
  have h6 : |Y ^ 3 - M * r| * (999 / 1000 * c) = 999 / 1000 * (|Y ^ 3 - M * r| * c) := by ring
  have h7 : 0 ≤ e * c := (abs_nonneg _).trans h
  rw [h6] at h5
  linarith only [h4, h5, h7]

/-- **A cube near `X ≈ 1` is that of a value near `1`.** -/
theorem small_of_cube {Y X : ℝ} (hY : 0 < Y) (hX : |X - 1| ≤ 299 / 65536)
    (h : |Y ^ 3 - X| ≤ 1 / 2 ^ 49) : |Y - 1| ≤ 16 / 10000 := by
  have hX' := abs_le.1 hX
  have h3' := abs_le.1 h
  rw [abs_le]
  constructor
  · by_contra hc
    have hp := pow_lt_pow_left₀ (show Y < 1 - 16 / 10000 by linarith only [not_le.1 hc]) hY.le
      (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at hp h3'
    linarith only [hp, h3'.1, hX'.1]
  · by_contra hc
    have hp := pow_lt_pow_left₀ (show 1 + 16 / 10000 < Y by linarith only [not_le.1 hc]) (by norm_num)
      (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at hp h3'
    linarith only [hp, h3'.2, hX'.2]

/-- **`(1 + W)³` near `X = M·r`.** -/
theorem red_real {r G M : ℝ} {i j : ℕ} (hR : CbR r j) (hG : CbG r G i)
    (h1 : 1 + (j : ℝ) / 128 ≤ M) (h2 : M ≤ 1 + ((j : ℝ) + 1) / 128) :
    |M * r - 1| ≤ 299 / 65536 ∧ |(cbrt (2 ^ i * M) / G) ^ 3 - M * r| ≤ 1 / 2 ^ 51 ∧
      |cbrt (2 ^ i * M) / G - 1| ≤ 16 / 10000 := by
  have hMr := mr_near hR h1 h2
  have hj : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M0 : 0 < M := by linarith only [h1, hj]
  have r0 : 0 < r := by linarith only [hR.r1]
  have c0 : (0 : ℝ) < 2 ^ i := by positivity
  have k1 : (1 + 1 / 2 ^ 53 : ℝ) ^ 3 ≤ 1 + 301 / 100 / 2 ^ 53 := by norm_num
  have k2 : 1 - 3 / 2 ^ 53 ≤ (1 - 1 / 2 ^ 53 : ℝ) ^ 3 := by norm_num
  have gu := hG.gu.trans (mul_le_mul_of_nonneg_left k1 c0.le)
  have gl := (mul_le_mul_of_nonneg_left k2 c0.le).trans hG.gl
  have h3 := (ratio_cube (e := 301 / 100 / 2 ^ 53) hG.g0 r0 c0 hMr
    (by rw [abs_le]; constructor <;> linarith only [gu, gl, c0]) (by norm_num)).trans
    (show _ ≤ (1 : ℝ) / 2 ^ 51 by norm_num)
  exact ⟨hMr, h3, small_of_cube (div_pos (cbrt_pos (mul_pos c0 M0)) hG.g0) hMr
    (h3.trans (by norm_num))⟩

/-- **Near in cubes, near in value**, about `1`. -/
theorem near_of_cube {A B e : ℝ} (hB : |B - 1| ≤ 16 / 10000) (h : |A ^ 3 - B ^ 3| ≤ e) (he : e ≤ 1 / 1000) :
    |A - B| ≤ e / (298 / 100) := by
  have hB' := abs_le.1 hB
  have h' := abs_le.1 h
  have b3 : 9952 / 10000 ≤ B ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) (show 9984 / 10000 ≤ B by linarith only [hB'.1]) 3
    norm_num at this; linarith only [this]
  have hA : 998 / 1000 ≤ A := by
    by_contra hc
    have hc := not_le.1 hc
    rcases le_or_gt 0 A with h0 | h0
    · have := pow_lt_pow_left₀ hc h0 (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this; linarith only [this, b3, h'.1, he]
    · have h3 := mul_nonneg (mul_self_nonneg A) (neg_nonneg.2 h0.le)
      linarith only [h3, b3, h'.1, he, show A ^ 3 = -(A * A * -A) by ring]
  have hB1 : 998 / 1000 ≤ B := by linarith only [hB'.1]
  refine (abs_sub_le_of_cubes (c := 298 / 100) (by norm_num) ?_).trans
    (div_le_div_of_nonneg_right h (by norm_num))
  have a1 := mul_le_mul hA hA (by norm_num) (by linarith only [hA])
  have a2 := mul_le_mul hA hB1 (by norm_num) (by linarith only [hA])
  have a3 := mul_le_mul hB1 hB1 (by norm_num) (by linarith only [hB1])
  rw [sq, sq]; linarith only [a1, a2, a3]

end Mathri.Cbrt
