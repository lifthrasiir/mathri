/-
The polynomial of the binary32 `asinf_p0` and `acosf_p0` on the square-root reduction: for
`|z| ≤ 1/2`, `arcsin z` is within `(101/100)·2^-30·|z|` of `z + z³·P(z²)` (`sf_approx`), `P` the
binary64 coefficients `sfP` of `Mathri.Atan.F32.P0.SqData`.

As `Mathri.Atan.F64.P0.SqApprox`: `T(z) = z·A(z²)`, `A = 1 + v/6 + v²·(c₁ + …)` (`sfA`), has the
derivative `D(z²)` (`Mathri.Atan.sqDer`), and the kernel's checks give
`|D(v) - (1 - v)^(-1/2)| ≤ 2^-30` on `[0, 1/4]`; by the mean value theorem
`|arcsin z - T(z)| ≤ 2^-30·z`. `T` differs from the program's polynomial only in `c₀ = RN(1/6)`.
-/
module

public import Mathri.Atan.F32.P0.SqData
public import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F32.P0.SqCert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F32.P0.SqData Mathri.Atan.F32.P0.SqCert

private theorem sfDer_eq (v : ℝ) : zev sfR v = 2 ^ 60 * sqDer sfA v := by
  simp only [sfR, sfA, sfT, sqDer, hb, zev]; push_cast; ring

/-- The derivative is within `2^-30` of `(1 - v)^(-1/2)` on `[0, 1/4]`. -/
private theorem sf_der {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |1 / √(1 - v) - sqDer sfA v| ≤ 1 / 2 ^ 30 := by
  have hA := sq_box _ (by norm_num) sfPA_ok (by norm_num) h0 h1
  have hB := sq_box _ (by norm_num) sfPB_ok (by norm_num) h0 h1
  have hC := sq_box _ (by norm_num) sfPC_ok (by norm_num) h0 h1
  simp only [sfPA, sfPB, sfPC, zev_add, zev_mul, zev, sfE, sfDer_eq] at hA hB hC
  push_cast at hA hB hC
  set D := sqDer sfA v
  have hv : 0 < 1 - v := by linarith only [h1]
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s * s = 1 - v := Real.mul_self_sqrt hv.le
  have eA : (D - 1 / 2 ^ 30) ^ 2 * (s * s) ≤ 1 := by
    rw [hss]; nlinarith only [hA]
  have eB : 1 ≤ (D + 1 / 2 ^ 30) ^ 2 * (s * s) := by
    rw [hss]; nlinarith only [hB]
  have eC : 0 ≤ D + 1 / 2 ^ 30 := by nlinarith only [hC]
  have k1 : (D - 1 / 2 ^ 30) * s ≤ 1 := by
    have : ((D - 1 / 2 ^ 30) * s) ^ 2 ≤ 1 := by nlinarith only [eA]
    nlinarith only [this]
  have k2 : 1 ≤ (D + 1 / 2 ^ 30) * s := by
    have h2 : 1 ≤ ((D + 1 / 2 ^ 30) * s) ^ 2 := by nlinarith only [eB]
    have : 0 ≤ (D + 1 / 2 ^ 30) * s := mul_nonneg eC hs0.le
    nlinarith only [this, h2]
  have l1 : D - 1 / 2 ^ 30 ≤ 1 / s := (le_div_iff₀ hs0).2 k1
  have l2 : 1 / s ≤ D + 1 / 2 ^ 30 := (div_le_iff₀ hs0).2 k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- `arcsin z` within `2^-30·z` of `T(z)` on `[0, 1/2]`. -/
private theorem sf_ideal {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - z * hb sfA (z ^ 2)| ≤ 1 / 2 ^ 30 * z := by
  set g : ℝ → ℝ := fun t => Real.arcsin t - t * hb sfA (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / √(1 - t ^ 2) - sqDer sfA (t ^ 2)) (Set.Icc 0 z) t := by
    intro t ht
    have ht1 : t < 1 := by linarith only [ht.2, h1]
    have ht0 : -1 < t := by linarith only [ht.1]
    exact ((Real.hasDerivAt_arcsin ht0.ne' ht1.ne).sub (sq_hasDeriv sfA t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / √(1 - t ^ 2) - sqDer sfA (t ^ 2)‖ ≤ 1 / 2 ^ 30 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact sf_der (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arcsin_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-- **The polynomial**: within `(101/100)·2^-30·z` of `arcsin z` on `[0, 1/2]`. -/
theorem sf_approx {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - (z + z ^ 3 * hb sfP (z ^ 2))| ≤ 101 / 100 / 2 ^ 30 * z := by
  have hi := sf_ideal h0 h1
  have e : z * hb sfA (z ^ 2) =
      z + z ^ 3 * hb sfP (z ^ 2) + z ^ 3 * (1 / 6 - 6004799503160661 / 2 ^ 55) := by
    simp only [sfA, sfP, hb]; push_cast; ring
  rw [e] at hi
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
  have h3 : z ^ 3 ≤ z / 4 := by
    have := mul_le_mul_of_nonneg_left hz2 h0
    rw [show z ^ 3 = z * z ^ 2 by ring]; linarith only [this]
  have h30 : 0 ≤ z ^ 3 := by positivity
  have := abs_le.1 hi
  rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, h3, h30, h0]

/-- `|P(v)| ≤ 0.19` on `[0, 1/4]`. -/
theorem sfP_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) : |hb sfP v| ≤ 19 / 100 := by
  have h := hb_abs_le sfP (b := 1 / 4) h0 (by norm_num; exact h1)
  refine h.trans ?_
  have : hbAbs sfP (1 / 4) ≤ 19 / 100 := by
    simp only [hbAbs, sfP, sfT]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

end Mathri.Atan
