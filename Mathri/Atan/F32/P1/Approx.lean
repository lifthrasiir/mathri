/-
The polynomials of the binary32 `asinf_p1`, `acosf_p1` and `atanf_p1` against the functions:
`|arcsin z - z·A(z²)| ≤ 2^-27·z` on `[0, 1/2]` (`as_approx`, `A = asA`) and
`|arctan q - q·A(q²)| ≤ 2^-28·q` on `[0, 1]` (`at_approx`, `A = atA`), from the derivative's checks
of `Mathri.Atan.F32.P1.Cert` and the mean value theorem, as `Mathri.Atan.F32.P0.SqApprox`.
-/
module

public import Mathri.Atan.F32.P1.Data
public import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F32.P1.Cert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F32.P1.Data Mathri.Atan.F32.P1.Cert

private theorem asR_eq (v : ℝ) : zev asR v = 2 ^ 64 * sqDer asA v := by
  simp only [asR, asA, sqDer, hb, zev]; push_cast; ring

private theorem as_der {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |1 / √(1 - v) - sqDer asA v| ≤ 1 / 2 ^ 27 := by
  have hA := sq_box _ (by norm_num) asPA_ok (by norm_num) h0 h1
  have hB := sq_box _ (by norm_num) asPB_ok (by norm_num) h0 h1
  have hC := sq_box _ (by norm_num) asPC_ok (by norm_num) h0 h1
  simp only [asPA, asPB, asPC, zev_add, zev_mul, zev, asE, asR_eq] at hA hB hC
  push_cast at hA hB hC
  set D := sqDer asA v
  have hv : 0 < 1 - v := by linarith only [h1]
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s * s = 1 - v := Real.mul_self_sqrt hv.le
  have eA : (D - 1 / 2 ^ 27) ^ 2 * (s * s) ≤ 1 := by
    rw [hss]; nlinarith only [hA]
  have eB : 1 ≤ (D + 1 / 2 ^ 27) ^ 2 * (s * s) := by
    rw [hss]; nlinarith only [hB]
  have eC : 0 ≤ D + 1 / 2 ^ 27 := by nlinarith only [hC]
  have k1 : (D - 1 / 2 ^ 27) * s ≤ 1 := by
    have : ((D - 1 / 2 ^ 27) * s) ^ 2 ≤ 1 := by nlinarith only [eA]
    nlinarith only [this]
  have k2 : 1 ≤ (D + 1 / 2 ^ 27) * s := by
    have h2 : 1 ≤ ((D + 1 / 2 ^ 27) * s) ^ 2 := by nlinarith only [eB]
    have : 0 ≤ (D + 1 / 2 ^ 27) * s := mul_nonneg eC hs0.le
    nlinarith only [this, h2]
  have l1 : D - 1 / 2 ^ 27 ≤ 1 / s := (le_div_iff₀ hs0).2 k1
  have l2 : 1 / s ≤ D + 1 / 2 ^ 27 := (div_le_iff₀ hs0).2 k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- **`arcsin z` within `2^-27·z` of `z·A(z²)`** on `[0, 1/2]`. -/
theorem as_approx {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - z * hb asA (z ^ 2)| ≤ 1 / 2 ^ 27 * z := by
  set g : ℝ → ℝ := fun t => Real.arcsin t - t * hb asA (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / √(1 - t ^ 2) - sqDer asA (t ^ 2)) (Set.Icc 0 z) t := by
    intro t ht
    have ht1 : t < 1 := by linarith only [ht.2, h1]
    have ht0 : -1 < t := by linarith only [ht.1]
    exact ((Real.hasDerivAt_arcsin ht0.ne' ht1.ne).sub (sq_hasDeriv asA t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / √(1 - t ^ 2) - sqDer asA (t ^ 2)‖ ≤ 1 / 2 ^ 27 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact as_der (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arcsin_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

private theorem atR_eq (v : ℝ) : zev atR v = 2 ^ 144 * sqDer atA v := by
  simp only [atR, atA, sqDer, hb, zev]; push_cast; ring

private theorem at_der {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |1 / (1 + s) - sqDer atA s| ≤ 1 / 2 ^ 28 := by
  have hA := zpos (p := atPA) (by norm_num) atPA_ok h0 (by norm_num; exact h1)
  have hB := zpos (p := atPB) (by norm_num) atPB_ok h0 (by norm_num; exact h1)
  simp only [atPA, atPB, zev_add, zev_mul, zev, atE, atR_eq] at hA hB
  push_cast at hA hB
  set D := sqDer atA s
  have hs : 0 < 1 + s := by linarith only [h0]
  have l1 : (1 + s) * (D - 1 / 2 ^ 28) ≤ 1 := by nlinarith only [hA]
  have l2 : 1 ≤ (1 + s) * (D + 1 / 2 ^ 28) := by nlinarith only [hB]
  have m1 : D - 1 / 2 ^ 28 ≤ 1 / (1 + s) := by
    rw [le_div_iff₀ hs]; linarith only [l1]
  have m2 : 1 / (1 + s) ≤ D + 1 / 2 ^ 28 := by
    rw [div_le_iff₀ hs]; linarith only [l2]
  rw [abs_le]; constructor <;> linarith only [m1, m2]

/-- **`arctan q` within `2^-28·q` of `q·A(q²)`** on `[0, 1]`. -/
theorem at_approx {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |Real.arctan q - q * hb atA (q ^ 2)| ≤ 1 / 2 ^ 28 * q := by
  set g : ℝ → ℝ := fun t => Real.arctan t - t * hb atA (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) q,
      HasDerivWithinAt g (1 / (1 + t ^ 2) - sqDer atA (t ^ 2)) (Set.Icc 0 q) t := by
    intro t _
    exact ((Real.hasDerivAt_arctan t).sub (sq_hasDeriv atA t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) q, ‖1 / (1 + t ^ 2) - sqDer atA (t ^ 2)‖ ≤ 1 / 2 ^ 28 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact at_der (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arctan_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-- `|P(w)| ≤ 1/5` on `[0, 1/4]`, `P` the tail of `asA`. -/
theorem asP_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) : |hb asA.tail v| ≤ 1 / 5 := by
  have h := hb_abs_le asA.tail (b := 1 / 4) h0 (by norm_num; exact h1)
  refine h.trans ?_
  have : hbAbs asA.tail (1 / 4) ≤ 1 / 5 := by
    simp only [hbAbs, asA, List.tail_cons]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

end Mathri.Atan
