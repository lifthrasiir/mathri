/-
The polynomial of the binary64 `asin_cr`, `acos_cr`, `asin_in`, `acos_in` on the square-root
reduction: for `|z| ≤ 1/2`, `arcsin z` is within `(101/100)·2^-68·|z|` of `z + z³·P(z²)`
(`sqCr_approx`), `P` the coefficients `sqCrP` of `Mathri.Atan.F64.CR.SqData`.

Also proves the first-order perturbation bound `sqCr_wl_deriv` for `a < 1/2` (where `w = RN(a²)`
and `wl = a² - w`): `w'·P(w') - w·P(w)` is within `2^-14·|w' - w| + |w' - w|²` of `(w' - w)·Q(w)`,
where `Q` is the degree-5 derivative polynomial `sqCrQ`.
-/
module

public import Mathri.Atan.F64.CR.SqData
import Mathri.Atan.F64.CR.SqCertA
import Mathri.Atan.F64.CR.SqCertB
public import Mathri.Atan.F64.P0.SqApprox
public import Mathri.Atan.F64.P0.SqCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F64.CR.SqData Mathri.Atan.F64.CR.SqCertA Mathri.Atan.F64.CR.SqCertB

set_option exponentiation.threshold 2000

private theorem sqCrDer_eq (v : ℝ) : zev sqCrR v = 2 ^ 76 * sqDer sqCrA v := by
  simp only [sqCrR, sqCrA, sqCrT, sqCrTail, sqDer, hb, zev]; push_cast; ring

/-- The derivative is within `2^-68` of `(1 - v)^(-1/2)` on `[0, 1/4]`. -/
private theorem sqCr_der {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |1 / √(1 - v) - sqDer sqCrA v| ≤ 1 / 2 ^ 68 := by
  have hA := sq_box _ (by norm_num) sqCrPA_ok (by norm_num) h0 h1
  have hB := sq_box _ (by norm_num) sqCrPB_ok (by norm_num) h0 h1
  have hC := sq_box _ (by norm_num) sqCrPC_ok (by norm_num) h0 h1
  simp only [sqCrPA, sqCrPB, sqCrPC, zev_add, zev_mul, zev, sqCrE, sqCrDer_eq] at hA hB hC
  push_cast at hA hB hC
  set D := sqDer sqCrA v
  have hv : 0 < 1 - v := by linarith only [h1]
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s * s = 1 - v := Real.mul_self_sqrt hv.le
  have eA : (D - 1 / 2 ^ 68) ^ 2 * (s * s) ≤ 1 := by rw [hss]; nlinarith only [hA]
  have eB : 1 ≤ (D + 1 / 2 ^ 68) ^ 2 * (s * s) := by rw [hss]; nlinarith only [hB]
  have eC : 0 ≤ D + 1 / 2 ^ 68 := by nlinarith only [hC]
  have k1 : (D - 1 / 2 ^ 68) * s ≤ 1 := by
    have : ((D - 1 / 2 ^ 68) * s) ^ 2 ≤ 1 := by nlinarith only [eA]
    nlinarith only [this]
  have k2 : 1 ≤ (D + 1 / 2 ^ 68) * s := by
    have : 1 ≤ ((D + 1 / 2 ^ 68) * s) ^ 2 := by nlinarith only [eB]
    have : 0 ≤ (D + 1 / 2 ^ 68) * s := mul_nonneg eC hs0.le
    nlinarith only [this, ‹1 ≤ ((D + 1 / 2 ^ 68) * s) ^ 2›]
  have l1 : D - 1 / 2 ^ 68 ≤ 1 / s := (le_div_iff₀ hs0).2 k1
  have l2 : 1 / s ≤ D + 1 / 2 ^ 68 := (div_le_iff₀ hs0).2 k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- `arcsin z` within `2^-68·z` of `T(z)` on `[0, 1/2]`. -/
private theorem sqCr_ideal {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - z * hb sqCrA (z ^ 2)| ≤ 1 / 2 ^ 68 * z := by
  set g : ℝ → ℝ := fun t => Real.arcsin t - t * hb sqCrA (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / √(1 - t ^ 2) - sqDer sqCrA (t ^ 2)) (Set.Icc 0 z) t := by
    intro t ht
    have ht1 : t < 1 := by linarith only [ht.2, h1]
    have ht0 : -1 < t := by linarith only [ht.1]
    exact ((Real.hasDerivAt_arcsin ht0.ne' ht1.ne).sub (sq_hasDeriv sqCrA t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / √(1 - t ^ 2) - sqDer sqCrA (t ^ 2)‖ ≤ 1 / 2 ^ 68 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact sqCr_der (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arcsin_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-- **The polynomial**: within `(101/100)·2^-68·|z|` of `arcsin z` on `[-1/2, 1/2]`. -/
theorem sqCr_approx {z : ℝ} (h : |z| ≤ 1 / 2) :
    |Real.arcsin z - (z + z ^ 3 * hb sqCrP (z ^ 2))| ≤ 101 / 100 / 2 ^ 68 * |z| := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |Real.arcsin t - (t + t ^ 3 * hb sqCrP (t ^ 2))| ≤ 101 / 100 / 2 ^ 68 * t := by
    intro t h0 h1
    have hi := sqCr_ideal h0 h1
    have e2 : t * hb sqCrA (t ^ 2) =
        t + t ^ 3 * hb sqCrP (t ^ 2) +
          t ^ 3 * (1 / 6 - (6004799503160661 / 2 ^ 55 + 6004799503160661 / 2 ^ 109)) := by
      simp only [sqCrA, sqCrP, hb]; push_cast; ring
    rw [e2] at hi
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
    have h3 : t ^ 3 ≤ t / 4 := by
      have := mul_le_mul_of_nonneg_left ht2 h0
      rw [show t ^ 3 = t * t ^ 2 by ring]; linarith only [this]
    have h30 : 0 ≤ t ^ 3 := by positivity
    have := abs_le.1 hi
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, h3, h30, h0]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h ⊢; exact key z hz h
  · have k := key (-z) (by linarith only [hz]) (by rw [abs_of_nonpos hz] at h; exact h)
    rw [abs_of_nonpos hz, Real.arcsin_neg, neg_sq] at *
    rw [show -Real.arcsin z - (-z + (-z) ^ 3 * hb sqCrP (z ^ 2)) =
      -(Real.arcsin z - (z + z ^ 3 * hb sqCrP (z ^ 2))) by ring, abs_neg] at k
    exact k

/-- `|P(v)| ≤ 0.19` on `[0, 1/4]`. -/
theorem sqCrP_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) : |hb sqCrP v| ≤ 19 / 100 := by
  have h := hb_abs_le sqCrP (b := 1 / 4) h0 (by norm_num; exact h1)
  refine h.trans ?_
  have : hbAbs sqCrP (1 / 4) ≤ 19 / 100 := by
    simp only [hbAbs, sqCrP, sqCrT, sqCrTail]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- Polynomial derivative of `v · hb l v` with respect to `v`. -/
def vhbDer : List ℚ → ℕ → List ℚ
  | [], _ => []
  | c :: cs, k => ((k + 1 : ℕ) * c) :: vhbDer cs (k + 1)

private theorem hasDerivAt_hb (l : List ℚ) (v : ℝ) :
    HasDerivAt (fun t => t * hb l t) (hb (vhbDer l 0) v) v := by
  have aux : ∀ (l : List ℚ) (k : ℕ) (v : ℝ),
      HasDerivAt (fun t => t ^ (k + 1) * hb l t) (v ^ k * hb (vhbDer l k) v) v := by
    intro l
    induction l with
    | nil =>
      intro k v
      simp only [hb, vhbDer, mul_zero]; exact hasDerivAt_const v 0
    | cons c cs ih =>
      intro k v
      have e : (fun t : ℝ => t ^ (k + 1) * hb (c :: cs) t) =
          fun t => (c : ℝ) * t ^ (k + 1) + t ^ (k + 2) * hb cs t := by
        funext t; simp only [hb]; ring
      rw [e]
      have h1 : HasDerivAt (fun t : ℝ => (c : ℝ) * t ^ (k + 1))
          ((c : ℝ) * ((k + 1 : ℕ) * v ^ k)) v := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) v).const_mul (c : ℝ)
      have h2 := ih (k + 1) v
      convert h1.add h2 using 1
      simp only [vhbDer, hb]; push_cast; ring
  simpa using aux l 0 v

private theorem vhbDer_sub_Q (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |hb (vhbDer sqCrP 0) v - hb sqCrQ v| ≤ 1 / 2 ^ 14 := by
  let d : List ℚ := List.zipWith (· - ·) (vhbDer sqCrP 0) (sqCrQ ++ List.replicate 12 0)
  have heq : hb (vhbDer sqCrP 0) v - hb sqCrQ v = hb d v := by
    simp [d, vhbDer, sqCrP, sqCrT, sqCrTail, sqCrQ, hb]; ring
  rw [heq]
  have h := hb_abs_le d (b := 1 / 4) h0 (by norm_num; exact h1)
  refine h.trans ?_
  have : hbAbs d (1 / 4) ≤ 1 / 2 ^ 14 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

private theorem vhbDer_lip {t w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    |hb (vhbDer sqCrP 0) t - hb (vhbDer sqCrP 0) w| ≤ 1 * |t - w| := by
  have h := hb_lip (vhbDer sqCrP 0) (b := 1 / 4) ht0 (by norm_num; exact ht1) hw0 (by norm_num; exact hw1)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have : hbLip (vhbDer sqCrP 0) (1 / 4) ≤ 1 := by
    simp only [vhbDer, sqCrP, sqCrT, sqCrTail, hbLip, hbAbs]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- **First-order perturbation**: on `[0, 1/4]`, `w'·P(w') - w·P(w)` is within
`2^-14·|w' - w| + |w' - w|²` of `(w' - w)·Q(w)`. -/
theorem sqCr_wl_deriv {w w' : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) (h0' : 0 ≤ w') (h1' : w' ≤ 1 / 4) :
    |w' * hb sqCrP w' - w * hb sqCrP w - (w' - w) * hb sqCrQ w| ≤
      1 / 2 ^ 14 * |w' - w| + |w' - w| ^ 2 := by
  set g : ℝ → ℝ := fun t => t * hb sqCrP t - t * hb sqCrQ w
  set a := min w w'
  set b := max w w'
  have ha0 : 0 ≤ a := le_min h0 h0'
  have hb1 : b ≤ 1 / 4 := max_le h1 h1'
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt g (hb (vhbDer sqCrP 0) t - hb sqCrQ w) (Set.Icc a b) t := by
    intro t _
    have h1 := hasDerivAt_hb sqCrP t
    have h2 : HasDerivAt (fun y : ℝ => y * hb sqCrQ w) (hb sqCrQ w) t := by
      simpa using (hasDerivAt_id t).mul_const (hb sqCrQ w)
    exact (h1.sub h2).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc a b,
      ‖hb (vhbDer sqCrP 0) t - hb sqCrQ w‖ ≤ 1 / 2 ^ 14 + |w' - w| := by
    intro t ht
    rw [Real.norm_eq_abs]
    have ht0 : 0 ≤ t := ha0.trans ht.1
    have ht1 : t ≤ 1 / 4 := ht.2.trans hb1
    have htw : |t - w| ≤ |w' - w| := by
      have hw_mem : w ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
      have hdiff : b - a = |w' - w| := by
        rcases le_total w w' with hle | hle
        · simp only [a, b, min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
        · simp only [a, b, min_eq_right hle, max_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
      rw [abs_le]
      constructor <;> linarith only [ht.1, ht.2, hw_mem.1, hw_mem.2, hdiff]
    have hlip := vhbDer_lip ht0 ht1 h0 h1
    have hq := vhbDer_sub_Q w h0 h1
    have htri := abs_sub_le (hb (vhbDer sqCrP 0) t) (hb (vhbDer sqCrP 0) w) (hb sqCrQ w)
    linarith only [htri, hlip, hq, htw]
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [g, Real.norm_eq_abs] at hmv
  have heq : w' * hb sqCrP w' - w' * hb sqCrQ w - (w * hb sqCrP w - w * hb sqCrQ w) =
      w' * hb sqCrP w' - w * hb sqCrP w - (w' - w) * hb sqCrQ w := by ring
  rw [heq] at hmv
  calc _ ≤ (1 / 2 ^ 14 + |w' - w|) * |w' - w| := hmv
    _ = 1 / 2 ^ 14 * |w' - w| + |w' - w| ^ 2 := by ring

end Mathri.Atan
