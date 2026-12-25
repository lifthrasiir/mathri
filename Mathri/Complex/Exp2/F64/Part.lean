/-
One part of `B^(x + iy)` in binary64, `L = log B`: the errors of the products of
`Mathri.Complex.Exp2.F64.Core`, with the ends of the range.

* `X = B^x` within the range: `X·G` for `G` the sine or cosine; and `(X·L)·y` for a tiny `y`, where
  `sin(y·L)` is `y·L` far below an ulp. Where `X` is subnormal the errors are counted in units of the
  least subnormal.
* `B^x` large, a product `P·Q` of two normal factors (`big_close`): the exact part itself, or, where
  `x` was cut, a value beyond binary64 that the exact part exceeds.
-/
module

public import Mathri.Complex.Exp2.F64.Red
public import Mathri.Complex.Sinh.F64.Last
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Exp2

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

theorem uu_u : uu = u := by unfold uu u; norm_num

theorem u_eq : u = 1 / 9007199254740992 := by unfold u; norm_num

/-- The least subnormal. -/
noncomputable abbrev d0 : ℝ := 2 ^ (-1074 : ℤ)

/-- A product that is subnormal, or nearly. -/
theorem sub_close {a g : Binary64} {t : ℝ} (fa : Fin64 a) (fg : Fin64 g)
    (h : |val a * val g - t| ≤ 5 * d0) (ht : |t| ≤ 2 ^ (-1021 : ℤ)) :
    F64.Close64 (a * g) t 3 := by
  have hd : (0 : ℝ) < d0 := by positivity
  have hd1 : d0 ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have ht' : u * |t| ≤ d0 := by
    refine (mul_le_mul_of_nonneg_left ht (by unfold u; positivity)).trans_eq ?_
    unfold u d0
    rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    norm_num
  have ht1 : |t| ≤ 1 := ht.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  have h1 := abs_sub_abs_le_abs_sub (val a * val g) t
  have hm : |val a * val g| ≤ 6 := by linarith only [h1, h, ht1, hd1]
  have f := F64.mul_fin fa fg (hm.trans ((show (6 : ℝ) ≤ 2 ^ (3 : ℤ) by norm_num).trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have h2 := rn_abs_err ⟨f, F64.mul_val f⟩
  rw [show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at h2
  have h3 := abs_sub_le (val (a * g)) (val a * val g) t
  have h4 := mul_le_mul_of_nonneg_left (show |val a * val g| ≤ |t| + 5 * d0 by
    linarith only [h1, h]) (show 0 ≤ u by unfold u; positivity)
  have h5 : u * (|t| + 5 * d0) ≤ 3 / 2 * d0 := by
    have : u * d0 ≤ 1 / 100 * d0 := mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) hd.le
    have e : u * (|t| + 5 * d0) = u * |t| + 5 * (u * d0) := by ring
    rw [e]
    generalize u * |t| = m1 at *
    generalize u * d0 = m2 at *
    generalize d0 = d at *
    linarith only [ht', this, hd]
  refine close64_of_rel f (k := 0) (j := 15 / 2) le_rfl (by norm_num) ?_ (by norm_num)
  rw [zero_mul, zero_add]
  linarith only [h2, h3, h4, h5, h]

/-- `X·G` within the range. -/
theorem small_close {a g : Binary64} {X G : ℝ} (hX : 0 < X)
    (ha : Fin64 a ∧ val a = Model.roundAt F64.fmt X) (hg : Rel g G (43 / 10 * u)) (hG : |G| ≤ 1) :
    F64.Close64 (a * g) (X * G) 3 := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ X
  · have hr : Rel a X u := by
      have := Rel.of_rn ha (.inr (by rwa [abs_of_pos hX]))
      rwa [show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at this
    exact close_mul hr hg (by unfold u; positivity) (by unfold u; positivity)
      (by rw [u_eq]; norm_num) (by rw [uu_u, u_eq]; norm_num)
  · replace h := (not_le.1 h).le
    have h1 := rn_abs_err ha
    rw [abs_of_pos hX, show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at h1
    have huX : u * X ≤ 1 / 2 * d0 := by
      refine (mul_le_mul_of_nonneg_left h (by unfold u; positivity)).trans_eq ?_
      unfold u d0
      rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (1 : ℝ) / 2 * 2 ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) by
          rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num]
      norm_num
    have hg2 := hg.2
    have hg1 := abs_sub_abs_le_abs_sub (val g) G
    have hu1 : 43 / 10 * u * |G| ≤ 1 / 100 :=
      (mul_le_of_le_one_right (by unfold u; positivity) hG).trans (by rw [u_eq]; norm_num)
    have hd : (0 : ℝ) < d0 := by positivity
    refine sub_close ha.1 hg.1 ?_ ?_
    · have e : val a * val g - X * G = (val a - X) * val g + X * (val g - G) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hX]
      have a1 : |val a - X| * |val g| ≤ (3 / 2 * d0) * (101 / 100) :=
        mul_le_mul (by linarith only [h1, huX]) (by linarith only [hg1, hg2, hu1, hG])
          (abs_nonneg _) (by positivity)
      have a2 : X * |val g - G| ≤ X * (43 / 10 * u) :=
        mul_le_mul_of_nonneg_left
          (hg2.trans (mul_le_of_le_one_right (by unfold u; positivity) hG)) hX.le
      linarith only [a1, a2, huX, hd]
    · rw [abs_mul, abs_of_pos hX]
      exact ((mul_le_of_le_one_right hX.le hG).trans h).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `(X·L)·y` within the range, for a tiny `y ≈ G`. -/
theorem tiny_close {a cL y : Binary64} {X L G : ℝ} (hX : 0 < X) (hX1 : X ≤ 2 ^ (1010 : ℤ))
    (ha : Fin64 a ∧ val a = Model.roundAt F64.fmt X) (hL : Rel cL L u) (hL0 : 1 / 2 ≤ L)
    (hL1 : L ≤ 3) (hy : Rel y G (1 / 2 ^ 100)) (hG : |G| ≤ 1 / 2 ^ 80) :
    F64.Close64 (a * cL * y) (X * L * G) 3 := by
  have hL' : 0 < L := by linarith only [hL0]
  have hXL : 0 < X * L := mul_pos hX hL'
  by_cases h : (2 : ℝ) ^ (-1020 : ℤ) ≤ X
  · have hr : Rel a X u := by
      have := Rel.of_rn ha (.inr (by
        rw [abs_of_pos hX]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h))
      rwa [show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at this
    have hp : Rel (a * cL) (X * L) (31 / 10 * u) := by
      refine hr.mul hL (by unfold u; positivity) (by rw [u_eq]; norm_num) (.inr ⟨?_, ?_⟩)
        (by rw [u_eq]; norm_num)
      · rw [abs_of_pos hXL]
        calc (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (-1020 : ℤ) * (1 / 2) := by
              rw [show (-1021 : ℤ) = -1020 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
          _ ≤ _ := mul_le_mul h hL0 (by norm_num) hX.le
      · rw [abs_of_pos hXL]
        calc X * L ≤ 2 ^ (1010 : ℤ) * 2 ^ (2 : ℤ) :=
              mul_le_mul hX1 (hL1.trans (by norm_num)) hL'.le (by positivity)
          _ ≤ _ := by
              rw [← zpow_add₀ (by norm_num)]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact close_mul hp hy (by unfold u; positivity) (by positivity)
      (by rw [u_eq]; norm_num) (by rw [uu_u, u_eq]; norm_num)
  · replace h := (not_le.1 h).le
    set q : ℝ := 2 ^ (-1020 : ℤ) with hq
    have hq0 : 0 < q := by positivity
    have hd : d0 ≤ q := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hq1 : q ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have h1 := rn_abs_err ha
    rw [abs_of_pos hX, show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at h1
    have huq : ∀ z : ℝ, 0 ≤ z → u * z ≤ z := fun z hz =>
      mul_le_of_le_one_left hz (by rw [u_eq]; norm_num)
    have a1 : |val a| ≤ 3 * q := by
      have := abs_sub_abs_le_abs_sub (val a) X
      rw [abs_of_pos hX] at this
      linarith only [this, h1, huq X hX.le, h, hd]
    have a2 : |val cL| ≤ 6 := by
      have h2 := hL.2
      have := abs_sub_abs_le_abs_sub (val cL) L
      rw [abs_of_pos hL'] at this h2
      linarith only [this, h2, huq L hL'.le, hL1]
    have a3 : |val a * val cL| ≤ 18 * q := by
      rw [abs_mul]
      refine (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have f := F64.mul_fin ha.1 hL.1 (a3.trans ((show 18 * q ≤ 2 ^ (5 : ℤ) by
      norm_num; linarith only [hq1]).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    have h3 := rn_abs_err ⟨f, F64.mul_val f⟩
    rw [show (2 : ℝ) ^ (-53 : ℤ) = u by unfold u; norm_num] at h3
    have a4 : |val (a * cL)| ≤ 40 * q := by
      have := abs_sub_abs_le_abs_sub (val (a * cL)) (val a * val cL)
      linarith only [this, h3, huq _ (abs_nonneg (val a * val cL)), a3, hd, hq0]
    have a5 : |val y| ≤ 2 * (1 / 2 ^ 80) := by
      have h4 := hy.2
      have h5 := abs_sub_abs_le_abs_sub (val y) G
      have h6 : 1 / 2 ^ 100 * |G| ≤ |G| := mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
      linarith only [h4, h5, h6, hG]
    have hsm : q * (1 / 2 ^ 70) ≤ d0 := by
      rw [hq, show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a6 : |val (a * cL) * val y| ≤ d0 := by
      rw [abs_mul]
      refine (mul_le_mul a4 a5 (abs_nonneg _) (by positivity)).trans (le_trans ?_ hsm)
      norm_num; linarith only [hq0]
    have a7 : |X * L * G| ≤ d0 := by
      rw [abs_mul, abs_of_pos hXL]
      refine (mul_le_mul (mul_le_mul h hL1 hL'.le hq0.le) hG (abs_nonneg _)
        (by positivity)).trans (le_trans ?_ hsm)
      norm_num; linarith only [hq0]
    refine sub_close f hy.1 ?_ (a7.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    refine (abs_sub _ _).trans ?_
    have : (0 : ℝ) < d0 := by positivity
    linarith only [a6, a7, this]

/-- The last product of two normal factors: the value itself, or one beyond binary64 that it
exceeds. -/
theorem big_close {P Q : Binary64} {p q r : ℝ} (hP : Rel P p (545 / 100 * u)) (hQ : Rel Q q u)
    (h : r = p * q ∨ ((2 : ℝ) ^ 1026 ≤ |p * q| ∧ |p * q| ≤ |r| ∧ (r < 0 ↔ p * q < 0))) :
    F64.Close64 (P * Q) r 3 := by
  rcases h with rfl | ⟨h1, h2, h3⟩
  · exact close_mul hP hQ (by unfold u; positivity) (by unfold u; positivity)
      (by rw [u_eq]; norm_num) (by rw [uu_u, u_eq]; norm_num)
  · have hz := mul_rel (by unfold u; positivity) hP.2 hQ.2
    have hz' : |val P * val Q - p * q| ≤ 1 / 2 * |p * q| :=
      hz.trans (mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _))
    have h4 := abs_sub_abs_le_abs_sub (p * q) (val P * val Q)
    rw [abs_sub_comm] at h4
    have h0 : p * q ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h1
      exact absurd h1 (not_le.2 (pow_pos (by norm_num) _))
    rw [mul_big hP.1 hQ.1 (by
      rw [show 1026 = 1025 + 1 by norm_num, pow_succ] at h1
      generalize (2 : ℝ) ^ 1025 = M at h1 ⊢
      linarith only [h1, h4, hz'])]
    refine .inr ⟨infOf64_congr ((sign_rel (by norm_num) hz' h0).2.trans h3.symm), ?_⟩
    have hm : F64.max64 < 2 ^ 1026 := by
      rw [F64.max64_def]
      exact (sub_lt_self _ (by positivity)).trans (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    exact hm.trans_le ((h1.trans h2).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (ulp64_nonneg _))))

/-- A tiny `y`, as `sin(y·L)/L`. -/
theorem tiny_sin {y : Binary64} {L : ℝ} (hy : Fin64 y) (hL0 : 1 / 2 ≤ L) (hL1 : L ≤ 3)
    (h : |val y| ≤ 1 / 2 ^ 90) :
    Rel y (Real.sin (val y * L) / L) (1 / 2 ^ 100) ∧ |Real.sin (val y * L) / L| ≤ 1 / 2 ^ 85 ∧
      |val y| ≤ 2 * |Real.sin (val y * L) / L| := by
  have hL : 0 < L := by linarith only [hL0]
  have ht : |val y * L| ≤ 1 / 2 ^ 88 := by
    rw [abs_mul, abs_of_pos hL]
    exact (mul_le_mul h hL1 hL.le (by positivity)).trans (by norm_num)
  have hb := Real.sin_bound (ht.trans (by norm_num))
  have e : val y - Real.sin (val y * L) / L = (val y * L - Real.sin (val y * L)) / L := by
    field_simp
  have ey : val y = (val y * L) / L := by field_simp
  have ht0 := abs_nonneg (val y * L)
  generalize val y * L = t at *
  have h3 : |t| ^ 3 ≤ |t| * (1 / 2 ^ 170) := by
    rw [pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    exact (pow_le_pow_left₀ ht0 ht 2).trans (by norm_num)
  have h4 : |t| ^ 5 ≤ |t| ^ 3 := pow_le_pow_of_le_one ht0 (ht.trans (by norm_num)) (by norm_num)
  have h5 : |t - Real.sin t| ≤ |t| * (1 / 2 ^ 101) := by
    have := abs_sub_le t (t - t ^ 3 / 6) (Real.sin t)
    rw [abs_sub_comm (t - t ^ 3 / 6), show t - (t - t ^ 3 / 6) = t ^ 3 / 6 by ring, abs_div,
      abs_pow, abs_of_pos (show (0 : ℝ) < 6 by norm_num)] at this
    norm_num at h3 ⊢
    linarith only [this, hb, h3, h4, ht0]
  have h6 := abs_sub_abs_le_abs_sub t (Real.sin t)
  have h7 : |t| ≤ 2 * |Real.sin t| := by norm_num at h5; linarith only [h5, h6, ht0]
  refine ⟨⟨hy, ?_⟩, ?_, ?_⟩
  · rw [e, abs_div, abs_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    norm_num at h5 ⊢; linarith only [h5, h7]
  · rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    have h8 := abs_sub_abs_le_abs_sub (Real.sin t) t
    rw [abs_sub_comm] at h8
    norm_num at h5 ht ⊢
    linarith only [h8, h5, ht, hL0]
  · rw [ey, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h7 (abs_nonneg _)

end Mathri.Complex.Exp2
