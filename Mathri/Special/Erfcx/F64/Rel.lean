/-
Rounded products and quotients in binary64 round-to-nearest, with relative errors, for `erfcx`.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem hη1000 : η ≤ 1 / 2 ^ 75 * (1 / 2 ^ 1000) := by
  rw [show η = 2 ^ (-(1075 : ℤ)) from rfl, zpow_neg, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ 1075 by norm_cast]
  norm_num

/-- A product in range, in round-to-nearest. -/
theorem mulN {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hr : |val a * val b| ≤ (Model.posMaxFinite fmt).toReal) :
    Fin64 (ExecFloat.Binary.mul a b .nearest) ∧
      |val (ExecFloat.Binary.mul a b .nearest) - val a * val b| ≤ u * |val a * val b| + η := by
  have h : Fin64 (ExecFloat.Binary.mul a b .nearest) ∧
      val (ExecFloat.Binary.mul a b .nearest) = Model.roundAt fmt (val a * val b) .nearest := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_mul]
    exact Model.mul_finite_roundAt fmt_ieee ha hb hr
  exact ⟨h.1, by rw [h.2]; exact roundAt_err _⟩

theorem addN {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hr : |val a + val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.add a b .nearest) ∧
      |val (ExecFloat.Binary.add a b .nearest) - (val a + val b)| ≤ u * |val a + val b| + η := by
  obtain ⟨f, v⟩ := addM_spec .nearest ha hb hr
  exact ⟨f, by rw [v]; exact roundAt_err _⟩

theorem divN {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b .nearest) ∧
      |val (ExecFloat.Binary.div a b .nearest) - val a / val b| ≤ u * |val a / val b| + η := by
  obtain ⟨f, v⟩ := divM_spec .nearest ha hb hb0 hr
  exact ⟨f, by rw [v]; exact roundAt_err _⟩

/-- The product of two approximations: at most `(1 + 2^-48)` times the exact one. -/
theorem prod_near {a b a' b' α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : α ≤ 1 / 2 ^ 49) (hβ : β ≤ 1 / 2 ^ 49) (h1 : |a' - a| ≤ α * a) (h2 : |b' - b| ≤ β * b) :
    |a' * b' - a * b| ≤ (α + β + 1 / 2 ^ 98) * (a * b) := by
  have e : a' * b' - a * b = (a' - a) * (b' - b) + (a' - a) * b + a * (b' - b) := by ring
  have t1 : |(a' - a) * (b' - b)| ≤ (α * a) * (β * b) := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have t2 : |(a' - a) * b| ≤ α * a * b := by
    rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_right h1 hb.le
  have t3 : |a * (b' - b)| ≤ a * (β * b) := by
    rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left h2 ha.le
  have t4 : α * β ≤ 1 / 2 ^ 98 :=
    (mul_le_mul hα hβ hβ0 (by positivity)).trans (by norm_num)
  have t5 := mul_le_mul_of_nonneg_right t4 (mul_pos ha hb).le
  have t6 := abs_add_le ((a' - a) * (b' - b) + (a' - a) * b) (a * (b' - b))
  have t7 := abs_add_le ((a' - a) * (b' - b)) ((a' - a) * b)
  rw [e]
  linarith only [t1, t2, t3, t5, t6, t7]

/-- **A rounded product of two approximations.** -/
theorem mul_rel {a b a' b' y α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : α ≤ 1 / 2 ^ 49) (hβ : β ≤ 1 / 2 ^ 49) (h1 : |a' - a| ≤ α * a) (h2 : |b' - b| ≤ β * b)
    (hy : |y - a' * b'| ≤ u * |a' * b'| + η) (hmin : 1 / 2 ^ 1000 ≤ a * b) :
    |y - a * b| ≤ (α + β + 1 / 2 ^ 53 + 1 / 2 ^ 70) * (a * b) := by
  have hp := prod_near ha hb hα0 hβ0 hα hβ h1 h2
  have hab := mul_pos ha hb
  have hc : (α + β + 1 / 2 ^ 98) * (a * b) ≤ 1 / 2 ^ 47 * (a * b) := by
    refine mul_le_mul_of_nonneg_right ?_ hab.le
    linarith only [hα, hβ, show (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 49 + 1 / 2 ^ 98 ≤ 1 / 2 ^ 47 by norm_num]
  have h3 := abs_sub_abs_le_abs_sub (a' * b') (a * b)
  rw [abs_of_pos hab] at h3
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hy
  have h4 := abs_sub_le y (a' * b') (a * b)
  have h5 := hη1000
  have h6 := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 75)
  linarith only [hp, hc, h3, hy, h4, h5, h6, hab]

/-- A relative error `2^-50` is at most 8 ulp. -/
theorem close3 {y F : ℝ} (hF : 0 < F) (h : |y - F| ≤ 1 / 2 ^ 50 * F) :
    |y - F| ≤ 2 ^ (3 : ℤ) * ulp F := by
  have := ulp_ge F
  rw [abs_of_pos hF, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have e : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  rw [e]; linarith only [h, this]

end Mathri.Special.Erfcx
