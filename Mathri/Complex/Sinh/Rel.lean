/-
The correctly rounded `sin`, `cos`, `sinh` and `cosh` as relative errors: `2^-53` on the whole
domain, subnormal results included (`Mathri.Complex.Rel`), and how small and how large the products
of the complex `sinh` family are.

No finite binary64 is within `2^-60` of a nonzero multiple of π or `17·2^-65` of an odd multiple of
π/2, so `sin` and `cos` are subnormal at subnormal arguments only; there, and for `sinh`, the
argument itself is a binary64 within `2^-53` of the value, relatively, and the rounding is no farther.
-/
module

public import Mathri.Complex.Err
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Sinh.Spec
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Real.HypTiny
import Mathri.F64.EndsX
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

/-- The unit roundoff `2^-53`. -/
noncomputable abbrev uu : ℝ := 2 ^ (-53 : ℤ)

theorem uu_eq : uu = 1 / 9007199254740992 := by unfold uu; norm_num

theorem val_lt_1024 {x : Binary64} (hx : Fin64 x) : |val x| < 2 ^ (1024 : ℤ) := by
  refine (show |val x| ≤ (Model.posMaxFinite F64.fmt).toReal from
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx).trans_lt ?_
  rw [F64.posMax_eq, show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num)]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

private theorem sq_tiny {t : ℝ} (h1 : |t| ≤ 1 / 2 ^ 26) : |t| ^ 3 ≤ 1 / 2 ^ 52 * |t| := by
  have h0 := abs_nonneg t
  have h2 : |t| ^ 2 ≤ 1 / 2 ^ 52 := by
    calc |t| ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / 2 ^ 52 := by norm_num
  have := mul_le_mul_of_nonneg_right h2 h0
  calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
    _ ≤ _ := this

/-- `|sin t|` against `|t|` for `t ≠ 0`. -/
private theorem sin_tiny {t : ℝ} (h0 : t ≠ 0) :
    |t| - |t| ^ 3 / 6 ≤ |Real.sin t| ∧ |t - Real.sin t| ≤ |t| ^ 3 / 6 := by
  have key : ∀ a : ℝ, 0 < a → a - a ^ 3 / 6 ≤ Real.sin a ∧ Real.sin a ≤ a := fun a ha =>
    ⟨(Real.sin_gt_sub_cube ha).le, (Real.sin_lt ha).le⟩
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain ⟨k1, k2⟩ := key (-t) (by linarith only [h])
    rw [Real.sin_neg] at k1 k2
    rw [abs_of_neg h]
    refine ⟨k1.trans (neg_le_abs _), ?_⟩
    rw [abs_le]; constructor <;> linarith only [k1, k2]
  · obtain ⟨k1, k2⟩ := key t h
    rw [abs_of_pos h]
    refine ⟨k1.trans (le_abs_self _), ?_⟩
    rw [abs_le]; constructor <;> linarith only [k1, k2]

theorem half_le_abs_sin {t : ℝ} (h1 : |t| ≤ 1 / 2 ^ 26) : 1 / 2 * |t| ≤ |Real.sin t| := by
  by_cases h0 : t = 0
  · subst h0; simp
  have h2 := (sin_tiny h0).1
  have h3 := sq_tiny h1
  have := abs_nonneg t
  linarith only [h2, h3, this]

section

variable {f : Binary64 → Binary64} {x : Binary64}

theorem rel_sin (h : Sin.SinSpec64CR f) (hx : Fin64 x) : Rel (f x) (Real.sin (val x)) uu := by
  obtain ⟨h1, h2⟩ := h.1 x hx
  by_cases ht : |val x| ≤ 1 / 2 ^ 26
  · refine ⟨h1, ?_⟩
    rw [h2]
    refine (F64.round_nearest (F64.onGrid_val hx) _).trans ?_
    by_cases h0 : val x = 0
    · rw [h0]; simp
    have h3 := sin_tiny h0
    have h4 := sq_tiny ht
    have := abs_nonneg (val x)
    rw [uu_eq]
    linarith only [h3.1, h3.2, h4, this]
  · exact .of_rn ⟨h1, h2⟩ (.inr ((show (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-61 : ℤ) from
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (by
        have := Sin.d1_sin_lower (F64.onGrid_val hx) (not_le.1 ht).le (val_lt_1024 hx)
        rwa [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num])))

theorem cos_lower64 (hx : Fin64 x) : (2 : ℝ) ^ (-61 : ℤ) ≤ |Real.cos (val x)| := by
  have := Cos.d1_cos_lower (F64.onGrid_val hx) (val_lt_1024 hx)
  rwa [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]

/-- `|sin x| ≥ 2^-1075` for a nonzero binary64, and `≥ 2^(e-1)` for one of at least `2^e`. -/
theorem sin_lower64 (hx : Fin64 x) {e : ℤ} (he : e ≤ -60) (h : (2 : ℝ) ^ e ≤ |val x|) :
    (2 : ℝ) ^ (e - 1) ≤ |Real.sin (val x)| := by
  by_cases ht : |val x| ≤ 1 / 2 ^ 26
  · refine le_trans ?_ (half_le_abs_sin ht)
    rw [zpow_sub₀ (by norm_num), zpow_one]
    linarith only [h]
  · refine (zpow_le_zpow_right₀ (by norm_num) (show e - 1 ≤ -61 by omega)).trans ?_
    have := Sin.d1_sin_lower (F64.onGrid_val hx) (not_le.1 ht).le (val_lt_1024 hx)
    rwa [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]

theorem val_lower64 (hx : Fin64 x) (h : val x ≠ 0) : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| :=
  F64.abs_ge_of_grid (F64.onGrid_val hx) h

theorem rel_cos (h : Cos.CosSpec64CR f) (hx : Fin64 x) : Rel (f x) (Real.cos (val x)) uu :=
  .of_rn (h.1 x hx) (.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (cos_lower64 hx)))

theorem rel_cosh (h : Sinh.CoshSpec64CR f) (hx : Fin64 x) (hl : Real.cosh (val x) < 2 ^ 1024) :
    Rel (f x) (Real.cosh (val x)) uu :=
  .of_rn (h.1 x hx hl) (.inr (by
    rw [abs_of_pos (Real.cosh_pos _)]
    exact le_trans (by rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      (Real.one_le_cosh _)))

theorem abs_le_abs_sinh (t : ℝ) : |t| ≤ |Real.sinh t| := by
  rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg t)

theorem rel_sinh (h : Sinh.SinhSpec64CR f) (hx : Fin64 x) (hl : |Real.sinh (val x)| < 2 ^ 1024) :
    Rel (f x) (Real.sinh (val x)) uu := by
  obtain ⟨h1, h2⟩ := h.1 x hx hl
  have hge := abs_le_abs_sinh (val x)
  by_cases ht : |val x| ≤ 1 / 2 ^ 26
  · refine ⟨h1, ?_⟩
    rw [h2]
    refine (F64.round_nearest (F64.onGrid_val hx) _).trans ?_
    by_cases h0 : val x = 0
    · rw [h0]; simp
    have hs : |val x - Real.sinh (val x)| ≤ |val x| ^ 3 / 2 := by
      have key : ∀ a : ℝ, 0 < a → a ≤ 1 / 2 ^ 26 → a ≤ Real.sinh a ∧ Real.sinh a ≤ a + a ^ 3 / 2 :=
        fun a ha hb => by
          have := Mathri.Real.sinh_tiny ha (lt_of_le_of_lt hb (by norm_num))
          exact ⟨this.1.le, this.2⟩
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [abs_of_neg h] at ht ⊢
        obtain ⟨k1, k2⟩ := key (-val x) (by linarith only [h]) ht
        rw [Real.sinh_neg] at k1 k2
        rw [abs_le]; constructor <;> linarith only [k1, k2]
      · rw [abs_of_pos h] at ht ⊢
        obtain ⟨k1, k2⟩ := key (val x) h ht
        rw [abs_le]; constructor <;> linarith only [k1, k2]
    have h4 := sq_tiny ht
    rw [uu_eq]
    linarith only [hs, h4, hge]
  · refine .of_rn ⟨h1, h2⟩ (.inr (le_trans ?_ hge))
    refine le_trans ?_ (not_le.1 ht).le
    rw [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end

/-! ## Sizes -/

theorem two_pow_le_exp (n : ℕ) {a : ℝ} (h : n * 0.6931471808 ≤ a) : (2 : ℝ) ^ n ≤ Real.exp a := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg n)).trans h

theorem exp_le_two_pow (n : ℕ) {a : ℝ} (h : a ≤ n * 0.6931471803) : Real.exp a ≤ 2 ^ n := by
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  exact h.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg n))

theorem cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith only [abs_nonneg t])
  linarith only [this]

theorem abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by
  rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le

/-- `|sinh t| ≥ 2^n` from `|t| ≥ (n + 2)·log 2`. -/
theorem sinh_ge (n : ℕ) {t : ℝ} (h : (n + 2 : ℕ) * 0.6931471808 ≤ |t|) :
    (2 : ℝ) ^ n ≤ |Real.sinh t| := by
  rw [Real.abs_sinh, Real.sinh_eq]
  have h1 := two_pow_le_exp (n + 2) h
  have h2 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg t])
  have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [pow_add] at h1
  linarith only [h1, h2, h3]

/-! ## The parts -/

theorem csinh_parts (x y : ℝ) :
    (Complex.sinh ⟨x, y⟩).re = Real.sinh x * Real.cos y ∧
      (Complex.sinh ⟨x, y⟩).im = Real.cosh x * Real.sin y := by
  have : Complex.sinh ⟨x, y⟩ = ((Real.sinh x * Real.cos y : ℝ) : ℂ) +
      ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [this, ← Complex.mk_eq_add_mul_I]; exact ⟨rfl, rfl⟩

theorem ccosh_parts (x y : ℝ) :
    (Complex.cosh ⟨x, y⟩).re = Real.cosh x * Real.cos y ∧
      (Complex.cosh ⟨x, y⟩).im = Real.sinh x * Real.sin y := by
  have : Complex.cosh ⟨x, y⟩ = ((Real.cosh x * Real.cos y : ℝ) : ℂ) +
      ((Real.sinh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [this, ← Complex.mk_eq_add_mul_I]; exact ⟨rfl, rfl⟩

theorem csin_parts (x y : ℝ) :
    (Complex.sin ⟨x, y⟩).re = Real.cosh y * Real.sin x ∧
      (Complex.sin ⟨x, y⟩).im = Real.sinh y * Real.cos x := by
  have : Complex.sin ⟨x, y⟩ = ((Real.cosh y * Real.sin x : ℝ) : ℂ) +
      ((Real.sinh y * Real.cos x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I, Complex.sin_add_mul_I]
    push_cast; ring
  rw [this, ← Complex.mk_eq_add_mul_I]; exact ⟨rfl, rfl⟩

theorem ccos_parts (x y : ℝ) :
    (Complex.cos ⟨x, y⟩).re = Real.cosh y * Real.cos x ∧
      (Complex.cos ⟨x, y⟩).im = -(Real.sinh y * Real.sin x) := by
  have : Complex.cos ⟨x, y⟩ = ((Real.cosh y * Real.cos x : ℝ) : ℂ) +
      ((-(Real.sinh y * Real.sin x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.mk_eq_add_mul_I, Complex.cos_add_mul_I]
    push_cast; ring
  rw [this, ← Complex.mk_eq_add_mul_I]; exact ⟨rfl, rfl⟩

end Mathri.Complex
