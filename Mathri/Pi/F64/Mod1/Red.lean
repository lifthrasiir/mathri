/-
The one-step reduction of the table-free binary64 `sinpi`, `cospi` and `tanpi`: `x` minus its
nearest multiple of a step `2^e` (1, or 1/2 for `tanpi`), read off the sum with `1.5·2^(52+e)`:

    kf = y + C;  k = kf - C;  t = x - k          C = 1.5·2^(52+e)

`k = K·2^e`, `|y - k| ≤ 2^e/2`, and the low bits of `kf`'s word are those of `K` (`shift_spec`). For
`y = x` with `|x| ≥ 2^-60` the difference is exact (`red_exact`). `cospi` takes `y = a - 1/2` and
`t = (k + 1/2) - a` on `a = |x|`, exact but for `a < 1/4`, where it is within `2^-55` (`red_cos`).
The signs: `flipD y s` flips the sign of `y` by the sign word `s` (`flipD_spec`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.EndsZ
import Mathri.F64.Next
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The shift -/

/-- The shifting constant of step 1 (`half = false`) or 1/2: `1.5·2^52`, `1.5·2^51`. -/
def wShift (half : Bool) : Nat := if half then 0x4328000000000000 else 0x4338000000000000

/-- The exponent of the step. -/
def stepE (half : Bool) : ℤ := if half then -1 else 0

theorem wShift_val (half : Bool) : Fin64 (f64w (wShift half)) ∧
    val (f64w (wShift half)) = 3 * 2 ^ 51 * (2 : ℝ) ^ stepE half := by
  cases half
  · have h : Fin64 (f64w 0x4338000000000000) ∧ val (f64w 0x4338000000000000) = ((3 * 2 ^ 51 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [stepE, Bool.false_eq_true, ↓reduceIte]; norm_num
  · have h : Fin64 (f64w 0x4328000000000000) ∧ val (f64w 0x4328000000000000) = ((3 * 2 ^ 50 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [stepE, ↓reduceIte]; norm_num

theorem step_cases (half : Bool) : (2 : ℝ) ^ stepE half = 1 ∨ (2 : ℝ) ^ stepE half = 1 / 2 := by
  cases half <;> simp [stepE]

theorem step_int (half : Bool) : ∃ m : ℤ, (1 : ℝ) = m * 2 ^ stepE half := by
  cases half
  · exact ⟨1, by simp [stepE]⟩
  · exact ⟨2, by simp [stepE]⟩

/-- **The shift**: `K`, the multiple of the step nearest to `y`, from the sum with the constant. -/
theorem shift_spec (half : Bool) {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 44) :
    ∃ K : ℤ, |K| ≤ 2 ^ 46 ∧
      (ExecFloat.Binary.toNatBits (y + f64w (wShift half)) : ℤ) % 4 = K % 4 ∧
      Fin64 (y + f64w (wShift half) - f64w (wShift half)) ∧
      val (y + f64w (wShift half) - f64w (wShift half)) = K * 2 ^ stepE half ∧
      |val y - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2 := by
  obtain ⟨fC, vC⟩ := wShift_val half
  set C := f64w (wShift half)
  set g : ℝ := 2 ^ stepE half with hg
  have hgc := step_cases half
  rw [← hg] at hgc
  have hg0 : 0 < g := by rcases hgc with h | h <;> rw [h] <;> norm_num
  have hY := abs_le.1 hy
  have hE : -1 ≤ stepE half ∧ stepE half ≤ 0 := by cases half <;> simp [stepE]
  -- the integer nearest to `y/g`, and the grid point `n·g`
  set k0 : ℤ := round (val y / g) with hk0
  have hk1 : |val y / g - k0| ≤ 1 / 2 := abs_sub_round _
  have hyg : |val y / g| ≤ 2 ^ 45 := by
    rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    rcases hgc with h | h <;> rw [h] <;> linarith only [hy]
  have hk2 : |(k0 : ℝ)| < 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (k0 : ℝ) (val y / g)
    rw [abs_sub_comm] at this; linarith only [this, hk1, hyg]
  have hk3 : |k0| < 2 ^ 46 := by rw [← Int.cast_abs] at hk2; exact_mod_cast hk2
  have gk : OnGrid (((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * g) :=
    onGrid_of_int _ _ (by rw [abs_lt] at hk3 ⊢; omega) (by omega)
  have hz : |val y + val C| ≤ 2 ^ (1023 : ℤ) := by
    have : |val y + val C| ≤ 2 ^ 60 := by
      rw [vC, abs_le]
      rcases hgc with h | h <;> rw [h] <;> constructor <;> linarith only [hY.1, hY.2]
    exact this.trans (by norm_num)
  have fkf : Fin64 (y + C) := add_fin fy fC hz
  have hnear : |val (y + C) - (val y + val C)| ≤ g / 2 := by
    rw [add_val fkf]
    refine (round_nearest gk _).trans ?_
    rw [vC, show ((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * g - (val y + 3 * 2 ^ 51 * g) =
      -(val y / g - k0) * g by push_cast; field_simp; ring, abs_mul, abs_neg, abs_of_pos hg0]
    have := mul_le_mul_of_nonneg_right hk1 hg0.le
    linarith only [this]
  -- `y + C` is a multiple of `g`
  have hlo : (2 : ℝ) ^ (52 + stepE half) ≤ |val (y + C)| := by
    rw [zpow_add₀ (by norm_num), ← hg, show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
    refine le_trans ?_ (le_abs_self _)
    have h1 := (abs_le.1 hnear).1
    rw [vC] at h1
    rcases hgc with h | h <;> rw [h] at h1 ⊢ <;> linarith only [h1, hY.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fkf) _ hlo
  rw [show 52 + stepE half - 52 = stepE half by ring, ← hg] at hn
  set K : ℤ := n - 3 * 2 ^ 51 with hK
  have hKy : |val y - K * g| ≤ g / 2 := by
    rw [show val y - K * g = -(val (y + C) - (val y + val C)) by
      rw [hn, vC, hK]; push_cast; ring, abs_neg]; exact hnear
  have hKb : |(K : ℝ)| < 2 ^ 46 := by
    have h1 := abs_sub_abs_le_abs_sub (K * g) (val y)
    rw [abs_sub_comm, abs_mul, abs_of_pos hg0] at h1
    rcases hgc with h | h <;> rw [h] at h1 hKy <;> linarith only [h1, hKy, hy]
  have hKi : |K| < 2 ^ 46 := by rw [← Int.cast_abs] at hKb; exact_mod_cast hKb
  have hKi' := abs_lt.1 hKi
  have gK : OnGrid ((K : ℝ) * g) := onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  have hv : val (y + C) - val C = K * g := by rw [hn, vC, hK]; push_cast; ring
  have fs : Fin64 (y + C - C) := sub_fin fkf fC (by
    rw [hv, abs_mul, abs_of_pos hg0]
    have : |(K : ℝ)| * g ≤ 2 ^ 46 := by
      rcases hgc with h | h <;> rw [h] <;> linarith only [hKb, abs_nonneg (K : ℝ)]
    exact this.trans (by norm_num))
  refine ⟨K, hKi.le, ?_, fs, ?_, hKy⟩
  · have hw := toNatBits_mod_normal (y + C) fkf n (stepE half) (by rw [hn]) (by omega) (by omega)
      (by omega)
    omega
  · rw [sub_exact fs (by rw [hv]; exact gK), hv]

/-! ## The differences -/

/-- `x - K·2^e` is a grid point, and 0 or at least `2^-112`, for `|x| ≥ 2^-60`. -/
theorem red_grid (half : Bool) {x : ℝ} (gx : OnGrid x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |x|) {K : ℤ}
    (hK : |x - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2) :
    OnGrid (x - K * 2 ^ stepE half) ∧
      (x - K * 2 ^ stepE half = 0 ∨ (2 : ℝ) ^ (-112 : ℤ) ≤ |x - K * 2 ^ stepE half|) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨gx, .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo)⟩
  · have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have hx : (2 : ℝ) ^ (-2 : ℤ) ≤ |x| := by
      have h1 := abs_sub_abs_le_abs_sub ((K : ℝ) * 2 ^ stepE half) x
      rw [abs_sub_comm, abs_mul] at h1
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      rcases step_cases half with h | h <;> rw [h] at h1 hK <;> norm_num at h1 hK <;>
        linarith only [h1, hK, hK1]
    obtain ⟨n, hn⟩ := exists_int_of_le gx (-2) hx
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x - K * 2 ^ stepE half = m * 2 ^ (-54 : ℤ) := by
      cases half
      · refine ⟨n - K * 2 ^ 54, ?_⟩
        rw [hn]; simp only [stepE, Bool.false_eq_true, ↓reduceIte]; push_cast; norm_num; ring
      · refine ⟨n - K * 2 ^ 53, ?_⟩
        rw [hn]; simp only [stepE, ↓reduceIte]; push_cast; norm_num; ring
    rw [hm] at hK ⊢
    have hp : (0 : ℝ) < 2 ^ (-54 : ℤ) := by positivity
    rw [abs_mul, abs_of_pos hp] at hK ⊢
    have hm1 : |(m : ℝ)| ≤ 2 ^ 53 := by
      have : |(m : ℝ)| * 2 ^ (-54 : ℤ) ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
        refine hK.trans ?_
        rcases step_cases half with h | h <;> rw [h] <;> norm_num
      exact le_of_mul_le_mul_right this hp
    have hm2 : |m| ≤ 2 ^ 53 := by rw [← Int.cast_abs] at hm1; exact_mod_cast hm1
    refine ⟨onGrid_of_int_le _ _ hm2 (by norm_num), ?_⟩
    by_cases h0 : m = 0
    · left; rw [h0]; simp
    · right
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      calc (2 : ℝ) ^ (-112 : ℤ) ≤ 1 * 2 ^ (-54 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right this hp.le

/-- **The reduction of `sinpi` and `tanpi`**, exact. -/
theorem red_exact (half : Bool) {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (x + f64w (wShift half)) : ℤ) % 4 = K % 4 ∧
      Fin64 (x - (x + f64w (wShift half) - f64w (wShift half))) ∧
      val (x - (x + f64w (wShift half) - f64w (wShift half))) = val x - K * 2 ^ stepE half ∧
      |val x - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2 ∧
      (val x - K * 2 ^ stepE half = 0 ∨ (2 : ℝ) ^ (-112 : ℤ) ≤ |val x - K * 2 ^ stepE half|) := by
  obtain ⟨K, -, hw, fs, vs, hK⟩ := shift_spec half fx (hhi.le.trans (by norm_num))
  obtain ⟨hg, h0⟩ := red_grid half (onGrid_val fx) hlo hK
  have ft : Fin64 (x - (x + f64w (wShift half) - f64w (wShift half))) := sub_fin fx fs (by
    rw [vs]; refine hK.trans ?_
    rcases step_cases half with h | h <;> rw [h] <;> norm_num)
  exact ⟨K, hw, ft, by rw [sub_exact ft (by rw [vs]; exact hg), vs], hK, h0⟩

theorem half_val : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  have h : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = ((1 / 2 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  refine ⟨h.1, h.2.trans (by norm_num)⟩

/-- The program's `t` of `cospi`, on `a = |x|`. -/
def tCos (a : Binary64) : Binary64 :=
  (a - f64w 0x3fe0000000000000 + f64w (wShift false) - f64w (wShift false) +
    f64w 0x3fe0000000000000) - a

private theorem grid_half : OnGrid (1 / 2 : ℝ) := by
  have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); convert this using 1; norm_num

private theorem grid_quarter : OnGrid (1 / 4 : ℝ) := by
  have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num); convert this using 1; norm_num

/-- `a - 1/2` is exact from `a = 1/4` on. -/
private theorem sub_half_grid {a : ℝ} (ga : OnGrid a) (h : 1 / 4 ≤ a) (h43 : a < 2 ^ 43) : OnGrid (a - 1 / 2) := by
  rcases le_or_gt a 1 with h1 | h1
  · have := sterbenz ga grid_half (by linarith only [h1]) (by linarith only [h])
    rw [← this]; exact onGrid_roundAt _
  · obtain ⟨E, hE0, hE1, hE2⟩ : ∃ E : ℤ, 0 ≤ E ∧ (2 : ℝ) ^ E ≤ a ∧ a < 2 ^ (E + 1) := by
      obtain ⟨E, h2, h3⟩ := exists_binade (show a ≠ 0 by linarith only [h1])
      rw [abs_of_pos (by linarith only [h1])] at h2 h3
      refine ⟨E, ?_, h2, h3⟩
      by_contra hn; push Not at hn
      have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_zero] at this; linarith only [this, h3, h1]
    have hE43 : E < 43 := by
      have : (2 : ℝ) ^ E < 2 ^ (43 : ℤ) := hE1.trans_lt (by norm_num at h43 ⊢; exact h43)
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
    obtain ⟨n, hn⟩ := exists_int_of_le ga E (by rwa [abs_of_pos (by linarith only [h1])])
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 51 - E := ⟨(51 - E).toNat, by omega⟩
    have hp := two_zpow_pos (E - 52)
    have e2 : (1 / 2 : ℝ) = ((2 ^ j : ℤ) : ℝ) * 2 ^ (E - 52) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hj, show 51 - E + (E - 52) = -1 by ring]
      norm_num
    have hn2 : (n : ℝ) < 2 ^ 53 := by
      rw [hn, show E + 1 = 53 + (E - 52) by ring, zpow_add₀ (by norm_num)] at hE2
      have := lt_of_mul_lt_mul_right hE2 hp.le
      norm_num at this ⊢; exact this
    have hj0 : (0 : ℝ) < ((2 ^ j : ℤ) : ℝ) := by positivity
    have hnj : 0 < ((n - 2 ^ j : ℤ) : ℝ) := by
      have : 0 < ((n - 2 ^ j : ℤ) : ℝ) * 2 ^ (E - 52) := by
        push_cast at e2 ⊢; rw [sub_mul, ← e2, ← hn]; linarith only [h1]
      exact pos_of_mul_pos_left this hp.le
    have hb : |n - 2 ^ j| < 2 ^ 53 := by
      have h3 : 0 < n - 2 ^ j := by exact_mod_cast hnj
      have h4 : ((n - 2 ^ j : ℤ) : ℝ) < 2 ^ 53 := by
        push_cast at hj0 ⊢; linarith only [hn2, hj0]
      rw [abs_of_pos h3]; exact_mod_cast h4
    have := onGrid_of_int (n - 2 ^ j) (E - 52) hb (by omega)
    rwa [show ((n - 2 ^ j : ℤ) : ℝ) * 2 ^ (E - 52) = a - 1 / 2 by
      push_cast at e2 ⊢; rw [sub_mul, ← e2, ← hn]] at this

/-- **The reduction of `cospi`** on `a ≥ 0`: `t = K + 1/2 - a`, exact, or, for `a < 1/4`,
within `2^-55`; and `|t| ≤ 1/2`. -/
theorem red_cos {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (hhi : val a < 2 ^ 43) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (a - f64w 0x3fe0000000000000 + f64w (wShift false)) : ℤ) % 4 =
        K % 4 ∧ Fin64 (tCos a) ∧ |val (tCos a)| ≤ 1 / 2 ∧
      (val (tCos a) = 0 ∨ (2 : ℝ) ^ (-112 : ℤ) ≤ |val (tCos a)|) ∧
      (val (tCos a) = K + 1 / 2 - val a ∨
        (1 / 4 ≤ |val (tCos a)| ∧ |val (tCos a) - (K + 1 / 2 - val a)| ≤ 2 ^ (-55 : ℤ))) := by
  obtain ⟨fh, vh⟩ := half_val
  set hf := f64w 0x3fe0000000000000 with hhf
  have hz : |val a - val hf| ≤ 2 ^ 43 := by
    rw [vh, abs_le]; constructor <;> linarith only [h0, hhi]
  have fy : Fin64 (a - hf) := sub_fin fa fh (hz.trans (by norm_num))
  have vy : val (a - hf) = Model.roundAt fmt (val a - 1 / 2) := by rw [sub_val fy, vh]
  have hy : |val (a - hf)| ≤ 2 ^ 44 := by
    have := round_err (val a - 1 / 2)
    rw [← vy] at this
    rw [vh] at hz
    have h1 := abs_le_of_sub this
    have h2 : u * |val a - 1 / 2| ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ u)).trans (by norm_num)
    have hη : η ≤ 1 / 4 := by norm_num
    linarith only [h1, h2, hη, hz]
  obtain ⟨K, hKb, hw, fk, vk, hK⟩ := shift_spec false fy hy
  simp only [stepE, Bool.false_eq_true, ↓reduceIte, zpow_zero, mul_one] at vk hK
  have ht : tCos a = (a - hf + f64w (wShift false) - f64w (wShift false) + hf) - a := rfl
  set k := a - hf + f64w (wShift false) - f64w (wShift false)
  have hKi := abs_le.1 hKb
  have hKr : |(K : ℝ)| ≤ 2 ^ 46 := by rw [← Int.cast_abs]; exact_mod_cast hKb
  have hKr' := abs_le.1 hKr
  -- `c = K + 1/2`, exact
  have gc : OnGrid ((K : ℝ) + 1 / 2) := by
    have := onGrid_of_int (2 * K + 1) (-1) (by rw [abs_lt]; omega) (by norm_num)
    convert this using 1; push_cast; norm_num; ring
  have fc : Fin64 (k + hf) := add_fin fk fh (by
    rw [vk, vh]
    have : |(K : ℝ) + 1 / 2| ≤ 2 ^ 47 := by
      rw [abs_le]; constructor <;> linarith only [hKr'.1, hKr'.2]
    exact this.trans (by norm_num))
  have vc : val (k + hf) = K + 1 / 2 := by
    rw [add_exact fc (by rw [vk, vh]; exact gc), vk, vh]
  have ft : Fin64 (tCos a) := by
    rw [ht]; refine sub_fin fc fa ?_
    rw [vc]
    have : |(K : ℝ) + 1 / 2 - val a| ≤ 2 ^ 48 := by
      rw [abs_le]; constructor <;> linarith only [hKr'.1, hKr'.2, h0, hhi]
    exact this.trans (by norm_num)
  set T := Model.roundAt fmt (val a - (K + 1 / 2)) with vt
  have vT : val (tCos a) = -T := by
    rw [ht] at ft ⊢
    rw [sub_val ft, vc, vt, ← Model.roundAt_neg_nearest, neg_sub]
  -- the statement on `T`
  suffices h : |T| ≤ 1 / 2 ∧ (T = 0 ∨ (2 : ℝ) ^ (-112 : ℤ) ≤ |T|) ∧ (T = val a - (K + 1 / 2) ∨
      (1 / 4 ≤ |T| ∧ |T - (val a - (K + 1 / 2))| ≤ 2 ^ (-55 : ℤ))) by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨K, hw, ft, by rw [vT, abs_neg]; exact h1, by rw [vT, abs_neg, neg_eq_zero]; exact h2, ?_⟩
    rw [vT, abs_neg]
    refine h3.imp (fun h => by rw [h]; ring) (fun h => ⟨h.1, ?_⟩)
    rw [show -T - ((K : ℝ) + 1 / 2 - val a) = -(T - (val a - (K + 1 / 2))) by ring, abs_neg]
    exact h.2
  have hKa := abs_le.1 hK
  rcases lt_or_ge (val a) (1 / 4) with h4 | h4
  · -- `a < 1/4`: `y ∈ [-1/2, -1/4]`, and `K` is 0 or -1
    have hy1 : -(1 / 2) ≤ val (a - hf) := by
      rw [vy]; exact rn_ge (onGrid_neg grid_half) (by linarith only [h0])
    have hy2 : val (a - hf) ≤ -(1 / 4) := by
      rw [vy]; exact rn_le (onGrid_neg grid_quarter) (by linarith only [h4])
    have hKc : K = 0 ∨ K = -1 := by
      have h3 : (-2 : ℝ) < K := by linarith only [hKa.1, hKa.2, hy1]
      have h5 : (K : ℝ) < 1 := by linarith only [hKa.1, hKa.2, hy2]
      have h3' : (-2 : ℤ) < K := by exact_mod_cast h3
      have h5' : K < 1 := by exact_mod_cast h5
      omega
    have key : 1 / 4 ≤ |T| ∧ |T| ≤ 1 / 2 ∧
        |T - (val a - (K + 1 / 2))| ≤ 2 ^ (-55 : ℤ) := by
      rcases eq_or_lt_of_le h0 with ha0 | ha0
      · -- `a = 0`
        have hv : T = -(K + 1 / 2) := by
          rw [vt, ← ha0, zero_sub, roundAt_of_onGrid (onGrid_neg gc)]
        rw [hv, ← ha0]
        refine ⟨?_, ?_, by rw [zero_sub, sub_self, abs_zero]; positivity⟩ <;>
          rcases hKc with h | h <;> rw [h] <;> norm_num
      have e1 : |val (a - hf) - (val a - 1 / 2)| ≤ 2 ^ (-55 : ℤ) := by
        have := rnd_half (z := val a - 1 / 2) (-1) (by norm_num) (by
          rw [abs_lt]; constructor <;> norm_num <;> linarith only [ha0, h4])
        rw [← vy] at this; simpa using this
      rcases hKc with h | h
      · -- `K = 0`: `t = y`
        have hv : T = val (a - hf) := by rw [vt, vy, h]; norm_num
        rw [hv]
        refine ⟨?_, ?_, by rw [h]; simpa using e1⟩
        · rw [abs_of_nonpos (by linarith only [hy2])]; linarith only [hy2]
        · rw [abs_of_nonpos (by linarith only [hy2])]; linarith only [hy1]
      · -- `K = -1`: `y = -1/2`, so that `a ≤ 2^-55` and `t = 1/2`
        rw [h] at hKa vt ⊢; push_cast at hKa vt ⊢
        have hye : val (a - hf) = -(1 / 2) := by linarith only [hKa.2, hy1]
        rw [hye] at e1
        have ha2 := (abs_le.1 e1).1
        have hv : T = 1 / 2 := by
          rw [vt]
          refine le_antisymm (rn_le_of_lt (E := -1) grid_half (by norm_num) ?_)
            (rn_ge grid_half (by linarith only [ha0]))
          norm_num at ha2 ⊢; linarith only [ha2]
        rw [hv]
        refine ⟨by norm_num [abs_le], by norm_num [abs_le], ?_⟩
        rw [show (1 / 2 : ℝ) - (val a - (-1 + 1 / 2)) = -(1 / 2) - (val a - 1 / 2) - 0 by ring, sub_zero]
        exact e1
    exact ⟨key.2.1, .inr ((by norm_num : (2 : ℝ) ^ (-112 : ℤ) ≤ 1 / 4).trans key.1),
      .inr ⟨key.1, key.2.2⟩⟩
  · -- `a ≥ 1/4`: `y = a - 1/2`, and all is exact
    have gy := sub_half_grid (onGrid_val fa) h4 hhi
    have hye : val (a - hf) = val a - 1 / 2 := by rw [vy, roundAt_of_onGrid gy]
    rw [hye] at hK
    have hx60 : (2 : ℝ) ^ (-60 : ℤ) ≤ |val a| := by
      rw [abs_of_nonneg h0]; exact le_trans (by norm_num) h4
    -- `t` as a multiple of `2^-54`
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-2) (by
      rw [abs_of_nonneg h0]; exact le_trans (by norm_num) h4)
    have hm : val a - (K + 1 / 2) = ((n - K * 2 ^ 54 - 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
      rw [hn]; push_cast; norm_num; ring
    have hK' : |val a - (K + 1 / 2)| ≤ 1 / 2 := by
      rw [show val a - ((K : ℝ) + 1 / 2) = val a - 1 / 2 - K by ring]; exact hK
    set m := n - K * 2 ^ 54 - 2 ^ 53
    have hp : (0 : ℝ) < 2 ^ (-54 : ℤ) := by positivity
    have hm1 : |(m : ℝ)| ≤ 2 ^ 53 := by
      rw [hm, abs_mul, abs_of_pos hp] at hK'
      exact le_of_mul_le_mul_right (hK'.trans (by norm_num)) hp
    have hm2 : |m| ≤ 2 ^ 53 := by rw [← Int.cast_abs] at hm1; exact_mod_cast hm1
    have hv : T = val a - (K + 1 / 2) := by
      rw [vt, hm, roundAt_of_onGrid (onGrid_of_int_le _ _ hm2 (by norm_num))]
    refine ⟨hv ▸ hK', ?_, .inl hv⟩
    rw [hv, hm]
    by_cases hm0 : m = 0
    · left; rw [hm0]; simp
    · right
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [abs_mul, abs_of_pos hp]
      calc (2 : ℝ) ^ (-112 : ℤ) ≤ 1 * 2 ^ (-54 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right this hp.le

/-! ## Zeros -/

/-- A finite value is 0 exactly when its word is, up to the sign bit. -/
theorem zero_word_iff {t : Binary64} (ft : Fin64 t) :
    ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ↔ val t = 0 := by
  have hw := toNatBits_lt64 t
  constructor
  · intro h
    have he : ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048 = 0 := by omega
    have hf : ExecFloat.Binary.toNatBits t % 2 ^ 52 = 0 := by omega
    rw [val_of_word_sub t he, hf]; simp
  · intro h; by_contra hc
    rcases eq_or_ne (ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048) 0 with he | he
    · have hf : ExecFloat.Binary.toNatBits t % 2 ^ 52 ≠ 0 := by omega
      rw [val_of_word_sub t he] at h
      have hpos : (0 : ℝ) < ((ExecFloat.Binary.toNatBits t % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
        have : (0 : ℝ) < (ExecFloat.Binary.toNatBits t % 2 ^ 52 : ℕ) := by
          exact_mod_cast Nat.pos_of_ne_zero hf
        positivity
      split_ifs at h <;> simp at h <;> omega
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by omega
      have := val_word ft hn
      rw [h] at this
      have hp := wordAbs_pos (ExecFloat.Binary.toNatBits t % 2 ^ 63)
      split_ifs at this <;> linarith only [this, hp]

/-- A zero is one of two words. -/
theorem zero_word {t : Binary64} (ft : Fin64 t) (h : val t = 0) : t = f64w 0 ∨ t = f64w (2 ^ 63) := by
  have hw := toNatBits_lt64 t
  have hm := (zero_word_iff ft).2 h
  have : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 2 ^ 63 := by omega
  rcases this with e | e
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits t, e]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits t, e]

/-! ## Signs -/

/-- `y` with its sign flipped by the sign word `s` (`0` or `2^63`). -/
def flipD (y : Binary64) (s : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 y ^^^ s).toNat

/-- `(-1)^K`, from the parity. -/
noncomputable def sgn (K : ℤ) : ℝ := if K % 2 = 1 then -1 else 1

theorem sgn_abs (K : ℤ) : |sgn K| = 1 := by unfold sgn; split_ifs <;> simp

theorem sgn_mul_self (K : ℤ) : sgn K * sgn K = 1 := by unfold sgn; split_ifs <;> norm_num

/-- The sign word of a word: its low bit, moved to the top. -/
theorem shl63 (w : ℕ) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w <<< 63) = if w % 2 = 1 then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftLeft_eq]
  split_ifs with h
  · show w * 2 ^ 63 % 2 ^ 64 = 2 ^ 63; omega
  · show w * 2 ^ 63 % 2 ^ 64 = 0; omega

/-- **`flipD`** by the parity of `K`. -/
theorem flipD_spec {y : Binary64} (fy : Fin64 y) {w : ℕ} (hw : w < 2 ^ 64) {K : ℤ}
    (h : (w : ℤ) % 4 = K % 4) :
    Fin64 (flipD y (BitVec.ofNat 64 w <<< 63)) ∧ val (flipD y (BitVec.ofNat 64 w <<< 63)) = sgn K * val y := by
  have hy := toNatBits_lt64 y
  have ey : (ExecFloat.Binary.ofNatBits (bits64 y).toNat : Binary64) = y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold flipD sgn
  rw [shl63 w hw]
  by_cases hp : w % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left (by omega)]
    have := val_xor_sign (bits64 y) (by rw [ey]; exact fy)
    rw [ey] at this; exact ⟨this.1, by rw [this.2]; ring⟩
  · rw [ite_eq_right hp, ite_eq_right (by omega), BitVec.xor_zero, ey]
    exact ⟨fy, by ring⟩

end Mathri.Pi.Mod1D
