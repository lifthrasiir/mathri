/-
The constants of the binary32 `log_ndtr` program and an ulp in binary64's normal range.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Fn
public import Mathri.Special.LogNdtr.Real
public import Mathri.Erfc.Spec
public import Mathri.Log.Spec
public import Mathri.Log1p.Spec
import Mathri.Erf.F32.Poly
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]

/-- An ulp in the normal range. -/
theorem ulp_rel {v : ℝ} (hv : 1 / 2 ^ 1000 ≤ |v|) : F64.ulp v ≤ 1 / 2 ^ 52 * |v| := by
  have hmin : Model.minNormalAt F64.fmt = (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [Model.minNormalAt, bpow_binaryRadix]; rfl
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    refine le_trans ?_ hv
    rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
  have h := Model.ulpAt_le_of_minNormalAt_le F64.fmt (x := v) (hmin ▸ h0)
  rw [bpow_binaryRadix, F64.fmt_frac] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## The constants -/

theorem cC : Fin64 (f64w wC) ∧ |val (f64w wC) - 1 / √2| ≤ 1 / 2 ^ 53 * (1 / √2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wC) (q := 6369051672525773 / 2 ^ 53) (by decide +kernel)
  have v' : val (f64w wC) = 6369051672525773 / 2 ^ 53 := by unfold f64w; rw [v]; push_cast; ring
  refine ⟨f, ?_⟩
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : 1 / √2 = √2 / 2 := by field_simp; nlinarith only [hs]
  have hl : 6369051672525772 / 2 ^ 52 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hh : √2 ≤ 6369051672525774 / 2 ^ 52 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl2 : 12738103345051545 / 2 ^ 53 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hh2 : √2 ≤ 12738103345051546 / 2 ^ 53 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [v', e, abs_le]
  norm_num at hl2 hh2 hl hh ⊢
  constructor <;> linarith only [hl2, hh2, hl, hh]

theorem cC' : Fin64 (f64w wC') ∧
    |val (f64w wC') - (√(2 * Real.pi))⁻¹| ≤ 1 / 2 ^ 45 * (√(2 * Real.pi))⁻¹ := by
  obtain ⟨f, v⟩ := of_decodes (w := wC') (q := 7186705221432913 / 2 ^ 54) (by decide +kernel)
  have v' : val (f64w wC') = 7186705221432913 / 2 ^ 54 := by
    unfold f64w; rw [v]; push_cast; ring
  refine ⟨f, ?_⟩
  set r := √(2 * Real.pi) with hr
  have h0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hl : 2.506628274631000 ≤ r := by
    apply Real.le_sqrt_of_sq_le; norm_num at hp1 ⊢; linarith only [hp1]
  have hh : r ≤ 2.506628274631001 := by
    rw [hr, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num at hp2 ⊢; linarith only [hp2]
  have e : val (f64w wC') - r⁻¹ = (val (f64w wC') * r - 1) * r⁻¹ := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 h0)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 h0).le
  rw [v', abs_le]
  norm_num at hl hh ⊢
  constructor <;> linarith only [hl, hh]

theorem cHalf : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
theorem cOne : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
theorem cThree : Fin64 (f64w wThree) ∧ val (f64w wThree) = 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := wThree) (q := 3) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

end Mathri.Special.LogNdtr
