/-
**The binary64 `acospi_p0` is faithful** (`acp64F_faithful`), with and without FMA, with no axiom:

* `|x| < 2^-55`: `1/2`, within `2^-54/π` of `acospi x`;
* `2^-55 ≤ |x| < 1`: the fast path of `acos_cr` (`Mathri.Atan.sqAcosCRF_ziv`) times `1/π`, rounded
  (`Mathri.Atanpi.mulS_sum`); `arccos x ≥ 2^-27` there, as `x ≤ 1 - 2^-53`;
* `1`: `+0`, `-1`: `1`, exact.
-/
module

public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.F64.AsinFn
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CoreW
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-- `arccos v ≥ 2^-27` below `1 - 2^-53`. -/
private theorem arccos_low {v : ℝ} (h0 : -1 ≤ v) (h1 : v ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 27 ≤ arccos v := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := one_sub_sq_div_two_le_cos (x := arccos v)
  rw [cos_arccos h0 (by linarith only [h1])] at hc
  have hn := arccos_nonneg v
  have hsq : arccos v ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
    rw [sq]; exact mul_le_mul hlt.le hlt.le hn (by norm_num)
  linarith only [hc, hsq, h1]

private theorem acospiR_tiny {X : ℝ} (h : |X| ≤ 1 / 2 ^ 55) :
    |val (d64 wHalf64) - acospiR X| ≤ 2 ^ (0 : ℤ) * ulp (acospiR X) := by
  have hw : val (d64 wHalf64) = 1 / 2 :=
    (of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).2.trans (by push_cast; ring)
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hp3 := pi_gt_three
  have hp : 0 < π := pi_pos
  have e : acospiR X = 1 / 2 - arcsin X / π := by
    unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
  have hb : |arcsin X / π| ≤ 1 / 2 ^ 55 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hs, h, hp3]
  have hb' := abs_le.1 hb
  have hu := ulp_ge_pow (v := acospiR X) (E := -2)
    (by rw [e, abs_of_pos (by linarith only [hb'.2])]; norm_num; linarith only [hb'.2])
  rw [show (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 by norm_num, e] at hu
  rw [hw, e, zpow_zero, one_mul, show (1 : ℝ) / 2 - (1 / 2 - arcsin X / π) = arcsin X / π by ring]
  linarith only [hb, hu]

/-- `acospi` off its domain. -/
private theorem acp64F_nan : ArcNaN64 (acp64F fm) := by
  intro x hx
  unfold acp64F; rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acospi_p0` is faithful**, with and without FMA, with no axiom. -/
theorem acp64F_faithful : AcospiSpec64 (acp64F fm) 0 := by
  refine ⟨fun x hx hx1 => ?_, acp64F_nan⟩
  unfold acp64F; rw [sp64_absW]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `1/2`
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    exact ⟨(of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).1, acospiR_tiny this⟩
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 55 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) ≤ 1 - 1 / 2 ^ 53 := by
      have := sp64_le (c := wOne64 - 1) hn (by unfold wOne64 at h1 ⊢; omega)
      rwa [show wordAbs (wOne64 - 1) = 1 - 1 / 2 ^ 53 by unfold wordAbs wOne64; norm_num] at this
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    have hz := sqAcosCRF_ziv (fm := fm) fa (by rw [va]; exact hlo)
      (by rw [va]; exact lt_of_le_of_lt hhi (by norm_num))
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
      (!decide ((bits64 x).toNat < 2 ^ 63))
    have e : (if (!decide ((bits64 x).toNat < 2 ^ 63)) = true then
        -val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
        else val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) = val x := by
      rw [va, sp64_val_sign hx hn, sp64_bits]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
      · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
    rw [e] at hz
    have hv : |val x| ≤ 1 - 1 / 2 ^ 53 := by rw [hxa]; exact hhi
    have hv' := abs_le.1 hv
    have hT0 := arccos_low (v := val x) (by linarith only [hv'.1]) hv'.2
    have hT1 : arccos (val x) ≤ 7 / 2 := by linarith only [arccos_le_pi (val x), pi_lt_d2]
    have hm := mulS_sum fm hz (by linarith only [hT0]) hT1
    have hR : acospiR (val x) = arccos (val x) * (1 / π) := by unfold acospiR; ring
    rw [hR, zpow_zero, one_mul]
    exact hm
  · -- `1`: `+0`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul, vz]
    unfold acospiR
    rw [arccos_one, zero_div, sub_zero, abs_zero]
    exact le_trans (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ) * (2 ^ (-53 : ℤ) * |0|))
      (mul_le_mul_of_nonneg_left (ulp_ge _) (by positivity))
  · -- `-1`: `1`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    obtain ⟨fo, vo⟩ := wOne64_spec
    refine ⟨fo, ?_⟩
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4), neg_one_mul,
      vo]
    unfold acospiR
    rw [arccos_neg_one, div_self pi_pos.ne', sub_self, abs_zero]
    exact le_trans (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ) * (2 ^ (-53 : ℤ) * |1|))
      (mul_le_mul_of_nonneg_left (ulp_ge _) (by positivity))
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
