/-
**The binary64 `acos_p0` is faithful** (`acos64F_faithful`), given the core's contract
`A64KerOK W`, with no axiom: on `|x| < 2^-55` it returns `RN(π/2)`; at `1` and `-1`, `0` and
`RN(π)`; between, with `a = |x|`, `π/2 ∓ K(a/√(1 - a²))` below `RN(1/√2)`, and from it up
`RN(K(√(1 - a²)/a))` for `x > 0`, `π - K(√(1 - a²)/a)` for `x < 0`, within `2^-54` relative
before the last rounding.
-/
module

public import Mathri.Atan.F64.P0.SpecAsin
public import Mathri.Atan.F64.SpecHi
import Mathri.Atan.F64.SpecReal

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `arccos (±a)`, `2^-55 ≤ a < 1`, the sign by `neg`. -/
private theorem sp64_acosK {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < wISq2 → val a ≤ 1592262918131443 / 2 ^ 51)
    (hf : ¬ (bits64 a).toNat < wISq2 → 6369051672525773 / 2 ^ 53 ≤ val a) (neg : Bool) :
    Fin64 (a64AcosK fm W a neg) ∧
      |val (a64AcosK fm W a neg) - Real.arccos (if neg then -val a else val a)| ≤
        ulp (Real.arccos (if neg then -val a else val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI_ok
  have hpi : 3 / 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  unfold a64AcosK
  split_ifs with h hn hn
  · have k := sp64_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin,
      Mathri.Real.arcsin_eq_atan_div hA.le ha1, show Real.pi - (Real.pi / 2 -
        Real.arctan (val a / √(1 - val a ^ 2))) = Real.pi / 2 + Real.arctan (val a / √(1 - val a ^ 2))
        by ring]
    exact sp64_out_add k f1 f2 h3 h4 h5 h6 sp64_pi_ge
  · have k := sp64_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Mathri.Real.arccos_eq_pi_div_two_sub hA.le ha1]
    exact sp64_out_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge
  · have k := sp64_khi (fm := fm) hK fa (hf h) ha1
    rw [Real.arccos_neg, Mathri.Real.arccos_eq_atan_div hA]
    exact sp64_out_sub k g1 g2 g3 g4 g5 g6 hpi
  · have k := sp64_khi (fm := fm) hK fa (hf h) ha1
    rw [Mathri.Real.arccos_eq_atan_div hA]
    exact sp64_out_sum k

/-- Below `2^-55`: `RN(π/2)`. -/
private theorem sp64_acos_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    |val (d64 wPI2h) - Real.arccos x| ≤ 2 ^ (0 : ℤ) * ulp (Real.arccos x) := by
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hs' := abs_le.1 hs
  have hp := abs_le.1 sp64_pi2.2
  have hpi := Real.pi_gt_three
  rw [Real.arccos_eq_pi_div_two_sub_arcsin] at ⊢
  have hu := ulp_ge_pow (v := Real.pi / 2 - Real.arcsin x) (E := 0)
    (by rw [abs_of_pos (by linarith only [hpi, hs'.2, h])]; norm_num; linarith only [hpi, hs'.2, h])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  rw [zpow_zero, one_mul, abs_le]; constructor <;> linarith only [hp.1, hp.2, hs'.1, hs'.2, hu, h]

/-- At `-1`: `RN(π)`. -/
private theorem sp64_PIh_ulp : |val (d64 wPIh) - Real.pi| ≤ ulp Real.pi := by
  have hp := sp64_pi.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.pi) (E := 1)
    (by rw [abs_of_pos (by linarith only [hpi])]; norm_num; linarith only [hpi])
  rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
  linarith only [hp, hu]

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem acos64F_nan (W : A64Words) : ArcNaN64 (acos64F fm W) := by
  intro x hx
  unfold acos64F
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acos_p0` is faithful**, given the core's contract, with no axiom. -/
theorem acos64F_faithful {W : A64Words} (hK : A64KerOK W) : AcosSpec64 (acos64F fm W) 0 := by
  refine ⟨fun x hx hx1 => ?_, acos64F_nan (fm := fm) W⟩
  unfold acos64F
  rw [sp64_absW, sp64_bits]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `RN(π/2)`
    refine ⟨sp64_PI2h.1, sp64_acos_tiny ?_⟩
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rwa [sp64_wa_ac, max_self] at this
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hm := sp64_acosK (fm := fm) hK fa
      (by rw [va, ← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_one]; exact sp64_lt hn h1)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq1]
        exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq]
        exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      (!decide (ExecFloat.Binary.toNatBits x < 2 ^ 63))
    rw [va] at hm
    rw [sp64_val_sign hx hn, zpow_zero, one_mul]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have e : (!decide (ExecFloat.Binary.toNatBits x < 2 ^ 63)) = false := by
        rw [decide_eq_true hs]; rfl
      rw [e] at hm ⊢
      simp only [Bool.false_eq_true, ite_false] at hm
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
    · have e : (!decide (ExecFloat.Binary.toNatBits x < 2 ^ 63)) = true := by
        rw [decide_eq_false hs]; rfl
      rw [e] at hm ⊢
      simp only [ite_true] at hm
      rwa [ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]
  · -- `1`: `0`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul, Real.arccos_one]
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [vz, sub_zero, abs_zero, zpow_zero, one_mul]
    have := ulp_ge 0
    simpa using this
  · -- `-1`: `RN(π)`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4), neg_one_mul, Real.arccos_neg_one,
      zpow_zero, one_mul]
    exact ⟨sp64_PIh.1, sp64_PIh_ulp⟩
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atan
