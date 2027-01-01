/-
`mathri_ndtr_p5` with FMA (`Mathri.Special.Ndtr.F64.P5.Fma.ndtr64FM`): within `2^5` ulp of `Φ(x)` in every rounding mode,
with no axiom (`p5F_spec`), as `Mathri.Special.Ndtr.p5_spec`.
-/
module

public import Mathri.Special.Ndtr.F64.P5.Fma.Fn
public import Mathri.Special.Ndtr.Spec
import Mathri.Special.Ndtr.F64.P5.Fma.Kernel
import Mathri.Special.Ndtr.F64.P5.Kernel
import Mathri.Special.Ndtr.F64.P5.Spec
import all Mathri.Special.Ndtr.F64.P5.Spec
import all Mathri.Special.Ndtr.F32.Kernel
import Mathri.Special.Real.ErfcxLip
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ndtr.F64.P5.Fma

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ndtr FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- **Every finite input.** -/
theorem fin64F_spec (m : Mode) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ndtr64FM m x) ∧
      |val (ndtr64FM m x) - ndtr (val x)| ≤ 2 ^ (5 : ℤ) * ulp (ndtr (val x)) := by
  obtain ⟨fa, va, wa⟩ := mag_spec hx
  have hsg := val_word_sign x hx
  have hf : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (fin_iff_word64 x).1 hx
    have := toNatBits_lt64 x
    omega
  have hux : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have c1 : (0x4043400000000000#64).toNat = 0x4043400000000000 := rfl
  have c2 : (0x3c30000000000000#64).toNat = 0x3c30000000000000 := rfl
  have c3 : (0x3fdc000000000000#64).toNat = 0x3fdc000000000000 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have c5 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_toNat x
  unfold ndtr64FM
  dsimp only
  rw [hax, hux, c1, c2, c3, c4, c5]
  set a := f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63) with had
  have ha0 : 0 ≤ val a := by rw [va]; exact abs_nonneg _
  have wa' : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [wa]; exact Nat.mod_mod _ _
  have hu0 := ulp64_ge_min (ndtr (val x))
  have hη : (2 : ℝ) ^ (-1074 : ℤ) = 2 * η := by
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = 1 + -1075 by norm_num,
      zpow_add₀ (by norm_num), zpow_one]
  have hη0 : (0 : ℝ) < η := by rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl]; positivity
  -- the sign
  have hs : (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ val x = val a) ∨
      (¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ val x = -val a) := by
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · exact .inl ⟨h, by rw [va, abs_of_nonneg (hsg.1 h)]⟩
    · exact .inr ⟨h, by rw [va, abs_of_nonpos (hsg.2.1 (by omega)), neg_neg]⟩
  have hge : 1 / 2 ≤ ndtr (val a) := by
    have := ndtr_mono ha0; rwa [ndtr_zero] at this
  have hle : ndtr (-val a) ≤ 1 / 2 := by rw [ndtr_neg]; linarith only [hge]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4043400000000000
  · rw [ite_eq_left h1]
    have ha2 := mag_lt fa ha0 (by norm_num) wa1 (by rw [wa']; exact h1)
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · -- `1/2`
      rw [ite_eq_left h2]
      have h3 := mag_lt fa ha0 (by norm_num) wa2 (by rw [wa']; exact h2)
      obtain ⟨hhf, hhv⟩ := half64_spec
      have ht0 : 0 ≤ val a / √2 := by positivity
      have ht : val a / √2 ≤ val a := div_le_self ha0 (Real.one_le_sqrt.2 (by norm_num))
      have h4 := abs_erf_sub_erf_le (val a / √2) 0
      rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg (erf_nonneg ht0), abs_of_nonneg ht0] at h4
      have h5 := mul_le_mul two_div_sqrt_pi.le (ht.trans h3.le) ht0 (by norm_num)
      have h6 := erf_nonneg ht0
      have h7 : ndtr (val a) - 1 / 2 ≤ 1 / 2 ^ 58 := by
        rw [ndtr_eq_erf]; norm_num at h5 ⊢; linarith only [h4, h5]
      refine ⟨hhf, ?_⟩
      rw [hhv]
      have h8 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 ^ 50 := by norm_num
      have h9 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 4 := by norm_num
      rcases hs with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · refine ulp_abs (by linarith only [hge]) (abs_le.2 ⟨?_, ?_⟩)
        · linarith only [h7, h8]
        · linarith only [hge, show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity]
      · rw [ndtr_neg]
        refine ulp_abs (by linarith only [h7, h9]) (abs_le.2 ⟨?_, ?_⟩)
        · linarith only [hge, show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity]
        · linarith only [h7, h8]
    · rw [ite_eq_right h2]
      have h3 := le_mag fa ha0 (by norm_num) wa2 (by rw [wa']; omega)
      obtain ⟨zf, ze, z0, z1, z2⟩ := z_spec m fa h3 (by linarith only [ha2])
      have hzb : (bits64 (mul64M m a (f64w wK))).toNat = ExecFloat.Binary.toNatBits (mul64M m a (f64w wK)) :=
        sp64_bits _
      have hw63 : ExecFloat.Binary.toNatBits (mul64M m a (f64w wK)) < 2 ^ 63 := by
        by_contra h
        have := (val_word_sign _ zf).2.1 (by omega); linarith only [this, z0]
      rw [hzb]
      by_cases h4 : ExecFloat.Binary.toNatBits (mul64M m a (f64w wK)) < 0x3fdc000000000000
      · -- the small path
        rw [ite_eq_left h4]
        have h5 := mag_lt zf z0.le (by norm_num) wa3 (by rw [Nat.mod_eq_of_lt hw63]; exact h4)
        obtain ⟨⟨f1, b1⟩, ⟨f2, b2⟩, b3⟩ := small64_spec m fa h3 (by linarith only [ha2]) h5.le
        rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩ <;> rw [e]
        · rw [ite_eq_left hp]; exact ⟨f1, ulp_abs (by linarith only [hge]) b1⟩
        · rw [ite_eq_right hp]; exact ⟨f2, ulp_abs b3 b2⟩
      · -- the big path
        rw [ite_eq_right h4]
        have h5 := le_mag zf z0.le (by norm_num) wa3 (by rw [Nat.mod_eq_of_lt hw63]; omega)
        have h6 : 1 / 2 ^ 28 ≤ val a := by norm_num at h5 ⊢; linarith only [h5, z1]
        obtain ⟨rf, re⟩ := big64F_spec m fa h6 ha2.le h5 (by omega)
        set r := big64F m a (mul64M m a (f64w wK))
        have hG0 := ndtr_pos (-val a)
        rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩ <;> rw [e]
        · rw [ite_eq_left hp]
          obtain ⟨of', ov⟩ := one64
          have hη1 : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
          obtain ⟨df, de⟩ := subM_err (m := m) of' (b := r) rf (by
            rw [ov]; exact (pos_bound hG0 hle hη1 re).trans (by norm_num))
          rw [ov, show u = 1 / 2 ^ 53 by norm_num [u]] at de
          have hη2 : 2 * η ≤ 2 * (2 * η) := by
            have : 0 ≤ η := by unfold η; positivity
            linarith only [this]
          have hN : ndtr (val a) = 1 - ndtr (-val a) := by rw [ndtr_neg]; ring
          have hg := ulp_ge_pow (v := ndtr (val a)) (E := -1) (by
            rw [abs_of_pos (by linarith only [hge])]; norm_num; linarith only [hge])
          rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hg
          rw [hN] at hg ⊢
          exact ⟨df, pos_real hG0 hle hη1 re (de.trans (add_le_add_right hη2 _)) hg⟩
        · rw [ite_eq_right hp]
          have hg := ulp_ge (ndtr (-val a))
          rw [abs_of_pos hG0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
          rw [e, hη] at hu0
          exact ⟨rf, neg_real re (by linarith only [hg]) hu0⟩
  · -- the tail
    rw [ite_eq_right h1, ite_eq_left (by omega)]
    have h3 := le_mag fa ha0 (by norm_num) wa1 (by rw [wa']; omega)
    have h4 := tail64 h3
    have hG0 := ndtr_pos (-val a)
    have hu5 : ulp (ndtr (val x)) ≤ 2 ^ (5 : ℤ) * ulp (ndtr (val x)) := by
      have : 0 ≤ ulp (ndtr (val x)) := le_trans (by positivity) hu0
      norm_num; linarith only [this]
    rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩
    · rw [ite_eq_left hp]
      refine ⟨one64.1, le_trans ?_ (le_trans hu0 hu5)⟩
      rw [one64.2, e, show (1 : ℝ) - ndtr (val a) = ndtr (-val a) by rw [ndtr_neg],
        abs_of_pos hG0]
      exact h4
    · rw [ite_eq_right hp]
      refine ⟨zero64'.1, le_trans ?_ (le_trans hu0 hu5)⟩
      rw [zero64'.2, e, zero_sub, abs_neg, abs_of_pos hG0]
      exact h4

/-- **`mathri_ndtr_p5` with FMA**: within `2^5` ulp of `Φ(x)` in every mode. -/
theorem p5F_spec (name : String) (m : Mode) : Spec64 ((⟨name, ndtr64FIR⟩ : IR.Fn1D).runM m) 5 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [ndtr64FIR_runM]; exact fin64F_spec m hx
  · rw [ndtr64FIR_runM]
    have hn := sp64_nan_word hx
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := ax_toNat x
    have c1 : (0x4043400000000000#64).toNat = 0x4043400000000000 := rfl
    have c5 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
    unfold ndtr64FM
    dsimp only
    rw [hax, c1, c5, ite_eq_right (by omega), ite_eq_right (by omega)]
    decide +kernel
  · rw [ndtr64FIR_runM]; cases m <;> decide +kernel
  · rw [ndtr64FIR_runM]; cases m <;> decide +kernel

end Mathri.Special.Ndtr.F64.P5.Fma
