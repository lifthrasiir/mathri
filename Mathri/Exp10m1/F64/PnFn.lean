/-
The binary64 `exp10m1` tiers: `mathri_exp10m1_p0` below `2^-7` in magnitude, `e(x) - 1` elsewhere
with a program `e` of `exp10` (`Mathri.Expm1.subOneFn`). From `2^-7` up in magnitude
`10^x ≤ 57·|10^x - 1|` (`e10_le_57`), so an `e` within `2^p` ulp gives `10^x - 1` within
`(114·2^p + 2)` ulp (`Mathri.Expm1.subOne_fin`): `mathri_exp10_p1` gives `p8`.
-/
module

public import Mathri.Expm1.F64.PnFn
public import Mathri.Exp10m1.Spec
public import Mathri.Exp10.Spec
import Mathri.Exp10m1.Real
import Mathri.Exp10m1.F64.Spec
import Mathri.Exp10.F64.Spec
import Mathri.Exp.F64.Spec
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Class
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (subOneFn subOneFn_run subOne_fin one64 inf_sub_one)

set_option exponentiation.threshold 2000

/-- From `2^-7` up in magnitude, `10^X ≤ 57·|10^X - 1|` and `1/256 ≤ |10^X - 1|`. -/
theorem e10_le_57 {X : ℝ} (hX : 1 / 128 ≤ |X|) :
    (10 : ℝ) ^ X ≤ 57 * |(10 : ℝ) ^ X - 1| ∧ 1 / 256 ≤ |(10 : ℝ) ^ X - 1| := by
  rw [rpow10_eq]
  have hl := ln10_gt
  rcases le_or_gt 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at hX
    have hs := mul_le_mul hX hl.le (by norm_num) h0
    have hq := Real.add_one_le_exp (X * Real.log 10)
    have h1 : 57 / 56 ≤ Real.exp (X * Real.log 10) := by linarith only [hq, hs]
    rw [abs_of_nonneg (by linarith only [h1])]
    constructor <;> linarith only [h1]
  · rw [abs_of_neg h0] at hX
    have hs := mul_le_mul hX hl.le (by norm_num) (by linarith only [h0])
    have hm := Real.add_one_le_exp (-(X * Real.log 10))
    have hmul : Real.exp (X * Real.log 10) * Real.exp (-(X * Real.log 10)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE := Real.exp_pos (X * Real.log 10)
    have h2 : 58 / 57 ≤ Real.exp (-(X * Real.log 10)) := by
      have : -X * Real.log 10 = -(X * Real.log 10) := by ring
      linarith only [hm, hs, this]
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    have h1 : Real.exp (X * Real.log 10) ≤ 57 / 58 := by linarith only [h3, hmul]
    rw [abs_of_neg (by linarith only [h1])]
    constructor <;> linarith only [h1]

/-- Below `2^1024` in `10^x - 1`, a finite `x` is below the overflow threshold of `exp10`. -/
theorem e10_dom {x : Binary64} (hx : Fin64 x) (hhi : e10m1 (val x) < 2 ^ 1024) :
    val x * Real.log 10 < 1024 * Real.log 2 := by
  by_contra hc; push Not at hc
  have hL2 := Mathri.Real.log2_pos
  have hX : 1024 ≤ val x * (Real.log 10 / Real.log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hL2]; exact hc
  have hpos : 0 < val x := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn L_pos.le
    linarith only [this, hX]
  by_cases hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x40734413509f79fe
  · have hb := Mathri.Exp.word_le hx (c := 0x40734413509f79fe) (by norm_num) hw
    rw [Exp10.wordAbs_hiT', abs_of_pos hpos] at hb
    have := (ge_mul hb).trans Exp10.hiT_le
    linarith only [this, hX]
  · have hb := word_ge hx (c := 0x40734413509f79ff) (by norm_num) (by omega)
    rw [Exp10.wordAbs_hiT, abs_of_pos hpos] at hb
    have h1 := hiT_ge'.trans (ge_mul hb)
    have h2 := big_ge h1
    rw [← e10m1_eq] at h2
    linarith only [h2, hhi]

/-- The `exp10m1` tier: `tiny` below `2^-7`, `e - 1` elsewhere. -/
def e10m1PnFn (tiny e : Exp [.f64] .f64) (name : String) : Fn1D :=
  subOneFn 0x3f80000000000000#64 tiny e name

private theorem wT : wordAbs (0x3f80000000000000 : ℕ) = 1 / 128 := by unfold wordAbs; norm_num

/-- **Within `2^N` ulp, where `114·2^p + 2 ≤ 2^N`**: `e` within `2^p` ulp of `10^x`, `tiny`
faithful. -/
theorem e10m1PnFn_spec {tiny e : Exp [.f64] .f64} {p : ℕ} {N : ℤ} (hp : p ≤ 9)
    (ht : Exp10m1Spec64 (fun x => tiny.eval (.cons x .nil)) 0)
    (he : Exp10.Exp10Spec64 (fun x => e.eval (.cons x .nil)) p)
    (hN0 : 0 ≤ N) (hN : (114 * 2 ^ p + 2 : ℝ) ≤ 2 ^ N) (name : String) :
    Exp10m1Spec64 (e10m1PnFn tiny e name).run N := by
  obtain ⟨ht0, -, -, -, -, htz⟩ := ht
  obtain ⟨he0, ⟨heinf, -, henan, heI, heNI⟩⟩ := he
  beta_reduce at ht0 htz he0 heinf henan heI heNI
  have hrun : ∀ x, (e10m1PnFn tiny e name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f80000000000000 then tiny.eval (.cons x .nil)
      else e.eval (.cons x .nil) - one64 := fun x => subOneFn_run _ tiny e name x
  have hbig : ∀ x : Binary64, Fin64 x → 1 ≤ |val x| →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f80000000000000 := by
    intro x hx h hc'
    have := (word_cmp hx (c := 0x3f80000000000000) (by norm_num)).1 hc'
    rw [wT] at this
    linarith only [this, h]
  refine ⟨fun x hx hhi => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    have hd := e10_dom hx hhi
    exact subOne_fin (G := fun X => (10 : ℝ) ^ X) (K := 57) (p := p) (N := N)
      (t := tiny.eval (.cons x .nil)) (e := e.eval (.cons x .nil)) (by norm_num)
      (rpow10_pos _) (fun h => e10_le_57 (wT ▸ h)) (by norm_num) (by norm_num) hp hN0
      (by linarith only [hN]) hx (fun _ => by
        obtain ⟨hf, hb⟩ := ht0 x hx hhi; rw [zpow_zero, one_mul] at hb; exact ⟨hf, hb⟩)
      (fun _ => by obtain ⟨hf, hb⟩ := he0 x hx hd; rw [zpow_natCast] at hb; exact ⟨hf, hb⟩)
  · -- `10^x ≥ 2^1024 + 1` puts `x·log 10` above `1024·log 2`
    have hge : 1024 * Real.log 2 ≤ val x * Real.log 10 := by
      unfold e10m1 at h
      rw [rpow10_eq] at h
      have h2 : (2 : ℝ) ^ 1024 = Real.exp (1024 * Real.log 2) := by
        rw [show (1024 : ℝ) * Real.log 2 = Real.log (2 ^ 1024) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      by_contra hc; push Not at hc
      have := Real.exp_lt_exp.2 hc
      linarith only [this, h, h2]
    have h1 : 1 ≤ |val x| := by
      have hl := ln10_lt
      have hl2 := Real.log_two_gt_d9
      have hpos : 0 < val x := by
        by_contra hn; push Not at hn
        have := mul_nonpos_of_nonpos_of_nonneg hn (Exp10.log10_pos).le
        linarith only [this, hge, hl2]
      rw [abs_of_pos hpos]
      by_contra hn; push Not at hn
      have := mul_lt_mul_of_pos_right hn (Exp10.log10_pos)
      linarith only [this, hge, hl, hl2]
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (hbig x hx h1)), heinf x hx hge, inf_sub_one]
  · have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f80000000000000 := by
      have hw := toNatBits_lt64 x
      have := sp64_nan_word hx
      omega
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h h7)]
    unfold ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_hSub]
    exact Model.isNaN_sub_of_isNaN (Or.inl (henan x hx)) _
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heI, inf_sub_one]
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heNI]; decide +kernel
  · intro x hx h0
    have h7 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f80000000000000 := by
      by_contra hc'
      have := word_ge hx (c := 0x3f80000000000000) (by norm_num) hc'
      rw [wT, h0] at this; norm_num at this
    rw [hrun, ite_eq_left_iff.mpr (fun h => absurd h7 h)]
    exact htz x hx h0

end Mathri.Exp10m1
