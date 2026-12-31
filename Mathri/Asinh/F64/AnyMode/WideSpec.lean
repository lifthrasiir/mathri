/-
Faithfulness of the two wide-domain FMA kernels. Follow the old proof
below 2^25. Above it use the logarithm with the vanishing correction.
-/
module

public import Mathri.Asinh.F64.AnyMode.WideFn
public import Mathri.Asinh.F64.AnyMode.AsinhInst
public import Mathri.Asinh.F64.AnyMode.AcoshInst
import Mathri.Asinh.F64.Shell
import Mathri.Asinh.F64.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.Asinh.F64.AnyMode.AsinhPath
import Mathri.Asinh.F64.AnyMode.AcoshPath
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem wide_words (u : ℕ) (h : 0x4180000000000000 ≤ u) (ht : u < 0x7fe0000000000000) :
    2 ^ 25 ≤ wordAbs u ∧ wordAbs u ≤ 2 ^ 1023 - 2 ^ 970 := by
  have e1 : wordAbs 0x4180000000000000 = 2 ^ 25 := by unfold wordAbs; norm_num
  have e2 : wordAbs 0x7fdfffffffffffff = 2 ^ 1023 - 2 ^ 970 := by unfold wordAbs; norm_num
  rw [← e1, ← e2]
  exact ⟨sp64_le (by norm_num) h, sp64_le (by omega) (by omega)⟩

theorem wideAs_spec (quick : Bool) (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fe0000000000000) :
    let r := (wideAsFn quick Log2.F64.Data.W name).runM m x
    Fin64 r ∧ |val r - Real.arsinh (val x)| ≤ 2 ^ lnGrade quick * ulp (Real.arsinh (val x)) := by
  dsimp only
  rw [wideAsFn_runM, wideAsF, sp64_absW, show wBig.toNat = 0x4180000000000000 from rfl]
  split_ifs with h hbig
  · have hv := asm_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm hx
      (by omega)
    rw [asmF, sp64_absW, ite_eq_left h] at hv
    refine ⟨hx, hv.2.trans ?_⟩
    exact le_mul_of_one_le_left
      ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))
      (one_le_zpow₀ (by norm_num) (by cases quick <;> decide))
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, -, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa va
    have hk := asmSum_spec quick Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm fa
      (by rw [va, ← Mathri.Atan.sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← wa_big]; exact sp64_le hn hbig.le)
    rw [va] at hk
    exact sp64_oddP Real.arsinh_neg hx hn hk.1 hk.2
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, -⟩ := sp64_abs hx hn
  obtain ⟨lo, hi⟩ := wide_words _ (by omega) hw
  rw [sp64_absW] at fa va
  rw [← va] at lo hi
  have hk := wideLog_spec quick Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm fa
    lo hi (σ := 1) (Or.inl rfl)
  dsimp only at hk
  rw [va, add_comm (_ ^ 2) (1:ℝ)] at hk
  exact sp64_oddP Real.arsinh_neg hx hn hk.1 hk.2

theorem wideAs_zero (quick : Bool) (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) :
    (wideAsFn quick Log2.F64.Data.W name).runM m x = x := by
  rw [wideAsFn_runM, wideAsF, sp64_absW, sp64_zero hx h0]
  norm_num [wBig]

theorem wideAc_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : 1 ≤ val x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fe0000000000000) :
    let r := (wideAcFn Log2.F64.Data.W name).runM m x
    Fin64 r ∧ |val r - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, h1]
  have em := Nat.mod_eq_of_lt hp
  rw [em] at hw
  dsimp only
  rw [wideAcFn_runM, wideAcF, sp64_bits, show wBig.toNat = 0x4180000000000000 from rfl,
    ite_eq_left hw]
  split_ifs with h
  · exact acm_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm hx h1
      (by rw [em]; exact h)
  obtain ⟨lo, hi⟩ := wide_words _ (by omega) hw
  have vx := (sp64_abs hx (by omega)).2.2.2
  rw [em, abs_of_nonneg (by linarith only [h1])] at vx
  rw [← vx] at lo hi
  have hk := wideLog_spec false Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm hx
    lo hi (σ := -1) (Or.inr rfl)
  dsimp only at hk
  rw [← sub_eq_add_neg] at hk
  simp only [lnGrade, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul] at hk
  exact hk

theorem wideAc_nan (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : val x < 1)
    (_ : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fe0000000000000) :
    ExecFloat.Binary.isNaN ((wideAcFn Log2.F64.Data.W name).runM m x) = true := by
  rw [wideAcFn_runM, wideAcF, sp64_bits, show wBig.toNat = 0x4180000000000000 from rfl]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have h0 := (val_word_sign x hx).1 hp
    have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      by_contra h2
      exact absurd (acosh_one_le hx h0 (by omega)) (not_le.2 h1)
    rw [ite_eq_left (by omega)]
    exact acm_nan m _ hx h1 (by rw [Nat.mod_eq_of_lt hp]; omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    decide

end Mathri.Asinh
