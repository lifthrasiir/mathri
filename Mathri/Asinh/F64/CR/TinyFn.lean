/-
`x` itself for the tiny inputs of a correctly rounded binary64 `asinh` (`|x| < 2^-26`) or `atanh`
(`|x| < 2^-27`), in line in front of a program `g` (`Mathri.Asinh.tinyFn`): of log-uniform inputs a vector
would else nearly always hold one for the slow path. No axiom.
-/
module

public import Mathri.Asinh.F64.Tiny
import Mathri.Asinh.F64.CR.AtanhTiny
import Mathri.Asinh.F64.CR.Tiny
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wa26 : wordAbs wT26.toNat = 1 / 2 ^ 26 := by
  rw [show wT26.toNat = 0x3e50000000000000 from rfl]; unfold wordAbs; norm_num
private theorem wa27 : wordAbs wT27.toNat = 1 / 2 ^ 27 := by
  rw [show wT27.toNat = 0x3e40000000000000 from rfl]; unfold wordAbs; norm_num

/-- A correctly rounded value is within one ulp. -/
private theorem cr_ulp {F : ℝ} : |Model.roundAt fmt F - F| ≤ 2 ^ (0 : ℤ) * ulp F := by
  rw [zpow_zero, one_mul]
  refine Mathri.F64.faithful ?_
  rw [sub_self, abs_zero]
  have := ulp_ge F
  have h := mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg F)
  linarith only [this, h]

/-- **`asinh_cr` with `x` itself below `2^-26`.** -/
theorem tinyFn_asinhCR {g : Fn1D} (hg : AsinhSpec64CR g.run) (name : String) :
    AsinhSpec64CR (tinyFn wT26 g name).run := by
  refine ⟨fun x hx => ?_, (tiny26_asinh (p := 0) le_rfl ⟨fun x hx => ?_, hg.2⟩ name).2⟩
  · rw [tinyFn_run]
    split_ifs with h
    · exact ⟨hx, (asCR_tiny hx (((word_cmp hx (by decide)).1 h).le.trans_eq wa26)).symm⟩
    · exact hg.1 x hx
  · obtain ⟨f, v⟩ := hg.1 x hx
    exact ⟨f, by rw [v]; exact cr_ulp⟩

/-- **`atanh_cr` with `x` itself below `2^-27`.** -/
theorem tinyFn_atanhCR {g : Fn1D} (hg : AtanhSpec64CR g.run) (name : String) :
    AtanhSpec64CR (tinyFn wT27 g name).run := by
  have ha : ∀ v : ℝ, |v| ≤ wordAbs wT27.toNat → |v - Real.artanh v| ≤ 2 ^ (0 : ℤ) * ulp (Real.artanh v) :=
    fun v hv => by
      rw [wa27] at hv
      have h := ulp_ge (Real.artanh v)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h
      rw [zpow_zero, one_mul]
      exact (atanh_tiny_abs (hv.trans (by norm_num))).trans (by linarith only [h])
  refine ⟨fun x hx h1 => ?_, (tinyFn_atanh (p := 0) (by decide) (by decide) ha
    ⟨fun x hx h1 => ?_, hg.2⟩ name).2⟩
  · rw [tinyFn_run]
    split_ifs with h
    · exact ⟨hx, (atCR_tiny hx (((word_cmp hx (by decide)).1 h).le.trans_eq wa27)).symm⟩
    · exact hg.1 x hx h1
  · obtain ⟨f, v⟩ := hg.1 x hx h1
    exact ⟨f, by rw [v]; exact cr_ulp⟩

end Mathri.Asinh
