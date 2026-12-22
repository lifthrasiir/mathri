/-
`mathri_rsqrt_p2` within `2^2` ulp of `1/√x` in round-to-nearest (`p2K_err`, `fn_spec`): the
square root and the division are each within `u = 2^-53` relatively, so the quotient is within
`4u·(1/√x)` (`Mathri.Rsqrt.chain_err`), and `ulp(v) ≥ u·|v|`.
-/
module

public import Mathri.Rsqrt.F64.P2.Fn
import Mathri.Rsqrt.Chain
import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F64.P2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `1.0` is `1`. -/
theorem one_spec : Fin64 (ExecFloat.Binary.ofNatBits oneW : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits oneW : Binary64) = 1 := by
  obtain ⟨f, v⟩ := val_ofNatBits_normal false 1023 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa [oneW] using f, ?_⟩
  simp only [oneW]
  have := v
  norm_num at this ⊢
  exact this

/-- **The kernel is within `4u` of `1/√x`** (relatively) on a finite `x > 0`. -/
theorem p2K_err {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (p2K .nearest x) ∧
      |val (p2K .nearest x) - rsqrtR (val x)| ≤ 4 / 2 ^ 53 * rsqrtR (val x) := by
  obtain ⟨hl, hh⟩ := val_range hx hpos
  set a := Real.sqrt (val x) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hpos
  have ha1 : (1 : ℝ) / 2 ^ 538 ≤ a := by
    rw [ha, Real.le_sqrt (by positivity) hpos.le]; norm_num at hl ⊢; linarith only [hl]
  have ha2 : a ≤ 2 ^ 512 := by
    rw [ha, Real.sqrt_le_left (by positivity)]; norm_num at hh ⊢; linarith only [hh]
  have hsf := sqrt_fin hx hpos.le
  have hsv := sqrt_val hx hpos.le
  set s := ExecFloat.Binary.sqrt x
  have hs : |val s - a| ≤ 1 / 2 ^ 53 * a + 1 / 2 ^ 1075 := by
    rw [hsv]
    have := roundAt_err a
    rw [abs_of_pos ha0] at this
    have e1 : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have e2 : (η : ℝ) = 1 / 2 ^ 1075 := by norm_num [η]
    rwa [e1, e2] at this
  obtain ⟨hone_f, hone⟩ := one_spec
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 53 * a / 2 := by
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 538) / 2 := by norm_num
    have h2 : 1 / 2 ^ 53 * (1 / 2 ^ 538 : ℝ) ≤ 1 / 2 ^ 53 * a :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith only [this, h2]
  have hsl : a * (1 - 2 / 2 ^ 53) ≤ val s := by
    have := (abs_le.1 hs).1
    nlinarith only [this, hη, ha0]
  have hs0 : 0 < val s := lt_of_lt_of_le (by nlinarith only [ha0]) hsl
  have hq : |val (ExecFloat.Binary.ofNatBits oneW : Binary64) / val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [hone, abs_of_pos (by positivity)]
    rw [div_le_iff₀ hs0]
    have : (1 : ℝ) / 2 ^ 538 * (1 - 2 / 2 ^ 53) ≤ a * (1 - 2 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right ha1 (by norm_num)
    norm_num at this ⊢
    linarith only [this, hsl]
  have hdf := div_fin hone_f hsf hs0.ne' hq
  have hdv := div_val hsf hdf
  have hd : |val (ExecFloat.Binary.ofNatBits oneW / s : Binary64) - 1 / val s| ≤
      1 / 2 ^ 53 * |1 / val s| + 1 / 2 ^ 1075 := by
    rw [hdv, hone]
    have := roundAt_err (1 / val s)
    have e1 : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have e2 : (η : ℝ) = 1 / 2 ^ 1075 := by norm_num [η]
    rwa [e1, e2] at this
  have hηr : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 53 * (1 / a) / 2 := by
    have : (1 : ℝ) / a ≥ 1 / 2 ^ 512 := one_div_le_one_div_of_le ha0 ha2
    have h3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 512) / 2 := by norm_num
    have h4 : 1 / 2 ^ 53 * (1 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 53 * (1 / a) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith only [h3, h4]
  obtain ⟨-, hfin⟩ := chain_err (by norm_num) (by norm_num) ha0 hη hηr hs hd
  rw [show 4 * (1 / 2 ^ 53 : ℝ) = 4 / 2 ^ 53 by ring] at hfin
  have hr : rsqrtR (val x) = 1 / a := by rw [rsqrtR, ha, one_div]
  refine ⟨hdf, ?_⟩
  rw [hr]
  exact hfin

/-- **`mathri_rsqrt_p2` in round-to-nearest.** -/
theorem fn_spec : RsqrtSpec64 fn.run 2 := by
  have e : fn.run = rsShell64 (p2K .nearest) := by
    funext x; rw [← Fn1D.runM_nearest]; exact fn_runM _ x
  rw [e]
  refine rsShell64_spec _ 2 fun x hx hpos => ?_
  obtain ⟨hf, he⟩ := p2K_err hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hr : 0 ≤ rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have := ulp_ge (rsqrtR (val x))
  rw [abs_of_nonneg hr] at this
  have e4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e4]
  rw [e53] at this
  nlinarith only [this, hr]

end Mathri.Rsqrt.F64.P2
