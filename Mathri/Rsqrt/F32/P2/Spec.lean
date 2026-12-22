/-
`mathri_rsqrtf_p2` within `2^2` ulp of `1/√x` in round-to-nearest (`p2K_spec`, `fn_spec`): the
square root and the division are each within `u = 2^-24` relatively, so the quotient is within
`3.1·u·(1/√x)`, and `ulp(v) ≥ u·|v|`.
-/
module

public import Mathri.Rsqrt.F32.P2.Fn
public import Mathri.Rsqrt.F32.Ops
import Mathri.Rsqrt.Chain
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Rsqrt.F32.P2

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The kernel is within `4u` of `1/√x`** (relatively) on a finite `x > 0`. -/
theorem p2K_err {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) :
    Fin32 (p2K .nearest x) ∧
      |val (p2K .nearest x) - rsqrtR (val x)| ≤ 4 / 2 ^ 24 * rsqrtR (val x) := by
  obtain ⟨hl, hh⟩ := val_range hx hpos
  set a := Real.sqrt (val x) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hpos
  have ha1 : (1 : ℝ) / 2 ^ 75 ≤ a := by
    rw [ha, Real.le_sqrt (by positivity) hpos.le]; norm_num at hl ⊢; linarith only [hl]
  have ha2 : a ≤ 2 ^ 64 := by
    rw [ha, Real.sqrt_le_left (by positivity)]; norm_num at hh ⊢; linarith only [hh]
  have hsf := sqrt_fin hx hpos.le
  have hsv := sqrt_val hx hpos.le
  set s := ExecFloat.Binary.sqrt x
  have hs : |val s - a| ≤ 1 / 2 ^ 24 * a + 1 / 2 ^ 150 := by
    rw [hsv]
    have := round_err a
    rw [abs_of_pos ha0] at this
    have e1 : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
    have e2 : (η : ℝ) = 1 / 2 ^ 150 := by norm_num [η]
    rwa [e1, e2] at this
  obtain ⟨hone_f, hone⟩ : Fin32 (ExecFloat.Binary.ofNatBits oneW : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits oneW : Binary32) = 1 := by
    obtain ⟨f, v⟩ := val32_ofNatBits_normal false 127 0 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by simpa [oneW] using f, ?_⟩
    simp only [oneW]
    have := v
    norm_num at this ⊢
    exact this
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * a / 2 := by
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * (1 / 2 ^ 75) / 2 := by norm_num
    have h2 : 1 / 2 ^ 24 * (1 / 2 ^ 75 : ℝ) ≤ 1 / 2 ^ 24 * a :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith only [this, h2]
  have hsl : a * (1 - 2 / 2 ^ 24) ≤ val s := by
    have := (abs_le.1 hs).1
    nlinarith only [this, hη, ha0]
  have hs0 : 0 < val s := lt_of_lt_of_le (by nlinarith only [ha0]) hsl
  have hq : |val (ExecFloat.Binary.ofNatBits oneW : Binary32) / val s| ≤ 2 ^ (127 : ℤ) := by
    rw [hone, abs_of_pos (by positivity)]
    rw [div_le_iff₀ hs0]
    have : (1 : ℝ) / 2 ^ 75 * (1 - 2 / 2 ^ 24) ≤ a * (1 - 2 / 2 ^ 24) :=
      mul_le_mul_of_nonneg_right ha1 (by norm_num)
    norm_num at this ⊢
    linarith only [this, hsl]
  have hsfin : Fin32 s := hsf
  obtain ⟨hdf, hdv⟩ := div_val hone_f hsfin hs0.ne' hq
  have hd : |val (ExecFloat.Binary.ofNatBits oneW / s : Binary32) - 1 / val s| ≤
      1 / 2 ^ 24 * |1 / val s| + 1 / 2 ^ 150 := by
    rw [hdv, hone]
    have := round_err (1 / val s)
    have e1 : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
    have e2 : (η : ℝ) = 1 / 2 ^ 150 := by norm_num [η]
    rwa [e1, e2] at this
  have hηa' : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * a / 2 := hη
  have hηr : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * (1 / a) / 2 := by
    have : (1 : ℝ) / a ≥ 1 / 2 ^ 64 := one_div_le_one_div_of_le ha0 ha2
    have h3 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * (1 / 2 ^ 64) / 2 := by norm_num
    have h4 : 1 / 2 ^ 24 * (1 / 2 ^ 64 : ℝ) ≤ 1 / 2 ^ 24 * (1 / a) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith only [h3, h4]
  obtain ⟨-, hfin⟩ := chain_err (by norm_num) (by norm_num) ha0 hηa' hηr hs hd
  rw [show 4 * (1 / 2 ^ 24 : ℝ) = 4 / 2 ^ 24 by ring] at hfin
  have hr : rsqrtR (val x) = 1 / a := by rw [rsqrtR, ha, one_div]
  refine ⟨hdf, ?_⟩
  rw [hr]
  exact hfin

/-- **`mathri_rsqrtf_p2` in round-to-nearest.** -/
theorem fn_spec : RsqrtSpec32 fn.run 2 := by
  have e : fn.run = rsShellF (p2K .nearest) := by
    funext x; rw [← Fn1.runM_nearest]; exact fn_runM _ x
  rw [e]
  refine rsShellF_spec _ 2 fun x hx hpos => ?_
  obtain ⟨hf, he⟩ := p2K_err hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hr : 0 ≤ rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have := ulp_ge (rsqrtR (val x))
  rw [abs_of_nonneg hr] at this
  have e4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e4]
  rw [e24] at this
  nlinarith only [this, hr]

end Mathri.Rsqrt.F32.P2
