/-
`mathri_rsqrtf_p2` within `2^2` ulp of `1/√x` in every mode. The relative roundings of the
square root and of its reciprocal lie in the same interval of width `2u`, even in a directed
mode. They enter the error of the quotient with opposite signs.
-/
module

public import Mathri.Rsqrt.F32.P2.Fn
public import Mathri.Rsqrt.F32.Ops
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute

@[expose] public section

namespace Mathri.Rsqrt.F32.P2

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- Left end of the interval for `round(t)/t`, with positive normal `t`. -/
private noncomputable def left (m : IR.Mode) : ℝ :=
  match m with
  | .nearest | .nearestAway => 1 - 1 / 2 ^ 24
  | .down | .towardZero => 1 - 1 / 2 ^ 23
  | .up | .away => 1

private theorem half_le_left (m : IR.Mode) : 1 / 2 ≤ left m := by cases m <;> norm_num [left]

private theorem bounds (m : IR.Mode) {t : ℝ} (ht : 1 / 2 ^ 75 ≤ t) :
    left m ≤ Model.roundAt fmt t m / t ∧ Model.roundAt fmt t m / t ≤ left m + 1 / 2 ^ 23 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hn : Model.minNormalAt fmt ≤ |t| := by
    rw [abs_of_pos ht0]
    refine le_trans ?_ ht
    rw [Model.minNormalAt, show fmt.minNormalExponent = -126 by decide]
    norm_num [bpow, binaryRadix, Radix.toReal]
  have h := Model.abs_roundAt_sub_le_mode_of_normal fmt hn m
  rw [abs_of_pos ht0, Model.unitRoundoffIn, Model.unitRoundoffAt_eq, fmt_frac, abs_le] at h
  rw [le_div_iff₀ ht0, div_le_iff₀ ht0]
  have rd : Model.roundAt fmt t .down ≤ t :=
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t).2.1
  have rz : Model.roundAt fmt t .towardZero ≤ t :=
    ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t).1 ht0.le).2.1
  have ru : t ≤ Model.roundAt fmt t .up :=
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t).2.1
  have ra : t ≤ Model.roundAt fmt t .away :=
    ((round_away_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t).1 ht0.le).2.1
  cases m <;> norm_num [left, Model.IEEERoundingMode.halfUlps] at h rz ra ⊢ <;>
    constructor <;> linarith only [h, rd, rz, ru, ra]

/-- `s/a` and `d·s` lie in the same interval, so `|(d - 1/a)·s| ≤ 2^-23`. -/
private theorem quotient (m : IR.Mode) {a s d : ℝ} (hs : 0 < s)
    (hs1 : left m ≤ s / a ∧ s / a ≤ left m + 1 / 2 ^ 23)
    (hd : left m ≤ d / (1 / s) ∧ d / (1 / s) ≤ left m + 1 / 2 ^ 23) :
    |d - 1 / a| ≤ 4 / 2 ^ 24 * (1 / a) := by
  have hl := half_le_left m
  rw [one_div, div_inv_eq_mul] at hd
  apply le_of_mul_le_mul_right _ hs
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul, mul_assoc, one_div, inv_mul_eq_div]
  rw [abs_le]
  constructor <;> linarith only [hl, hs1, hd]

/-- The kernel in the mode `m` is within `4u` of `1/√x` relatively. -/
private theorem p2K_err (m : IR.Mode) {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) :
    Fin32 (p2K m x) ∧ |val (p2K m x) - rsqrtR (val x)| ≤ 4 / 2 ^ 24 * rsqrtR (val x) := by
  obtain ⟨hl, hh⟩ := val_range hx hpos
  set a := Real.sqrt (val x) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hpos
  have ha1 : (1 : ℝ) / 2 ^ 75 ≤ a := by
    rw [ha, Real.le_sqrt (by positivity) hpos.le]; norm_num at hl ⊢; linarith only [hl]
  have ha2 : a ≤ 2 ^ 64 := by
    rw [ha, Real.sqrt_le_left (by positivity)]; norm_num at hh ⊢; linarith only [hh]
  set s := ExecFloat.Binary.sqrt x m
  obtain ⟨fs, vs⟩ : Fin32 s ∧ val s = Model.roundAt fmt a m := by
    unfold s Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sqrt]
    exact Mathri.F64.sqrt_finite_roundAtM fmt fmt_ieee (by decide) m hx hpos.le
      (ha2.trans ((by norm_num : (2 : ℝ) ^ 64 ≤ 2 ^ (127 : ℤ)).trans big_le_posMax))
  have hs := bounds m ha1
  rw [← vs] at hs
  have sl : 1 / 2 ^ 76 ≤ val s := by
    have h := (le_div_iff₀ ha0).1 ((half_le_left m).trans hs.1)
    linarith only [h, ha1]
  have sh : val s ≤ 2 ^ 65 := by
    have h := (div_le_iff₀ ha0).1
      (hs.2.trans (show left m + 1 / 2 ^ 23 ≤ 2 by cases m <;> norm_num [left]))
    linarith only [h, ha2]
  have hs0 : 0 < val s := lt_of_lt_of_le (by positivity) sl
  have hq : 1 / 2 ^ 75 ≤ 1 / val s := by
    rw [le_div_iff₀ hs0]; linarith only [sh]
  obtain ⟨hone_f, hone⟩ : Fin32 (ExecFloat.Binary.ofNatBits oneW : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits oneW : Binary32) = 1 := by
    obtain ⟨f, v⟩ := val32_ofNatBits_normal false 127 0 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by simpa [oneW] using f, ?_⟩
    simp only [oneW]
    norm_num at v ⊢
    exact v
  obtain ⟨fd, vd⟩ : Fin32 (p2K m x) ∧ val (p2K m x) = Model.roundAt fmt (1 / val s) m := by
    rw [← hone]
    unfold p2K Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_div]
    refine Mathri.F64.div_finite_roundAtM fmt fmt_ieee m hone_f fs hs0.ne' (le_trans ?_ big_le_posMax)
    change |val (ExecFloat.Binary.ofNatBits oneW : Binary32) / val s| ≤ _
    rw [hone, abs_of_pos (one_div_pos.2 hs0), div_le_iff₀ hs0]
    norm_num; linarith only [sl]
  refine ⟨fd, ?_⟩
  rw [vd, show rsqrtR (val x) = 1 / a by rw [rsqrtR, ha, one_div]]
  exact quotient m hs0 hs (bounds m hq)

/-- `mathri_rsqrtf_p2` keeps its promise in every mode. -/
theorem fn_specM (m : IR.Mode) : RsqrtSpec32 (fn.runM m) 2 := by
  rw [funext (fn_runM m)]
  refine rsShellF_spec _ 2 fun x hx hpos => ?_
  obtain ⟨hf, he⟩ := p2K_err m hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hr : 0 ≤ rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have h := ulp_ge (rsqrtR (val x))
  rw [abs_of_nonneg hr] at h
  norm_num at h ⊢
  linarith only [h]

theorem fn_spec : RsqrtSpec32 fn.run 2 := by
  rw [← funext (Fn1.runM_nearest fn)]
  exact fn_specM _

end Mathri.Rsqrt.F32.P2
