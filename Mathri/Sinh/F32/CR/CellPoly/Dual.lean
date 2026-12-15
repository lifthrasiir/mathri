/-
Round-to-nearest, the converse of `Mathri.Sinh.F32.CR.CellPoly.Nearest`: a function that keeps the
family's promise `.cr` (`SinhSpec32CR` and the like) rounds `sinh`, `cosh` or `tanh` in `.nearest`
on every finite input (`SinhSpec32RM .nearest` and the like). Below `2^128` in magnitude the value
is above half the least binary32 (`|sinh x| ≥ |x| ≥ 2^-149`, `cosh x ≥ 1`, `|tanh x| > 2^-150`), so
its rounding is nonzero and the promise `.cr` is `IsRound .nearest`; from `2^128` up both say `±∞`.

With it the program `_cr` of `Mathri.Sinh.F32.Inst` joins the CellPoly program as one program for
every mode (`Mathri.F32.dualFn`, `Mathri.Sinh.F32.CR.CellPoly.Inst`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Spec
public import Mathri.Sinh.Spec
import Mathri.F32.Dual
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-150 < tanh a` from `a ≥ 2^-149`. -/
private theorem tanh_gt {a : ℝ} (ha : 2 ^ (-149 : ℤ) ≤ a) : 2 ^ (-150 : ℤ) < Real.tanh a := by
  have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have t1 : (2 : ℝ) ^ (-150 : ℤ) < 1 / 10 := by norm_num
  have tp : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
  rw [e] at ha
  generalize (2 : ℝ) ^ (-150 : ℤ) = t at *
  by_cases h8 : a ≤ 1 / 8
  · have h := (abs_le.1 (tanh_tiny_nonneg (by linarith only [ha, tp]) h8)).1
    have a2 : a ^ 2 ≤ 1 / 64 := by nlinarith only [h8, ha, tp]
    have a3 : a ^ 3 ≤ a * (1 / 64) := by
      rw [show a ^ 3 = a * a ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left a2 (by linarith only [ha, tp])
    linarith only [h, a3, ha, tp]
  · have hE : 5 / 4 ≤ Real.exp (2 * a) := by
      have := Real.add_one_le_exp (2 * a); linarith only [this, h8]
    have hE' : Real.exp (-2 * a) ≤ 4 / 5 := by
      rw [show -2 * a = -(2 * a) by ring, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith only [hE]
    have hp := Real.exp_pos (-2 * a)
    rw [tanh_exp, lt_div_iff₀ (by linarith only [hp])]
    nlinarith only [hE', hp, t1, tp]

/-- `2^-150 < |tanh x|` for a nonzero binary32 `x`. -/
private theorem tanh_lower {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    2 ^ (-150 : ℤ) < |Real.tanh (F32.val x)| := by
  have hm := F32.min_le_abs_val hx h0
  rcases abs_cases (F32.val x) with ⟨ha, hs⟩ | ⟨ha, hs⟩
  · rw [ha] at hm
    have := tanh_gt hm
    rwa [abs_of_pos (by linarith only [this, (by positivity : (0 : ℝ) < 2 ^ (-150 : ℤ))])]
  · rw [ha] at hm
    have := tanh_gt hm
    rw [Real.tanh_neg] at this
    rw [abs_of_neg (by linarith only [this, (by positivity : (0 : ℝ) < 2 ^ (-150 : ℤ))])]
    linarith only [this]

/-- **sinh**: the promise `.cr` is the promise in round-to-nearest. -/
theorem sinhSpec32RM_of_CR {f : Binary32 → Binary32} (h : SinhSpec32CR f) :
    SinhSpec32RM .nearest f := by
  obtain ⟨hr, hovf, hnovf, hi, hn, hodd⟩ := h
  refine ⟨fun x hx h0 => ?_, hi, hn, hodd⟩
  by_cases hlt : |Real.sinh (F32.val x)| < 2 ^ 128
  · obtain ⟨hf, he⟩ := hr x hx hlt
    have hm := F32.min_le_abs_val hx h0
    have hs : |F32.val x| ≤ |Real.sinh (F32.val x)| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    exact F32.isRound_nearest_of_rn hf he (by linarith only [hm, hs, F32.half_min_lt_min])
  · rcases le_abs'.1 (not_lt.1 hlt) with hle | hge
    · rw [hnovf x hx hle]; exact F32.isRound_nearest_ninf hle
    · rw [hovf x hx hge]; exact F32.isRound_nearest_inf hge

/-- **cosh**: the promise `.cr` is the promise in round-to-nearest. -/
theorem coshSpec32RM_of_CR {f : Binary32 → Binary32} (h : CoshSpec32CR f) :
    CoshSpec32RM .nearest f := by
  obtain ⟨hr, hovf, hnan, hi, hn⟩ := h
  refine ⟨fun x hx => ?_, hnan, hi, hn⟩
  by_cases hlt : Real.cosh (F32.val x) < 2 ^ 128
  · obtain ⟨hf, he⟩ := hr x hx hlt
    have h1 := Real.one_le_cosh (F32.val x)
    have t1 : (2 : ℝ) ^ (-150 : ℤ) < 1 := by norm_num
    exact F32.isRound_nearest_of_rn hf he
      (by rw [abs_of_pos (by linarith only [h1])]; linarith only [h1, t1])
  · rw [hovf x hx (not_lt.1 hlt)]; exact F32.isRound_nearest_inf (not_lt.1 hlt)

/-- **tanh**: the promise `.cr` is the promise in round-to-nearest. -/
theorem tanhSpec32RM_of_CR {f : Binary32 → Binary32} (h : TanhSpec32CR f) :
    TanhSpec32RM .nearest f := by
  obtain ⟨hr, hi, hn, hodd⟩ := h
  refine ⟨fun x hx h0 => ?_, hi, hn, hodd⟩
  obtain ⟨hf, he⟩ := hr x hx
  exact F32.isRound_nearest_of_rn hf he (tanh_lower hx h0)

end Mathri.Sinh
