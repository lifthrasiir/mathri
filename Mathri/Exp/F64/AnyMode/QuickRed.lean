/-
The reduction of the first stage of the directed roundings of `exp_cr` and `exp10_cr`
(`Mathri.Exp2.DirQuick.rM`) in every rounding mode: `x - n·Λ`, `Λ` the step, by two fused steps, within their two
rounding errors, and `n` within `1` of `x/Λ`.
-/
module

public import Mathri.Exp2.F64.AnyMode.QuickFn
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp.F64.Inst
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Exp2.DirQuick

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp2.Deg4 FloatLib.Floats

set_option maxHeartbeats 1000000 in
/-- **The reduction** by multiples of a step `Λ ≈ H + L`, for a multiplier `C ≈ 1/Λ`. -/
theorem red5 (m : Mode) {inv wH wL : Nat} {x : Binary64} {C H L Lam : ℝ} (hx : Fin64 x) (fc : Fin64 (d64 inv))
    (vc : val (d64 inv) = C) (fh : Fin64 (d64 wH)) (vh : val (d64 wH) = H) (fl : Fin64 (d64 wL))
    (vl : val (d64 wL) = L) (hXC : |val x * C| ≤ 523100)
    (hL0 : 0 < Lam) (hL1 : Lam ≤ 136 / 100000) (hCL : |val x * C * Lam - val x| ≤ 1 / 10 ^ 8)
    (hLa : |L| ≤ 5 / 10 ^ 20) (hHL : |H + L - Lam| ≤ 1 / 10 ^ 29) :
    ∃ n : ℤ, -523264 ≤ n ∧ n ≤ 523263 ∧
      (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      Fin64 (rM m inv wH wL x) ∧
      |val (rM m inv wH wL x) - (val x - n * Lam)| ≤ (Lam + 2 / 10 ^ 8) * (1 / 2 ^ 51) + 1 / 10 ^ 23 ∧
      |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
  obtain ⟨n, -, hnp, fk, vk, hmod⟩ := Mathri.Exp.ac_s m
    (E := { Mathri.Exp.F64.Inst.E with wInv := inv }) hx fc vc (hXC.trans (by norm_num))
  change Fin64 (kM m inv x) at fk
  change val (kM m inv x) = n at vk
  change (ExecFloat.Binary.toNatBits (sM m inv x) : ℤ) % 4503599627370496 = _ at hmod
  have hna : |(n : ℝ)| ≤ 523101 := by
    have := abs_le_of_sub hnp; linarith only [this, hXC]
  obtain ⟨n1, n2⟩ := abs_le.1 hna
  have hz0 : |val x - n * Lam| ≤ Lam + 1 / 10 ^ 8 := by
    have e : val x - n * Lam = -((n - val x * C) * Lam) - (val x * C * Lam - val x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hL0]
    have := mul_le_mul_of_nonneg_right hnp hL0.le
    linarith only [this, hCL]
  have hnL : |(n : ℝ) * L| ≤ 1 / 10 ^ 10 := by
    rw [abs_mul]; exact (mul_le_mul hna hLa (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hnd : |(n : ℝ) * (H + L - Lam)| ≤ 6 / 10 ^ 24 := by
    rw [abs_mul]; exact (mul_le_mul hna hHL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have eH : val x - n * H = (val x - n * Lam) + n * L - n * (H + L - Lam) := by ring
  have hzH : |val x - n * H| ≤ Lam + 12 / 10 ^ 9 := by
    rw [eH]
    have a := abs_sub ((val x - n * Lam) + n * L) (n * (H + L - Lam))
    have b := abs_add_le (val x - n * Lam) (n * L)
    norm_num [-abs_mul] at hnL hnd hz0 ⊢; linarith only [a, b, hnL, hnd, hz0]
  have vnk : val (-(kM m inv x)) = -n := by rw [val_neg fk, vk]
  have fnk : Fin64 (-(kM m inv x)) := neg_fin fk
  have hHa : |val (d64 wH)| ≤ 1 := by
    rw [vh]
    have a : H = Lam - L + (H + L - Lam) := by ring
    have b := abs_add_le (Lam - L) (H + L - Lam)
    rw [← a] at b
    have c := abs_sub Lam L
    rw [abs_of_pos hL0] at c
    norm_num [-abs_mul] at hHL hLa ⊢; linarith only [b, c, hHL, hLa, hL1]
  have hxa : |val x| ≤ 2000 := by
    have e : val x = (val x - n * Lam) + n * Lam := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hna hL1 hL0.le (by norm_num)
    norm_num [-abs_mul] at hz0 this ⊢; linarith only [hz0, this, hL1]
  have hA : |val (-(kM m inv x))| ≤ 523101 := by rw [vnk, abs_neg]; exact hna
  obtain ⟨fz, ez, -⟩ := rm_fma m fnk fh hx hA hHa hxa (by norm_num)
  rw [vnk, vh, show -(n : ℝ) * H + val x = val x - n * H by ring] at ez
  change Fin64 (zM m inv wH x) at fz
  change |val (zM m inv wH x) - _| ≤ _ at ez
  have ez' := weakM ez
  have hza : |val (zM m inv wH x)| ≤ 1 := by
    have := abs_le_of_sub ez'; norm_num [-abs_mul] at this ⊢; linarith only [this, hzH, hL1]
  obtain ⟨fr, er, -⟩ := rm_fma m fnk fl fz hA (B := 1) (by rw [vl]; exact hLa.trans (by norm_num)) hza (by norm_num)
  change Fin64 (rM m inv wH wL x) at fr
  change |val (rM m inv wH wL x) - _| ≤ _ at er
  have er' := weakM er
  rw [vnk, vl] at er'
  have e1 : |(-(n : ℝ) * L + val (zM m inv wH x)) - (val x - n * Lam)| ≤
      1 / 4503599627370496 * (Lam + 12 / 10 ^ 9) + 7 / 10 ^ 24 := by
    have e : (-(n : ℝ) * L + val (zM m inv wH x)) - (val x - n * Lam) =
      (val (zM m inv wH x) - (val x - n * H)) - n * (H + L - Lam) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    norm_num [-abs_mul] at ez' hnd hzH ⊢; linarith only [ez', hnd, hzH]
  have e2 : |-(n : ℝ) * L + val (zM m inv wH x)| ≤ Lam + 15 / 10 ^ 9 := by
    have := abs_le_of_sub e1
    norm_num [-abs_mul] at this hz0 ⊢; linarith only [this, hz0, hL1]
  refine ⟨n, ?_, ?_, hmod, fr, ?_, hz0⟩
  · have : (-523264 : ℝ) ≤ n := by linarith only [n1]
    exact_mod_cast this
  · have : (n : ℝ) ≤ 523263 := by linarith only [n2]
    exact_mod_cast this
  · refine (abs_sub_le _ (-(n : ℝ) * L + val (zM m inv wH x)) _).trans ?_
    norm_num [-abs_mul] at er' e1 e2 ⊢; linarith only [er', e1, e2]

end Mathri.Exp2.DirQuick
