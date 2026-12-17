/-
The CellPoly `expm1f` is correctly rounded in every rounding mode (`crF_spec`), from the axiom
`Mathri.TMD.expm1f_cell` and the checks of a generated instance (`CROK`):

* `0 < |x| < 2^-25`: `x·(1 ± 2^-28)` (`crTiny`);
* `2^-25 ≤ |x|`, `-18 < x < 0x1.62e43p6`: `crMain`;
* `x ≤ -18`: `-(1 - 2^-27)`, in the cell `(1 - 2^-25, 1)` of `|e^x - 1|` (`crBigNeg`);
* `x ≥ 0x1.62e43p6`: `2^200`, as `e^x - 1 ≥ 2^128` (`Mathri.Sinh.hcpBig_pos`);
* `±0`, `±∞` and NaN by evaluation.
-/
module

public import Mathri.Expm1.F32.CR.Main
public import Mathri.Expm1.Spec
import Mathri.Expm1.F32.CR.Parts
import Mathri.Expm1.F32.Bounds
import Mathri.Expm1.F32.Word
import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem mask_toNat : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl

/-- The model's branches on the words. -/
private theorem crF_eq (m : Mode) (W : HCPWords) (x : Binary32) :
    crF m W x =
      let b := ExecFloat.Binary.toNatBits x
      if b % 2 ^ 31 < 0x33000000 then
        rndM m (mul64M m (extM m x) (if 2 ^ 31 ≤ b then f64w wHDn else f64w wHUp))
      else if b % 2 ^ 31 < (if 2 ^ 31 ≤ b then 0x41900000 else 0x42b17218) then
        rndM m (crYM m W (BitVec.ofNat 32 b))
      else if b % 2 ^ 31 < 0x7f800000 then
        rndM m (if 2 ^ 31 ≤ b then f64w wHNSat else f64w wHBig)
      else if b % 2 ^ 31 = 0x7f800000 then
        (if 2 ^ 31 ≤ b then ExecFloat.Binary.ofNatBits 0xbf800000 else x)
      else ExecFloat.Binary.ofNatBits 0x7fc00000 := by
  have hw := F32.bits32_lt x
  have hn : decide ((0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat)
      = decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
    rw [mask_toNat, F32.word32_toNat]; simp only [decide_eq_decide]; omega
  have hq : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0x7f800000#32) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by
    rw [← BitVec.toNat_inj, F32.ax_toNat]; rfl
  unfold crF
  dsimp only
  rw [hn, F32.ax_toNat]
  simp only [hq, apply_ite BitVec.toNat, decide_eq_true_eq]
  rfl

/-- The tiny branch. -/
private theorem crF_tiny (m : Mode) (W : HCPWords) {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) :
    crF m W x = rndM m (mul64M m (extM m x)
      (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then f64w wHDn else f64w wHUp)) := by
  rw [crF_eq]; dsimp only; rw [ite_eq_left h]

/-- **The non-finite inputs.** -/
theorem crF_nan (m : Mode) (W : HCPWords) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (crF m W x) = true := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  rw [crF_eq]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by split_ifs <;> omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  decide

theorem crF_inf (m : Mode) (W : HCPWords) :
    crF m W F32.inf32 = F32.inf32 ∧ crF m W F32.ninf32 = mone32 := by
  constructor <;>
  · rw [crF_eq]
    simp +decide only [F32.inf32, F32.ninf32, mone32, ite_true, ite_false]

theorem crF_zero (m : Mode) (W : HCPWords) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : crF m W x = x := by
  rcases zero_cases hx h0 with rfl | rfl
  · rw [crF_tiny m W (by decide)]
    cases m <;> float_decide [extM, rndM, mul64M, f64w, wHUp, wHDn]
  · rw [crF_tiny m W (by decide)]
    cases m <;> float_decide [extM, rndM, mul64M, f64w, wHUp, wHDn]

/-- **Correctly rounded in every mode.** -/
theorem crF_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {ev : List (ℕ × List (ℕ × ℕ))}
    (h : CROK W c1 c2 c3 c4 c5 c6 Mathri.TMD.expm1fCellNear ev) (m : Mode) :
    Expm1Spec32RM m (crF m W) := by
  refine ⟨fun x hx h0 => ?_, fun x hx => crF_nan m W hx, (crF_inf m W).1, (crF_inf m W).2,
    fun x hx h0 => crF_zero m W hx h0⟩
  have hw := F32.bits32_lt x
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  have hsign := neg_iff hx h0
  set X := F32.val x
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [crF_tiny m W hs]
    have h1 : |X| < 1 / 2 ^ 25 := by
      have := (ax_lt_iff hx (by norm_num)).1 hs; rwa [wa25] at this
    have := crTiny m hx h0 h1 (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
      (by rw [decide_eq_true_iff]; exact hsign)
    simpa only [decide_eq_true_eq] using this
  have hlo : 1 / 2 ^ 25 ≤ |X| := by
    have := mt (ax_lt_iff hx (by norm_num)).2 hs; rwa [wa25, not_lt] at this
  rw [crF_eq]; dsimp only
  rw [ite_eq_right hs, ite_eq_left hfin]
  by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · have hneg := hsign.1 hn
    simp only [hn, ite_true]
    by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41900000
    · rw [ite_eq_left hm]
      have h18 : |X| < 18 := by
        have := (ax_lt_iff hx (by norm_num)).1 hm; rwa [wa18] at this
      rw [abs_of_neg hneg] at h18
      exact crMain h m hx hlo (by linarith only [h18])
        (by linarith only [hneg])
    · rw [ite_eq_right hm]
      have h18 : 18 ≤ |X| := by
        have := mt (ax_lt_iff hx (by norm_num)).2 hm; rwa [wa18, not_lt] at this
      rw [abs_of_neg hneg] at h18
      exact crBigNeg m (by linarith only [h18])
  · have hpos : 0 < X := by
      rcases lt_or_gt_of_ne h0 with h' | h'
      · exact absurd (hsign.2 h') hn
      · exact h'
    simp only [hn, ite_false]
    by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b17218
    · rw [ite_eq_left hm]
      have hH : |X| < 11629080 / 2 ^ 17 := by
        have := (ax_lt_iff hx (by norm_num)).1 hm; rwa [waHi] at this
      rw [abs_of_pos hpos] at hH
      exact crMain h m hx hlo (by linarith only [hpos]) hH
    · rw [ite_eq_right hm]
      have hH : 11629080 / 2 ^ 17 ≤ |X| := by
        have := mt (ax_lt_iff hx (by norm_num)).2 hm; rwa [waHi, not_lt] at this
      rw [abs_of_pos hpos] at hH
      exact hcpBig_pos m (expm1_ge_top hH)

end Mathri.Expm1
