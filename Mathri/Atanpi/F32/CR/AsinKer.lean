/-
The kernel of `mathri_asinpif_cr` (`Mathri.Atanpi.aspAbsM`) on the word of `|x|`, `0 < |x| < 1`:
within `10·2^-52·asinpi|x|` of `asinpi|x|` (`aspAbs_acc`).

* `2^-12 ≤ |x| < 1`: the kernel of `mathri_asinf_cr` without FMA is within `2^-49` relative
  (`Mathri.Atan.asqAsinKer_acc`), the product by `RN(1/π)` adds `2^-51` (`mul_invPi_err`);
* `|x| < 2^-12`: the tiny arm, within `5·2^-52` (`Mathri.Atanpi.aspTiny_acc`,
  `Mathri.Atanpi.F32.CR.AsinTiny`).
-/
module

public import Mathri.Atanpi.F32.CR.AsinFn
import Mathri.Atanpi.F32.CR.AsinTiny
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atanpi.Spec
import Mathri.Real.ArcsinTaylor
import Mathri.Atan.F32.CR.CellPoly.SqAcc
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.InMin
import Mathri.F32.Word
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The main arm**, `2^-12 ≤ |x| < 1`: within `(2^-49 + 2^-51)` relative. -/
theorem aspMain_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (ExecFloat.Binary.mul (asqAsinKerM true m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))
        (f64w wAtpInvPi) m) ∧
      |val (ExecFloat.Binary.mul (asqAsinKerM true m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))
        (f64w wAtpInvPi) m) - asinpiR (|F32.val x|)| ≤ 10 / 2 ^ 52 * asinpiR |F32.val x| := by
  obtain ⟨fa, va⟩ := abs_word hx
  have ha : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat : Binary32) =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), F32.bits_lt32 _ (by omega)]
  obtain ⟨fy, ey⟩ := asqAsinKer_acc true m fa (by rw [ha]; omega) (by rw [ha]; omega)
  have hv := arcsin_nonneg.2 (abs_nonneg (F32.val x))
  simp only [F32.wordOf, ha, va, abs_of_nonneg hv] at fy ey
  obtain ⟨fp, ep⟩ := invPi_word
  have hu32 := F32.bits32_lt x
  have hA0 : 0 < |F32.val x| := abs_pos.2 ((F32.val_word_sign x hx).2.2.1 (by omega))
  have hA1 : |F32.val x| ≤ 1 := by
    have c := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 hw1
    have cv : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
    rw [cv] at c; exact c.le
  have hx12 : 1 / 2 ^ 12 ≤ |F32.val x| := (arc_abs_bounds hx).1 hw0
  have hA : 0 < arcsin |F32.val x| := arcsin_pos.2 hA0
  have hA2 : arcsin |F32.val x| < 2 := by
    have := arcsin_le_pi_div_two |F32.val x|; have := pi_lt_four; linarith only [this, ‹arcsin |F32.val x| ≤ π / 2›]
  have hA150 : 1 / 2 ^ 150 ≤ arcsin |F32.val x| := by
    have := Mathri.Real.arcsin_taylor3 (t := 1 / 2 ^ 12) (by norm_num) (by norm_num)
    have h2 : arcsin (1 / 2 ^ 12) ≤ arcsin |F32.val x| := arcsin_le_arcsin hx12
    have h3 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 12 + (1 / 2 ^ 12) ^ 3 / 6 := by norm_num
    linarith only [this.1, h2, h3]
  have hε : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 49 := le_rfl
  obtain ⟨hyp0, hlo, hhi⟩ := mul_invPi_range hA150 (by linarith only [hA2]) hε ey ep
  obtain ⟨fr, vr⟩ := mulM_spec m fy fp
    (by rw [abs_of_pos hyp0]; exact hhi.trans (by norm_num))
  have er := roundAtM_relErr m (by rw [abs_of_pos hyp0]; exact hlo)
  rw [← vr, abs_of_pos hyp0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at er
  refine ⟨fr, ?_⟩
  have hB : asinpiR |F32.val x| = arcsin |F32.val x| * (1 / π) := by unfold asinpiR; ring
  rw [hB]
  have := mul_invPi_err hA hε ey ep er
  have hB0 : 0 ≤ arcsin |F32.val x| * (1 / π) := by positivity
  have h : (1 / 2 ^ 49 + 2 / 2 ^ 52 : ℝ) ≤ 10 / 2 ^ 52 := by norm_num
  exact this.trans (mul_le_mul_of_nonneg_right h hB0)

/-- **The kernel of `mathri_asinpif_cr`**: on the word of `|x|`, `0 < |x| < 1`, within
`10·2^-52·asinpi|x|` of `asinpi|x|`. -/
theorem aspAbs_acc (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (aspAbsM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) ∧
      0 < asinpiR |F32.val x| ∧
      |val (aspAbsM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))) -
        asinpiR (|F32.val x|)| ≤ 10 / 2 ^ 52 * asinpiR |F32.val x| := by
  have hu32 := F32.bits32_lt x
  have hwn : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := by rw [BitVec.toNat_ofNat]; omega
  have hA0 : 0 < |F32.val x| := abs_pos.2 ((F32.val_word_sign x hx).2.2.1 (by omega))
  have hV0 : 0 < asinpiR |F32.val x| := div_pos (arcsin_pos.2 hA0) pi_pos
  refine ⟨?_, hV0, ?_⟩ <;> unfold aspAbsM <;> rw [hwn, show (0x39800000#32).toNat = 0x39800000 from rfl]
  all_goals by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left ht]; exact (aspTiny_acc m hx hw0 ht).1
  · rw [ite_eq_right ht]; exact (aspMain_acc m hx (by omega) hw1).1
  · rw [ite_eq_left ht]
    have := (aspTiny_acc m hx hw0 ht).2
    have h5 : 5 / 2 ^ 52 * asinpiR |F32.val x| ≤ 10 / 2 ^ 52 * asinpiR |F32.val x| :=
      mul_le_mul_of_nonneg_right (by norm_num) hV0.le
    exact this.trans h5
  · rw [ite_eq_right ht]; exact (aspMain_acc m hx (by omega) hw1).2

end Mathri.Atanpi
