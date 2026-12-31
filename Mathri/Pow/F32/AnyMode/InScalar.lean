/-
The scalar directed interval programs. The sign of y times log₂ |x| and the
magnitude of y determine the whole cell at either end of the exponent range.
The SPMD programs use the same computation as before.
-/
module

public import Mathri.Pow.F32.AnyMode.In
public import Mathri.Pow.F32.AnyMode.Scalar
import Mathri.Pow.F32.AnyMode.Ends
import Mathri.Pow.F32.AnyMode.Log
import Mathri.Pow.F32.FastFns
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.ModeRound
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F32.Any.InScalar

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Scalar (mag mag_word)

set_option exponentiation.threshold 2000

/-- Run the tables for 2^-38 ≤ |y| < 2^32. -/
abbrev mid (u : BitVec 32) : Prop :=
  (mag u - 0x2c800000#32).toNat < (0x23000000#32).toNat

/-- The exponent is positive when y and |x| − 1 have the same sign. -/
abbrev up (ux uy : BitVec 32) : Prop :=
  ((mag ux - 0x3f800000#32) ^^^ uy).toNat < (0x80000000#32).toNat

def shortcut (body : InBody) : InBody :=
  let hi : Exp InCtx .bool :=
    .ult (.xor (.isub (v# 2) (.word 0x3f800000#32)) (v# 3)) (.word 0x80000000#32)
  let w : Exp InCtx .u32 := .ite (.ult (v# 1) (.word 0x2c800000#32))
    (.ite hi (.word 0x3f800000#32) (.word 0x3f7fffff#32))
    (.ite hi (.word 0x7f7fffff#32) (.word 0#32))
  .ite (.ult (.isub (v# 1) (.word 0x2c800000#32)) (.word 0x23000000#32))
    body (wordEndsIR w (v# 0))

def scalarFn (pr : Bool) (name : String) : Fn2I :=
  ⟨name, inGate pr (shortcut (inCore true tab))⟩

private theorem limits {y : Binary32} (fy : F32.Fin32 y) (h : ¬ mid (wordOf y)) :
    (mag (wordOf y)).toNat < (0x2c800000#32).toNat ∧ |F32.val y| < 1 / 2 ^ 38 ∨
    (0x4f800000#32).toNat ≤ (mag (wordOf y)).toNat ∧ 2 ^ 32 ≤ |F32.val y| := by
  by_cases c : (mag (wordOf y)).toNat < (0x2c800000#32).toNat
  · refine .inl ⟨c, ?_⟩
    rw [mag_word] at c
    have a := (F32.word_cmp32 fy (c := 0x2c800000) (by decide)).1 c
    norm_num [F32.wordAbs32] at a ⊢
    exact a
  have a : (0x4f800000#32).toNat ≤ (mag (wordOf y)).toNat := by
    simp only [mid, BitVec.toNat_sub, show (0x2c800000#32).toNat = 0x2c800000 from rfl,
      show (0x23000000#32).toNat = 0x23000000 from rfl,
      show (0x4f800000#32).toNat = 0x4f800000 from rfl] at *
    omega
  refine .inr ⟨a, ?_⟩
  rw [mag_word] at a
  have q := F32.word_cmp32 fy (c := 0x4f800000) (by decide)
  have g : F32.wordAbs32 0x4f800000 ≤ |F32.val y| := by
    rcases eq_or_lt_of_le a with e | e
    · exact (q.2.1 e.symm).symm.le
    · exact (q.2.2 e).le
  norm_num [F32.wordAbs32] at g ⊢
  exact g


private theorem up_sign {x y : Binary32} (fx : F32.Fin32 x) (fy : F32.Fin32 y)
    (x0 : F32.val x ≠ 0) (x1 : |F32.val x| ≠ 1) (y0 : F32.val y ≠ 0) :
    up (wordOf x) (wordOf y) ↔ 0 < F32.val y * Real.logb 2 (|F32.val x|) := by
  have top (w : BitVec 32) : w.toNat < (0x80000000#32).toNat ↔ w.msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    omega
  have xor (a b : Bool) : (a ^^ b) = false ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  have bit : up (wordOf x) (wordOf y) ↔
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y) := by
    unfold up
    rw [top, BitVec.msb_xor, xor, BitVec.msb_eq_decide, BitVec.msb_eq_decide,
      BitVec.toNat_sub, mag_word, F32.wordOf_toNat, show (0x3f800000#32).toNat = 0x3f800000 from rfl]
    simp only [decide_eq_true_eq]
    omega
  obtain ⟨pos, neg, -⟩ := F32.val_word_sign y fy
  have s : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y ↔ F32.val y < 0 :=
    ⟨fun h => lt_of_le_of_ne (neg h) y0, fun h => le_of_not_gt fun g => not_lt.mpr (pos g) h⟩
  have q := F32.word_cmp32 fx (c := 0x3f800000) (by decide)
  rw [show F32.wordAbs32 0x3f800000 = 1 by norm_num [F32.wordAbs32]] at q
  rw [bit, s]
  by_cases a : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · have n := Real.logb_neg (by norm_num : (1 : ℝ) < 2) (abs_pos.2 x0) (q.1 a)
    simp only [a, true_iff]
    exact ⟨fun h => mul_pos_of_neg_of_neg h n, fun h => lt_of_not_ge fun g =>
      (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos g n.le)) h⟩
  · have n := Real.logb_pos (by norm_num : (1 : ℝ) < 2)
      (q.2.2 (lt_of_le_of_ne (not_lt.1 a) (fun e => x1 (q.2.1 e.symm))))
    simp only [a, false_iff, mul_pos_iff_of_pos_right n]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) y0.symm, fun h => not_lt.mpr h.le⟩

private theorem tiny_sq (m : Mode) {t : Binary64} (ft : Fin64 t)
    (ht : |val t| ≤ 1 / 2 ^ 30 * (3 / 4)) : mul64M m t t < f64w wSqT := by
  have sq : |val t * val t| ≤ 3 / 2 ^ 62 := by
    rw [abs_mul]
    exact (mul_le_mul ht ht (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fm, vm⟩ := mulM_spec m ft ft (sq.trans (by norm_num))
  have r := Model.roundAt_mono F64.fmt ((le_abs_self _).trans sq) m
  have e : Model.roundAt F64.fmt (3 / 2 ^ 62 : ℝ) m = 3 / 2 ^ 62 := by
    refine Model.roundAt_of_genericFormat F64.fmt ((F64.onGrid_iff _).2 ?_) m
    rw [show (3 / 2 ^ 62 : ℝ) = ((3 : ℤ) : ℝ) * 2 ^ (-62 : ℤ) by norm_num]
    exact onGrid_of_int 3 (-62) (by norm_num) (by norm_num)
  rw [e, ← vm] at r
  obtain ⟨fq, vq⟩ := F64.of_decodes (w := wSqT) (q := 1 / 2 ^ 60) (by decide +kernel)
  rw [lt_iff fm fq, vq]
  exact lt_of_le_of_lt r (by norm_num)


private theorem outer (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t)
    (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) (hX : 256 ≤ |X|) (XB : |X| ≤ 2 ^ 140) (s : Bool) :
    endsTM m s t = wordE (if 0 < X then 0x7f7fffff#32 else 0#32) s := by
  unfold endsTM
  obtain ⟨a, b⟩ := abs_le.mp h
  have hh : ¬ mul64M m t t < f64w wSqT := by
    intro c
    have nz : X ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hX)
    obtain ⟨l, r⟩ := abs_lt.mp (tiny_near m ft nz XB h c).1
    rcases lt_or_gt_of_ne nz with p | p
    · rw [abs_of_neg p] at hX
      have v := Mathri.Real.two_rpow_le (x := X) (y := ((-1 : ℤ) : ℝ)) (by norm_num; linarith only [hX])
      rw [Mathri.Real.two_rpow_int] at v
      norm_num at v
      linarith only [v, l]
    · rw [abs_of_pos p] at hX
      have v := Mathri.Real.two_rpow_le (x := (1 : ℝ)) (y := X) (by linarith only [hX])
      rw [Real.rpow_one] at v
      linarith only [v, r]
  simp only [ite_eq_right hh, lt_iff ft ovf_val.1, ovf_val.2, lt_iff ft und_val.1, und_val.2]
  by_cases p : 0 < X
  · rw [abs_of_pos p] at hX a
    rw [ite_eq_left p, ite_eq_right (by linarith only [a, hX])]
  · rw [abs_of_nonpos (not_lt.mp p)] at hX b
    rw [ite_eq_right p, ite_eq_left (by linarith only [b, hX]), ite_eq_left (by linarith only [b, hX])]

local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

private theorem shortcut_eq (pr : Bool) (m : Mode) (x y : Binary32)
    (h : domIn pr (wordOf x) (wordOf y) = true) :
    (shortcut (inCore true tab)).evalM m consts (inArgs pr x y) =
      (inCore true tab).evalM m consts (inArgs pr x y) := by
  have full := powInIR_evalM true pr m tab x y
  rw [powInIR, inGate_evalM, powInM, ite_eq_left h, ite_eq_left h] at full
  simp only [shortcut, Exp.evalM, wordEndsIR_evalM, inArgs, Env.get, decide_eq_true_eq]
  change (if mid (wordOf y) then (inCore true tab).evalM m consts (inArgs pr x y)
    else wordE (if (mag (wordOf y)).toNat < (0x2c800000#32).toNat then
      (if up (wordOf x) (wordOf y) then 0x3f800000#32 else 0x3f7fffff#32)
      else (if up (wordOf x) (wordOf y) then 0x7f7fffff#32 else 0#32))
      (negIn pr (wordOf x) (wordOf y))) =
      (inCore true tab).evalM m consts (inArgs pr x y)
  by_cases md : mid (wordOf y)
  · rw [ite_eq_left md]
  rw [ite_eq_right md]
  obtain ⟨g, fx, fy, va, x0, y0, x1⟩ := in_abs_dom h
  obtain ⟨ft, et, X0, XB⟩ := powT_spec true m tabOK g
  rw [← tab] at ft et
  obtain ⟨a, b, -, q, -⟩ := powfG'_dom g
  obtain ⟨-, -, lo, hi⟩ := logM_spec true m tabOK a b q
  rw [va] at et X0 XB lo hi
  simp only [full, up_sign fx fy x0 x1 y0]
  rcases limits fy md with ⟨c, d⟩ | ⟨c, d⟩
  · have hX : |F32.val y * Real.logb 2 (|F32.val x|)| ≤ 1 / 2 ^ 31 := by
      rw [abs_mul]
      exact (mul_le_mul d.le hi (abs_nonneg _) (by positivity)).trans (by norm_num)
    have z := tiny_sq m ft (by
      have r := abs_sub_abs_le_abs_sub (val (powT true m tab (absF x) y))
        (F32.val y * Real.logb 2 (|F32.val x|))
      linarith only [r, et, hX])
    have sn := (tiny_near m ft X0 XB et z).2
    simp only [ite_eq_left c, endsTM, ite_eq_left z, sn]
    rcases lt_or_gt_of_ne X0 with s | s
    · rw [ite_eq_left s, ite_eq_right (not_lt.mpr s.le)]
    · rw [ite_eq_right (not_lt.mpr s.le), ite_eq_left s]
  · have hX : 256 ≤ |F32.val y * Real.logb 2 (|F32.val x|)| := by
      rw [abs_mul]
      exact le_trans (by norm_num : (256 : ℝ) ≤ 2 ^ 32 * (1 / 2 ^ 24))
        (mul_le_mul d lo (by positivity) (abs_nonneg _))
    have nc : ¬(mag (wordOf y)).toNat < (0x2c800000#32).toNat :=
      not_lt.mpr (le_trans (by decide : (0x2c800000#32).toNat ≤ (0x4f800000#32).toNat) c)
    rw [ite_eq_right nc, outer m ft et hX XB]

theorem same (pr : Bool) (name : String) (m : Mode) :
    (scalarFn pr name).runM m = (powInFn true pr name).runM m := by
  funext x y
  unfold scalarFn powInFn Fn2I.runM
  simp only [powInIR, inGate_evalM]
  by_cases h : domIn pr (wordOf x) (wordOf y) = true
  · simp only [ite_eq_left h, shortcut_eq pr m x y h]
  · simp only [ite_eq_right h]

end Mathri.Pow.F32.Any.InScalar
