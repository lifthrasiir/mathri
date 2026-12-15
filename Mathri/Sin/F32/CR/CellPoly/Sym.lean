/-
The kernel of the CellPoly `sinf` and `cosf` (docs/cellpoly.md) at `-x`, in the same mode: every
operation sees `|x|` and the bits of `x` other than its sign, so the kernel's result is the same
(cosf) or its negation (sinf) (`scpKerM_neg`). The checks of an instance evaluate the kernel at the
positive inputs only.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Fn
import Mathri.Sin.F32.CR.CellPoly.Bits
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The word of `-x`. -/
theorem scp_word_neg (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (-x)) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ 0x80000000#32 := by
  rw [← F32.ofNatBits_xor_sign x, F32.bits_lt32 _ (BitVec.isLt _), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem scp_abs_neg (x : Binary32) : ExecFloat.Binary.abs (-x) = ExecFloat.Binary.abs x := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs (-x)),
    ← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), F32.toNatBits_abs,
    F32.toNatBits_abs]
  unfold F32.wordOf
  rw [scp_word_neg]
  congr 2
  exact Mathri.CellPoly.bv_xor_and_of _ _ _ (by decide)

theorem scp_neg_neg (y : Binary64) : -(-y) = y := by
  apply Configured.Family.toModel_injective
  change ExecFloat.Binary.toModel (-(-y)) = ExecFloat.Binary.toModel y
  rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg, Model.neg_neg]

private theorem crPHW_neg (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) :
    crPHW T0 T1 T2 T3 (ux ^^^ 0x80000000#32) = crPHW T0 T1 T2 T3 ux := by
  have h1 : (ux ^^^ 0x80000000#32) &&& 0x7fffff#32 = ux &&& 0x7fffff#32 :=
    Mathri.CellPoly.bv_xor_and_of _ _ _ (by decide)
  have h2 : ((ux ^^^ 0x80000000#32) >>> 23) &&& 0xff#32 = (ux >>> 23) &&& 0xff#32 := by
    rw [BitVec.ushiftRight_xor_distrib]; exact Mathri.CellPoly.bv_xor_and_of _ _ _ (by decide)
  unfold crPHW
  rw [h1, h2]

private theorem crPHFM_neg (m : Mode) (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) :
    crPHFM m T0 T1 T2 T3 (ux ^^^ 0x80000000#32) = crPHFM m T0 T1 T2 T3 ux := by
  unfold crPHFM
  rw [crPHW_neg]

private theorem scpRedM_neg (m : Mode) (cos : Bool) (x : Binary32) :
    scpRedM m cos (-x) = scpRedM m cos x := by
  unfold scpRedM
  rw [scp_abs_neg]

private theorem scpTailM_flip (m : Mode) (cs : List Nat) (u : Binary64) (nb : BitVec 32) :
    scpTailM m cs u (nb ^^^ 1#32) = -scpTailM m cs u nb := by
  unfold scpTailM
  dsimp only
  by_cases h : nb &&& 1#32 = 1#32
  · have h' : ¬ (nb ^^^ 1#32) &&& 1#32 = 1#32 := fun h'' => (Mathri.CellPoly.bv_xor_one nb).1 h'' h
    simp only [h, h', ↓reduceIte, scp_neg_neg]
  · have h' : (nb ^^^ 1#32) &&& 1#32 = 1#32 := (Mathri.CellPoly.bv_xor_one nb).2 h
    simp only [h, h', ↓reduceIte]

/-- **The kernel at `-x`**: the same for cosf, negated for sinf. -/
theorem scpKerM_neg (m : Mode) (cos : Bool) (W : ScpWords) (x : Binary32) :
    scpKerM m cos W (-x) = if cos then scpKerM m cos W x else -scpKerM m cos W x := by
  unfold scpKerM
  dsimp only
  rw [scp_word_neg, scpRedM_neg, crPHFM_neg]
  have hm : ∀ w : BitVec 32, (w ^^^ 0x80000000#32) &&& 0x7fffffff#32 = w &&& 0x7fffffff#32 := by
    intro w; exact Mathri.CellPoly.bv_xor_and_of _ _ _ (by decide)
  rw [hm]
  cases cos
  · have hs : ∀ w : BitVec 32, scpSgn false (w ^^^ 0x80000000#32) = scpSgn false w ^^^ 1#32 := by
      intro w; unfold scpSgn; simp only [Bool.false_eq_true, ite_false]
      rw [BitVec.ushiftRight_xor_distrib]; rfl
    simp only [hs, ← BitVec.xor_assoc, scpTailM_flip, Bool.false_eq_true, ite_false]
    split_ifs <;> rfl
  · have hs : ∀ w : BitVec 32, scpSgn true (w ^^^ 0x80000000#32) = scpSgn true w := by
      intro w; rfl
    simp only [hs, ite_true]

end Mathri.Sin
