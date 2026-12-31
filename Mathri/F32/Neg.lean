/-
Negation in binary32: of the sign bit, of a rounded binary64 (`rndF_neg`), and the strict enclosure of `-v`
from that of `v`, the ends negated and swapped (`enclX_neg`).
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Cvt
import Mathri.F32.Bits
import Mathri.F32.InShellSpec
import Mathri.F32.Interval
import Mathri.F32.Ops
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.F64 (rndF Fin64)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Negation flips the sign bit. -/
theorem signBit_neg (y : Binary32) : signBit (-y) = !signBit y := by
  have hw := bits32_lt y
  unfold signBit
  rw [← ofNatBits_xor_sign, toNatBits_ofNatBits32 _ (BitVec.isLt _)]
  have h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) ^^^ 0x80000000#32).msb =
      !(BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y)).msb := by
    rw [BitVec.msb_xor, show (0x80000000#32).msb = true by decide, Bool.xor_true]
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h
  exact h

/-- Rounding commutes with negation. -/
theorem rndF_neg {a : Binary64} (fa : Fin64 a) : rndF (-a) = -(rndF a) := by
  unfold rndF
  apply ExecFloat.Binary.toModel_inj.1
  rw [ExecFloat.Binary.toModel_neg]
  exact (ExecFloat.Binary.toModel_ofModel _).trans
    (((congrArg (fun m => Model.cast FloatFormat.binary64 FloatFormat.binary32 m)
      (ExecFloat.Binary.toModel_neg a)).trans
      (Model.cast_neg .nearest fa (.inl (by decide)))).trans
        (congrArg Model.neg (ExecFloat.Binary.toModel_ofModel _)).symm)

/-- **The strict enclosure of `-v`.** -/
theorem enclX_neg {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) : EnclX (-hi) (-lo) (-v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : ∀ {y : Binary32}, Fin32 (-y) → Fin32 y := fun {y} f => by
    unfold Fin32 at f ⊢; rwa [ExecFloat.Binary.isFinite_neg] at f
  refine ⟨encl_neg h1, fun hne z fz e => h2 (fun e' => hne (by rw [e'])) (-z) (neg_fin fz)
    (by rw [val_neg fz, e, neg_neg]), fun hv fl e => ?_, fun hv fh e => ?_⟩
  · rw [val_neg (hf fl), neg_eq_zero] at e
    rw [signBit_neg, h4 (by linarith only [hv]) (hf fl) e]; rfl
  · rw [val_neg (hf fh), neg_eq_zero] at e
    rw [signBit_neg, h3 (by linarith only [hv]) (hf fh) e]; rfl

end Mathri.F32
