/-
The rows of the binary64 `erfc` with FMA (docs/erfc.md): what the checks of a table give
(`ErfcRowOK`), and what depends on the sign of `x`.
-/
module

public import Mathri.Erfc.F64.Row.Fn
public import Mathri.Erf.F64.Row.Cell
import Mathri.Erf.F64.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows, for `x > 0` and for `x < 0`. -/
structure ErfcRowOK (T : List (BitVec 64)) : Prop where
  pos : ∀ j : ℕ, j < 33 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 1 (-1) (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  neg : ∀ j : ℕ, j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32)) C = true ∧
    rowOK 1 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32))
      (rwAt T (BitVec.ofNat 32 j <<< 4 + 3#32) 12) C.s0 C.eP F = true

/-- What depends on the sign of `x`. -/
theorem ec_sign (x : Binary64) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ rcM x = 0#64 ∧ (∀ r, rcR x r = r) ∧
        rcSg x = f64w 0xbff0000000000000) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ rcM x = 0xffffffffffffffff#64 ∧
        (∀ r, rcR x r = r + 3#32) ∧ rcSg x = f64w 0x3ff0000000000000) := by
  have hw := toNatBits_lt64 x
  have hs := sp64_sign_mask _ hw
  have hsh : (bits64 x >>> 63).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h] at hs
    have hm : rcM x = 0#64 := by
      have : bits64 x >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inl ⟨h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; exact BitVec.add_zero r
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl
  · rw [ite_eq_right h] at hs
    have hm : rcM x = 0xffffffffffffffff#64 := by
      have : bits64 x >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inr ⟨not_lt.1 h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; rfl
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl

end Mathri.Erfc
