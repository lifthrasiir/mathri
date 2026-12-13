/-
`|x|` of a binary64: the word with the sign bit cleared (`toNatBits_abs64`), finite with the
absolute value (`abs_fin`, `val_abs`).
-/
module

public import Mathri.F64.Bits
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Clearing bit 63 by `xor` with itself. -/
private theorem xor_sign_shift64 (a : ℕ) : a ^^^ ((a >>> 63) <<< 63) = a % 2 ^ 63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h : 63 ≤ i
  · simp [h, show ¬ i < 63 by omega, show 63 + (i - 63) = i by omega]
  · simp [h, show i < 63 by omega]

/-- The word of `|x|` is the word of `x` with the sign bit cleared. -/
theorem toNatBits_abs64 (x : Binary64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have e1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
      (Model.abs (ExecFloat.Binary.toModel x)).toNatBits := by
    rw [← ExecFloat.Binary.toModel_abs]; rfl
  have e2 : ExecFloat.Binary.toNatBits x = (ExecFloat.Binary.toModel x).toNatBits := rfl
  rw [e1, e2, ← KernelPath.abs_eq_spec]
  generalize (ExecFloat.Binary.toModel x).toNatBits = a
  unfold KernelPath.abs KernelPath.copySign
  have hs : KernelPath.signedZero FloatFormat.binary64 = 1 := by decide
  have hp : KernelPath.signPos FloatFormat.binary64 = 63 := by decide
  change Nat.xor a (Nat.shiftLeft (Nat.mul (Nat.sub 1 (Nat.sub 1 (Nat.add
    (Nat.land a (KernelPath.magnitudeMask FloatFormat.binary64))
    (KernelPath.signedZero FloatFormat.binary64))))
    (Nat.xor (Nat.shiftRight a (KernelPath.signPos FloatFormat.binary64))
      (Nat.shiftRight 0 (KernelPath.signPos FloatFormat.binary64))))
    (KernelPath.signPos FloatFormat.binary64)) = _
  rw [hs, hp]
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.xor_eq, Nat.shiftLeft_eq', Nat.shiftRight_eq',
    Nat.zero_shiftRight, Nat.xor_zero]
  rw [show 1 - (1 - (a.land (KernelPath.magnitudeMask FloatFormat.binary64) + 1)) = 1 by omega,
    one_mul]
  exact xor_sign_shift64 a

/-- `|x|` is the word with the sign bit cleared. -/
theorem abs_eq_word (x : Binary64) :
    ExecFloat.Binary.abs x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]

section

variable {a : Binary64}

theorem abs_fin (ha : Fin64 a) : Fin64 (ExecFloat.Binary.abs a) :=
  ExecFloat.Binary.isFinite_abs_of_isFinite ha

theorem val_abs (ha : Fin64 a) : val (ExecFloat.Binary.abs a) = |val a| := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_abs]
  exact Model.toReal_abs_of_isFinite _ (by decide) ha

end

end Mathri.F64
