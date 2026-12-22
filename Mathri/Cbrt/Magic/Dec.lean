/-
The words of the magic-constant cube roots: for a normal word, `mgIb` is its magnitude word, `mgR`
the seed `magic - ⌊ib/3⌋`, and the facts the error analysis needs, in terms of the real `a = |x|`.
-/
module

public import Mathri.Cbrt.Magic.Core
public import Mathri.Cbrt.Magic.Seed
public import Mathri.F64.Scale
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.F64 Mathri.Real FloatLib.Floats

/-- `mid` as a binary64. -/
theorem midW_spec : Fin64 (f64w midW) ∧ val (f64w midW) = (midQ : ℝ) :=
  Mathri.Cbrt.cbQ_spec (w := midW) (q := midQ) (by decide +kernel)

theorem mgQ_eq (ib : BitVec 64) (h : ib.toNat < 2 ^ 63) : mgQ ib = BitVec.ofNat 64
    (ib.toNat / 3) := by
  unfold mgQ
  congr 1
  have h1 : (0x5555555555555556#64).toNat = 0x5555555555555556 := rfl
  rw [h1]
  generalize ib.toNat = n at h ⊢
  omega

theorem mgIb_toNat (x : Binary64) : (mgIb x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  unfold mgIb
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem mgR_eq (ib : BitVec 64) (h : ib.toNat < 2 ^ 63) :
    mgR ib = ExecFloat.Binary.ofNatBits (magic - ib.toNat / 3) := by
  unfold mgR
  rw [mgQ_eq ib h]
  refine congrArg ExecFloat.Binary.ofNatBits ?_
  have hm : (0x553c71c71c71c71c#64).toNat = magic := rfl
  have hm' : magic = 0x553c71c71c71c71c := rfl
  have h3 : ib.toNat / 3 < 3074457345618258603 := by omega
  generalize ib.toNat / 3 = k at h3
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hm, Nat.mod_eq_of_lt (a := k) (by omega)]
  have e : 2 ^ 64 - k + magic = 2 ^ 64 + (magic - k) := by rw [hm']; omega
  rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hm']; omega)]

/-- The magnitude of a normal word is its `wordAbs`. -/
theorem val_ofNatBits_wordAbs (ib : ℕ) (h1 : 2 ^ 52 ≤ ib) (h2 : ib < 2047 * 2 ^ 52) :
    val (ExecFloat.Binary.ofNatBits ib : Binary64) = wordAbs ib := by
  have := (val_ofNatBits_normal false (ib / 2 ^ 52) (ib % 2 ^ 52) (by omega) (by omega)
    (Nat.mod_lt _ (by norm_num))).2
  rw [show (if false = true then 2 ^ 63 else 0) + ib / 2 ^ 52 * 2 ^ 52 + ib % 2 ^ 52 = ib by
    simp; omega] at this
  rw [this, wordAbs]; simp

end Mathri.Cbrt.Magic
