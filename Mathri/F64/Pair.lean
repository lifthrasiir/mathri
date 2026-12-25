/-
The special inputs of a binary64 function of two arguments, read from the words of `|x|` and `|y|`:
which are finite, infinite or NaN.
-/
module

public import Mathri.F64.Special
public import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F64.Pair

open Mathri.F64 FloatLib.Floats

/-- The word of a binary64. -/
def wd (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The word of `|x|`. -/
def wAbs (x : Binary64) : BitVec 64 := wd x &&& 0x7fffffffffffffff#64

theorem wd_toNat (x : Binary64) : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [wd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F64.toNatBits_lt64 x)]

theorem wAbs_toNat (x : Binary64) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have c : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [wAbs, BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, wd_toNat]

theorem fin_iff_wAbs (x : Binary64) : Fin64 x ↔ (wAbs x).toNat < 0x7ff0000000000000 := by
  rw [wAbs_toNat]
  exact ⟨word_fin, fin_of_magword⟩

/-- The word equals that of a value exactly when the value does. -/
theorem wd_eq_iff (x y : Binary64) : wd x = wd y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [wd_toNat, wd_toNat] at h'
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h', ExecFloat.Binary.ofNatBits_toNatBits]
  · rintro rfl; rfl

/-- NaN exactly above the word of `+∞`. -/
theorem nan_iff_wAbs (x : Binary64) :
    ExecFloat.Binary.isNaN x = true ↔ 0x7ff0000000000000 < (wAbs x).toNat := by
  rw [wAbs_toNat]
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x7ff0000000000000 with h1 | h1
    · exact nan_not_fin h (fin_of_magword h1)
    · have := (inf_of_magword (x := x) (by omega)).2
      rw [h] at this; exact Bool.noConfusion this
  · intro h
    by_contra hc
    have := word_not_nan (Bool.eq_false_of_ne_true hc)
    omega

/-- A value that is neither finite nor a NaN is an infinity. -/
theorem inf_cases {x : Binary64} (hf : ¬ Fin64 x) (hn : ExecFloat.Binary.isNaN x = false) :
    x = inf64 ∨ x = ninf64 := by
  have h := word_inf (Bool.not_eq_true _ ▸ hf) hn
  have hw := Mathri.F64.toNatBits_lt64 x
  have : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨ ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by
    omega
  rcases this with h1 | h1
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl

/-- The test of the main path: both words below that of `+∞`. -/
theorem main_iff (x y : Binary64) :
    ((wAbs x + 0x10000000000000#64) ||| (wAbs y + 0x10000000000000#64)).toNat < (0x8000000000000000#64).toNat ↔
      Fin64 x ∧ Fin64 y := by
  rw [fin_iff_wAbs, fin_iff_wAbs]
  have hx := wAbs_toNat x
  have hy := wAbs_toNat y
  have ex : (wAbs x + 0x10000000000000#64).toNat = (wAbs x).toNat + 2 ^ 52 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have ey : (wAbs y + 0x10000000000000#64).toNat = (wAbs y).toNat + 2 ^ 52 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_or, ex, ey, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  constructor
  · intro h
    have h1 : (wAbs x).toNat + 2 ^ 52 ≤ ((wAbs x).toNat + 2 ^ 52 ||| (wAbs y).toNat + 2 ^ 52) :=
      Nat.left_le_or
    have h2 : (wAbs y).toNat + 2 ^ 52 ≤ ((wAbs x).toNat + 2 ^ 52 ||| (wAbs y).toNat + 2 ^ 52) :=
      Nat.right_le_or
    omega
  · intro ⟨h1, h2⟩
    exact Nat.or_lt_two_pow (by omega) (by omega)

end Mathri.F64.Pair
