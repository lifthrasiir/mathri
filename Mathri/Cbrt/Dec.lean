/-
The words of the reduction that `cbrtf` and `cbrt` share (`Mathri.Cbrt.Kernel`): for a binary64
word `w` with the fraction `F = w mod 2^52`, `cbSig` is `1 + F/2^52` (`cbSig_spec`) and `cbR` is
`R[j]`, `j = ⌊F/2^45⌋` (`idxJ`, `cbR_eq`); a normal word with a sign is the signed value of its
magnitude (`ofWord_val`).
-/
module

public import Mathri.Cbrt.Kernel
public import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt

open Mathri.F64 FloatLib.Floats

/-- Disjoint bits: `f ||| k·2^n = f + k·2^n` for `f < 2^n`. -/
theorem or_add {f n : ℕ} (k : ℕ) (h : f < 2 ^ n) : f ||| k * 2 ^ n = f + k * 2 ^ n := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  ring

/-- **A normal word with a sign** `s ∈ {0, 2^63}`. -/
theorem ofWord_val {v s : ℕ} (hv : v < 2 ^ 63) (hE : 1 ≤ v / 2 ^ 52) (hE' : v / 2 ^ 52 ≤ 2046)
    (hs : s = 0 ∨ s = 2 ^ 63) :
    Fin64 (ExecFloat.Binary.ofNatBits (v + s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (v + s) : Binary64) = (if s = 0 then 1 else -1) * wordAbs v := by
  have hb := toNatBits_ofNatBits_lt (v + s) (by omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits (v + s) : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, hb]; omega
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hb]; omega), hb, show (v + s) % 2 ^ 63 = v by omega]
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right (by norm_num)]

/-- **The significand** `1 + F/2^52`. -/
theorem cbSig_spec {w : ℕ} (hw : w < 2 ^ 64) :
    Fin64 (cbSig (BitVec.ofNat 64 w)) ∧
      val (cbSig (BitVec.ofNat 64 w)) = ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52 := by
  have hb : ((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat =
      w % 2 ^ 52 + 1023 * 2 ^ 52 + 0 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl,
      or_add _ (Nat.mod_lt _ (by norm_num)), add_zero]
  unfold cbSig
  rw [hb]
  obtain ⟨f, v⟩ := ofWord_val (v := w % 2 ^ 52 + 1023 * 2 ^ 52) (s := 0) (by omega) (by omega)
    (by omega) (.inl rfl)
  refine ⟨f, ?_⟩
  rw [v, ite_eq_left rfl, one_mul]
  unfold wordAbs
  rw [show (w % 2 ^ 52 + 1023 * 2 ^ 52) % 2 ^ 52 = w % 2 ^ 52 by omega,
    show (w % 2 ^ 52 + 1023 * 2 ^ 52) / 2 ^ 52 = 1023 by omega]
  norm_num
  ring

/-- The index `j`. -/
theorem idxJ {w : ℕ} (hw : w < 2 ^ 64) :
    (((BitVec.ofNat 64 w) >>> 45) &&& 127#64).toNat = w % 2 ^ 52 / 2 ^ 45 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.shiftRight_eq_div_pow, show (127#64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`R[j]`.** -/
theorem cbR_eq {w : ℕ} (hw : w < 2 ^ 64) (hR : Data.R.length = 128) :
    cbR (BitVec.ofNat 64 w) =
      ExecFloat.Binary.ofNatBits (Data.R.getD (w % 2 ^ 52 / 2 ^ 45) 0).toNat := by
  unfold cbR
  rw [BitVec.toNat_setWidth, idxJ hw, hR]
  congr 4
  omega

end Mathri.Cbrt
