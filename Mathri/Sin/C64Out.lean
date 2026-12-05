/-
The output of the accurate path of the correctly rounded binary64 `sin`: the binary64 word of
`±RN(N/2^224)`, built from the top 64 bits of `N` (jammed: the discarded bits leave a sticky bit),
rounded by 11 bits to nearest-even, and the exponent `log₂N + 799`.
-/
import Mathri.Sin.C64Rnd
import Mathri.F64.Bits

set_option maxRecDepth 20000

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem toNatBits_ofNatBits64 (w : ℕ) (hw : w < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w hw

/-- A word whose exponent field is not all ones is finite. -/
theorem fin_ofNatBits (w : ℕ) (hw : w < 2 ^ 64) (he : w / 2 ^ 52 % 2048 ≠ 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64) = m :=
    ⟨_, rfl⟩
  have hb : m.bits.toNat = w := by
    rw [← toNatBits_ofNatBits64 w hw, ← hm]; rfl
  obtain ⟨-, hE, -⟩ := fields_of_word m
  rw [hb] at hE
  change Model.isFinite (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64)) = true
  rw [hm]
  simp [Model.isFinite, Model.IEEE.isFinite, FloatFormat.expAllOnesNat]
  exact fun h => he (hE.symm.trans h)

/-- The value of a normal word `s·2^63 + E·2^52 + F` (`0 < E < 2047`, `F < 2^52`). -/
theorem val_ofNatBits_normal (s : Bool) (E F : ℕ) (hE0 : 0 < E) (hE : E < 2047) (hF : F < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F) : Binary64) =
        (if s then -1 else 1) * ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  set w := (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F with hw
  have hlt : w < 2 ^ 64 := by rw [hw]; split_ifs <;> omega
  have hexp : w / 2 ^ 52 % 2048 = E := by
    rw [hw, show (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F = F + 2 ^ 52 * ((if s then 2048 else 0) + E) by
      split_ifs <;> ring, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hF, Nat.zero_add]
    split_ifs <;> omega
  have hfrac : w % 2 ^ 52 = F := by
    rw [hw, show (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F = F + 2 ^ 52 * ((if s then 2048 else 0) + E) by
      split_ifs <;> ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hF]
  have hsgn : (w / 2 ^ 63 = 1) ↔ s = true := by rw [hw]; cases s <;> simp <;> omega
  have hfin := fin_ofNatBits w hlt (by omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [toNatBits_ofNatBits64 w hlt]; omega), toNatBits_ofNatBits64 w hlt,
    hexp, hfrac]
  simp only [show (w / 2 ^ 63 = 1) = (s = true) from propext hsgn]

end Mathri.F64

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- The binary64 word of `±RN(N/2^224)` for `2^162 ≤ N < 2^225`. -/
def c64Bits (N : ℕ) (s : Bool) : ℕ :=
  (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 + roundShiftRightEven (shiftRightJam N (N.log2 - 63)) 11

theorem c64Bits_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 224) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 = Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  rw [c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799) (H - 2 ^ 52) (by omega) (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 799) * 2 ^ 52 + (H - 2 ^ 52) by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 799 : ℕ) : ℤ) - 1075 = (L : ℤ) - 276 := by push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he]
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 800) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 800) * 2 ^ 52 + 0 by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 800 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 := by push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

end Mathri.Sin
