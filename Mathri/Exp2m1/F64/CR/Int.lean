/-
The integers of the correctly rounded binary64 `2^x - 1`: when `intOK` holds on the word of `x`,
`x` is an integer `n` with `1 ≤ n ≤ 54` or `-53 ≤ n ≤ -1`, and `intV` is `RN(2^n - 1)` (one rounded
subtraction of `1` from the exact `2^n`) (`intV_spec`). `54` (where `2^54 - 1` is a tie) passes
`intOK` (`intOK_54`).
-/
module

public import Mathri.Exp2m1.F64.CR.Fn
public import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Exact
public import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Expm1 (wordOf)

private theorem ax_nat {w : ℕ} (hw : w < 2 ^ 64) : (ow w &&& 0x7fffffffffffffff#64).toNat = w % 2 ^ 63 := by
  rw [BitVec.toNat_and, ow_toNat hw]
  exact Nat.and_two_pow_sub_one_eq_mod w 63

private theorem intM_nat (ax : BitVec 64) : (intM ax).toNat = 2 ^ 52 + ax.toNat % 2 ^ 52 := by
  unfold intM
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0x0010000000000000#64).toNat = 2 ^ 52 * 1 from rfl,
    Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.mul_one]

/-- What `intOK` says about the word `w` of `x`: `|x| = k`, an integer of the range, and `intK` is
`k`. -/
theorem intOK_nat {w : ℕ} (hw : w < 2 ^ 64) (h : intOK (ow w) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (if w < 2 ^ 63 then 54 else 53) ∧ wordAbs (w % 2 ^ 63) = k ∧
      (intK (ow w &&& 0x7fffffffffffffff#64)).toNat = k ∧ 2 ^ 52 ≤ w % 2 ^ 63 := by
  unfold intOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  set ax := ow w &&& 0x7fffffffffffffff#64 with haxd
  have hA : ax.toNat = w % 2 ^ 63 := ax_nat hw
  set A := w % 2 ^ 63 with hAd
  have hA63 : A < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have hM := intM_nat ax
  rw [hA] at hM
  unfold intR at h
  simp only at h
  rw [← haxd] at h
  have hB : (intB (ow w)).toNat = if w < 2 ^ 63 then 0x005b000000000001 else 0x005a800000000001 := by
    unfold intB; rw [ow_toNat hw, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs <;> rfl
  split_ifs at h with hr
  · rw [BitVec.toNat_sub, hA, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
      hB] at hr
    have hrange : 0x3ff0000000000000 ≤ A ∧ A < (if w < 2 ^ 63 then 0x404b000000000001 else
        0x404a800000000001) := by
      by_cases hs : w < 2 ^ 63
      · rw [ite_eq_left hs] at hr ⊢; constructor <;> omega
      · rw [ite_eq_right hs] at hr ⊢; constructor <;> omega
    have hlt : A < 0x404b000000000001 := by split_ifs at hrange <;> omega
    set E := A / 2 ^ 52 with hEd
    have hE1 : 1023 ≤ E := by omega
    have hE2 : E ≤ 1028 := by omega
    have h64 : (1075 - E) % 64 = 1075 - E := Nat.mod_eq_of_lt (by omega)
    have hS : (intS ax).toNat = 1075 - E := by
      unfold intS
      rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hA, show (0x433#64).toNat = 1075 from rfl,
        Nat.shiftRight_eq_div_pow]
      omega
    have hK : (intK ax).toNat = (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1075 - E) := by
      unfold intK
      rw [BitVec.toNat_ushiftRight, hM, hS, h64, Nat.shiftRight_eq_div_pow]
    have hR := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, hK, hS, h64, hM, Nat.shiftLeft_eq] at hR
    set k := (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1075 - E) with hkd
    have hk64 : k * 2 ^ (1075 - E) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by have := Nat.mod_lt A (show 0 < 2 ^ 52 by norm_num); omega)
    rw [Nat.mod_eq_of_lt hk64] at hR
    have hwa : wordAbs A = k := by
      unfold wordAbs
      rw [← hR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num), ← hEd]
      have : (((1075 - E : ℕ) : ℤ) + ((E : ℕ) : ℤ) - 1075) = 0 := by omega
      rw [← add_sub_assoc, this, zpow_zero, mul_one]
    have hN : 2 ^ 52 ≤ A := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, zero_mul] at hR; omega
      · exact h0
    have hkb : (k : ℝ) ≤ (if w < 2 ^ 63 then 54 else 53 : ℕ) := by
      rw [← hwa]
      by_cases hs : w < 2 ^ 63
      · rw [ite_eq_left hs] at hrange ⊢
        have := sp64_le hN (show A ≤ 0x404b000000000000 by omega)
        have e : wordAbs 0x404b000000000000 = 54 := by unfold wordAbs; norm_num
        rw [e] at this; push_cast; exact this
      · rw [ite_eq_right hs] at hrange ⊢
        have := sp64_le hN (show A ≤ 0x404a800000000000 by omega)
        have e : wordAbs 0x404a800000000000 = 53 := by unfold wordAbs; norm_num
        rw [e] at this; push_cast; exact this
    refine ⟨k, hk1, ?_, hwa, hK, hN⟩
    have := (Nat.cast_le (α := ℝ)).1 hkb
    split_ifs at this ⊢ <;> exact this
  · have := congrArg BitVec.toNat h
    rw [hM] at this; simp at this; omega

/-- The word `n·2^52` is `2^(n - 1023)`. -/
theorem pow_word {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64) = 2 ^ ((n : ℤ) - 1023) := by
  have hw : n * 2 ^ 52 < 2 ^ 64 := by omega
  have ht := toNatBits_ofNatBits_lt (n * 2 ^ 52) hw
  have hf : Fin64 (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ?_⟩
  have hm : n * 2 ^ 52 % 2 ^ 63 = n * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  rw [val_word hf (by rw [ht, hm]; omega), ht, hm, ite_eq_left (by omega), one_mul]
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), Nat.add_zero, Nat.cast_pow,
    Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

set_option maxRecDepth 10000 in
/-- **The integers**: `intV` is `RN(2^x - 1)` when `intOK` holds. -/
theorem intV_spec {x : Binary64} (hx : Fin64 x) (h : intOK (wordOf x) = true) :
    Fin64 (intV (wordOf x)) ∧ val (intV (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  have hw := toNatBits_lt64 x
  obtain ⟨k, hk1, hk2, hwa, hK, hN⟩ := intOK_nat hw h
  have hv := val_word hx hN
  rw [hwa] at hv
  have hk54 : k ≤ 54 := by split_ifs at hk2 <;> omega
  -- the word of `2^n`
  have hs : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat hw
  obtain ⟨n, hn1, hn2, hn3, hwd, hvx⟩ : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2046 ∧ n ≤ 1077 ∧
      ((if (wordOf x).toNat < (0x8000000000000000#64).toNat then 0x3ff#64 + intK (wordOf x &&&
        0x7fffffffffffffff#64) else 0x3ff#64 - intK (wordOf x &&& 0x7fffffffffffffff#64)) <<< 52).toNat =
        n * 2 ^ 52 ∧ val x = (n : ℝ) - 1023 := by
    rw [hs, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine ⟨1023 + k, by omega, by omega, by omega, ?_, ?_⟩
      · rw [ite_eq_left hp, BitVec.toNat_shiftLeft, BitVec.toNat_add, hK,
          show (0x3ff#64).toNat = 1023 from rfl, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega)]
      · rw [hv, ite_eq_left hp]; push_cast; ring
    · refine ⟨1023 - k, by omega, by omega, by omega, ?_, ?_⟩
      · rw [ite_eq_right hp, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hK,
          show (0x3ff#64).toNat = 1023 from rfl, Nat.shiftLeft_eq]
        rw [show 2 ^ 64 - k + 1023 = (1023 - k) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show 1023 - k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [hv, ite_eq_right hp]; push_cast [show k ≤ 1023 by omega]; ring
  obtain ⟨fP, vP⟩ := pow_word hn1 hn2
  have fO : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := pow_word (n := 1023) (by norm_num) (by norm_num)
    rw [show (1023 : ℕ) * 2 ^ 52 = wOne64 from rfl] at this
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hint : val x = ((n : ℤ) - 1023 : ℤ) := by rw [hvx]; push_cast; ring
  have hpow : (2 : ℝ) ^ val x = 2 ^ ((n : ℤ) - 1023) := by rw [hint, Real.rpow_intCast]
  have hP : |val (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64)| ≤ 2 ^ 54 := by
    rw [vP, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ ((n : ℤ) - 1023) ≤ 2 ^ (54 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 54 := by norm_num
  obtain ⟨fS, -, -⟩ := rn_sub (B := 1) fP fO.1 hP (by rw [fO.2, abs_one]) (by norm_num)
  unfold intV
  simp only
  rw [hwd]
  refine ⟨fS, ?_⟩
  rw [sub_val fS, vP, fO.2, hpow]

/-- `54`, where `2^54 - 1` is a tie, passes the test: the exp path never sees it. -/
theorem intOK_54 : intOK (0x404b000000000000#64) = true := by decide

end Mathri.Exp2m1
