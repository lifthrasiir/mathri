/-
The exponent of the binary64 `pown` as a double-double: `nh = RN(n)` (`cvt64`) and the exact
remainder `nl = n - nh` (`pnNl`). From the word of `nh`: when its exponent field is above `1075`,
`nh` is the integer `±(2^52 + f)·2^s` with `1 ≤ s ≤ 11` (`|nh| ≤ 2^63`); the word program builds it
modulo `2^64` (`pnNw`), and `cvt64(n - nh)` is exact since `|n - nh| ≤ 2^10`. Otherwise
`|n| < 2^53`, `nh = n` and `nl = 0` (`pn_split`).
-/
module

public import Mathri.Pow.F64.Fn
public import Mathri.F64.Cvt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The biased exponent field of a word. -/
def pnBe (u : BitVec 64) : BitVec 64 := (u >>> 52) &&& 0x7ff#64

/-- The integer of a binary64 word with an exponent field above `1075`, modulo `2^64`. -/
def pnNw (u : BitVec 64) : BitVec 64 :=
  if decide (u >>> 63 = 1#64) then
    0#64 - (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< ((pnBe u - 1075#64).toNat % 64))
  else ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< ((pnBe u - 1075#64).toNat % 64)

/-- `nl = n - RN(n)`, exactly. -/
def pnNl (n : BitVec 64) : Binary64 :=
  if decide ((1075#64).toNat < (pnBe (word64 (cvt64F n))).toNat) then
    cvt64F (n - pnNw (word64 (cvt64F n)))
  else ofW64 0#64

private theorem pnBe_toNat (B : ℕ) (hB : B < 2 ^ 64) : (pnBe (BitVec.ofNat 64 B)).toNat = B / 2 ^ 52 % 2048 := by
  unfold pnBe
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- The difference of two words as integers, when it is small. -/
private theorem toInt_sub_small (n N : BitVec 64) (a : ℤ) (hN : (N.toNat : ℤ) % 2 ^ 64 = a % 2 ^ 64)
    (hd : |n.toInt - a| ≤ 2 ^ 62) : (n - N).toInt = n.toInt - a := by
  have h1 := n.isLt
  have h2 := N.isLt
  rw [BitVec.toInt_eq_toNat_cond n] at hd ⊢
  rw [BitVec.toInt_eq_toNat_cond (n - N), BitVec.toNat_sub]
  rw [abs_le] at hd
  split_ifs at hd ⊢ <;> omega

private theorem onGrid_two_pow (k : ℕ) (hk : k ≤ 1000) : OnGrid ((2 : ℝ) ^ k) :=
  ⟨1, k, by rw [zpow_natCast]; ring, by norm_num, by omega⟩

set_option maxRecDepth 10000 in
/-- `RN(t)` for an integer `|t| ≤ 2^63`: at most `2^63` in magnitude, within `2^10` of `t`. -/
private theorem pn_round (t : ℤ) (ht : |t| ≤ 2 ^ 63) :
    |Model.roundAt fmt (t : ℝ)| ≤ 2 ^ 63 ∧ |Model.roundAt fmt (t : ℝ) - t| < 1025 := by
  have hu := u_eq
  have hη := η_le
  have htr : |(t : ℝ)| ≤ 2 ^ 63 := by exact_mod_cast ht
  obtain ⟨hl, hh⟩ := abs_le.1 htr
  have g := onGrid_two_pow 63 (by norm_num)
  have g' : OnGrid (-(2 : ℝ) ^ 63) := by
    obtain ⟨m, e, h1, h2, h3⟩ := g; exact ⟨-m, e, by rw [h1]; push_cast; ring, by rwa [abs_neg], h3⟩
  have m1 := Model.roundAt_mono fmt hh
  have m2 := Model.roundAt_mono fmt hl
  rw [roundAt_of_onGrid g] at m1
  rw [roundAt_of_onGrid g'] at m2
  refine ⟨abs_le.2 ⟨m2, m1⟩, ?_⟩
  have := roundAt_err (t : ℝ)
  rw [hu] at this
  have h3 := mul_le_mul_of_nonneg_left htr (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  have : (0 : ℝ) < 1 := one_pos
  linarith only [this, h3, hη, ‹|Model.roundAt fmt (t : ℝ) - t| ≤ _›]

private theorem zero_w64 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := Mathri.F64.zero64_spec

set_option maxRecDepth 10000 in
/-- **The split of `n`**: `nh + nl = n` exactly, with `|nl| ≤ 2^10` and `|nl| ≤ 2^-43·|nh|`. -/
theorem pn_split (n : BitVec 64) :
    Fin64 (cvt64F n) ∧ Fin64 (pnNl n) ∧ val (cvt64F n) + val (pnNl n) = n.toInt ∧
      |val (pnNl n)| ≤ 2 ^ 10 ∧ |val (pnNl n)| ≤ 1 / 2 ^ 43 * |val (cvt64F n)| ∧
      |val (cvt64F n)| ≤ 2 ^ 63 := by
  obtain ⟨fh, vh⟩ := cvt64_spec n
  set t := n.toInt with htd
  have ht : |t| ≤ 2 ^ 63 := by
    have := BitVec.toInt_lt (x := n); have := BitVec.le_toInt n
    rw [abs_le]; constructor <;> norm_num at * <;> omega
  obtain ⟨hvb, hvt⟩ := pn_round t ht
  rw [← vh] at hvb hvt
  set v := val (cvt64F n) with hvd
  set B := ExecFloat.Binary.toNatBits (cvt64F n) with hBd
  have hB : B < 2 ^ 64 := toNatBits_lt64 _
  have hbe := pnBe_toNat B hB
  unfold pnNl
  rw [show word64 (cvt64F n) = BitVec.ofNat 64 B from rfl, hbe]
  by_cases hc : 1075 < B / 2 ^ 52 % 2048
  · rw [ite_eq_left (by simp only [BitVec.toNat_ofNat]; exact decide_eq_true hc)]
    -- `v = ±K`, `K = (2^52 + f)·2^s`
    set s := B / 2 ^ 52 % 2048 - 1075 with hsd
    set K : ℕ := (2 ^ 52 + B % 2 ^ 52) * 2 ^ s with hKd
    have hv := val_of_word (cvt64F n) fh (by omega)
    have hz : (2 : ℝ) ^ (((B / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) = ((2 ^ s : ℕ) : ℝ) := by
      rw [show ((B / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075 = (s : ℤ) by omega, zpow_natCast]; push_cast; rfl
    rw [hz, ← hBd] at hv
    have hvK : v = (if B / 2 ^ 63 = 1 then -1 else 1) * (K : ℝ) := by
      rw [hvd, hv, hKd]; push_cast; ring
    have hKv : (K : ℝ) = |v| := by
      rw [hvK]; split_ifs <;> simp
    have hK63 : K ≤ 2 ^ 63 := by
      have : (K : ℝ) ≤ 2 ^ 63 := by rw [hKv]; exact hvb
      exact_mod_cast this
    have hs11 : s ≤ 11 := by
      have h1 : 2 ^ 52 * 2 ^ s ≤ K := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ s ≤ 2 ^ 11 := by
        have : 2 ^ 52 * 2 ^ s ≤ 2 ^ 52 * 2 ^ 11 := by omega
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
    have hK53 : 2 ^ 53 ≤ K := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 2 ^ 52 * 2 ^ s ≤ K := Nat.mul_le_mul_right _ (by omega)
      omega
    -- the word of `K`
    have hM : ((((BitVec.ofNat 64 B) &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<<
        ((pnBe (BitVec.ofNat 64 B) - 1075#64).toNat % 64)).toNat = K := by
      have hsh : (pnBe (BitVec.ofNat 64 B) - 1075#64).toNat % 64 = s := by
        rw [BitVec.toNat_sub, hbe]; simp only [BitVec.toNat_ofNat]; omega
      rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hB, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
        Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq, hKd,
        Nat.add_comm (B % 2 ^ 52)]
      exact Nat.mod_eq_of_lt (by omega)
    set a : ℤ := if B / 2 ^ 63 = 1 then -(K : ℤ) else K with had
    have hva : v = a := by rw [hvK, had]; split_ifs <;> push_cast <;> ring
    have hta : |t - a| ≤ 1024 := by
      have : |((t - a : ℤ) : ℝ)| < 1025 := by
        push_cast; rw [← hva, abs_sub_comm]; exact hvt
      have : |t - a| < 1025 := by exact_mod_cast this
      omega
    have hsgn : decide (BitVec.ofNat 64 B >>> 63 = 1#64) = decide (B / 2 ^ 63 = 1) := by
      apply decide_eq_decide.2
      constructor
      · intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB,
          Nat.shiftRight_eq_div_pow] at this; exact this
      · intro h; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB,
          Nat.shiftRight_eq_div_pow, h]; rfl
    have hN : ((pnNw (BitVec.ofNat 64 B)).toNat : ℤ) % 2 ^ 64 = a % 2 ^ 64 := by
      unfold pnNw
      rw [hsgn, had]
      generalize hMw : (((BitVec.ofNat 64 B) &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<<
        ((pnBe (BitVec.ofNat 64 B) - 1075#64).toNat % 64) = Mw at hM ⊢
      by_cases hs : B / 2 ^ 63 = 1
      · simp only [hs, decide_true, ite_true, BitVec.toNat_sub, hM]
        simp only [BitVec.toNat_ofNat]; omega
      · simp only [hs, decide_false, Bool.false_eq_true, ite_false, hM]
    have hsub := toInt_sub_small n _ a hN (by rw [← htd]; exact hta.trans (by norm_num))
    obtain ⟨fl, vl⟩ := cvt64_spec (n - pnNw (BitVec.ofNat 64 B))
    rw [hsub, ← htd] at vl
    have hg : OnGrid (((t - a : ℤ) : ℝ)) := onGrid_int _ (lt_of_le_of_lt hta (by norm_num))
    rw [roundAt_of_onGrid hg] at vl
    push_cast at vl
    refine ⟨fh, fl, ?_, ?_, ?_, hvb⟩
    · rw [vl, hva]; ring
    · rw [vl]; have : |((t - a : ℤ) : ℝ)| ≤ 1024 := by exact_mod_cast hta
      push_cast at this; linarith only [this]
    · rw [vl, ← hKv]
      have : |((t - a : ℤ) : ℝ)| ≤ 1024 := by exact_mod_cast hta
      push_cast at this
      have h2 : ((2 ^ 53 : ℕ) : ℝ) ≤ K := by exact_mod_cast hK53
      push_cast at h2
      linarith only [this, h2]
  · rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; exact fun h => hc (of_decide_eq_true h))]
    have hw : B % 2 ^ 63 < 0x4340000000000000 := by omega
    have hv53 : |v| < 2 ^ 53 := by
      have := (word_cmp fh (c := 0x4340000000000000) (by norm_num)).1 hw
      have h2 : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
      rwa [h2] at this
    have ht53 : |t| < 2 ^ 53 := by
      by_contra h
      push Not at h
      have g := onGrid_two_pow 53 (by norm_num)
      rcases le_abs'.1 h with h1 | h1
      · have h1r : (t : ℝ) ≤ -2 ^ 53 := by exact_mod_cast h1
        have g' : OnGrid (-(2 : ℝ) ^ 53) := by
          obtain ⟨m, e, e1, e2, e3⟩ := g; exact ⟨-m, e, by rw [e1]; push_cast; ring, by rwa [abs_neg], e3⟩
        have := Model.roundAt_mono fmt h1r
        rw [roundAt_of_onGrid g', ← vh] at this
        have := neg_abs_le v; linarith only [this, hv53, ‹v ≤ -2 ^ 53›]
      · have h1r : (2 : ℝ) ^ 53 ≤ t := by exact_mod_cast h1
        have := Model.roundAt_mono fmt h1r
        rw [roundAt_of_onGrid g, ← vh] at this
        have := le_abs_self v; linarith only [this, hv53, ‹2 ^ 53 ≤ v›]
    have hvt' : v = t := by rw [vh, roundAt_of_onGrid (onGrid_int t ht53)]
    obtain ⟨f0, v0⟩ := zero_w64
    refine ⟨fh, f0, by rw [v0, hvt', add_zero], by rw [v0, abs_zero]; norm_num, ?_, hvb⟩
    rw [v0, abs_zero]; positivity

end Mathri.Pow
