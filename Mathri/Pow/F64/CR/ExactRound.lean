/-
What the exact path of the correctly rounded binary64 `pow` rounds, and from what words:

* `pd_tie`: a binary64 midpoint `(2P + 1)·2^(K-1)` rounds to the even neighbour;
* `px_round`: the word `eb·2^52 + P + (P mod 2)` holds `RN64((2P + 1)·2^(eb-1075))`, past the
  overflow threshold too;
* `px_word`: a finite binary64 is `±M·2^(E-1075)`, with `M`, `E` read from its word as the exact
  path reads them.
-/
module

public import Mathri.Pow.F64.CR.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **A midpoint rounds to the even neighbour**: `(2P + 1)·2^(K-1)` rounds to `P·2^K` or
`(P + 1)·2^K`, the one with an even multiplier, in the normal binades or at the subnormal grid. -/
private theorem pd_tie {P0 : ℕ} {K : ℤ} (hP : P0 < 2 ^ 53) (hK : -1074 ≤ K) (hn : 2 ^ 52 ≤ P0 ∨ K = -1074) :
    Model.roundAt fmt ((2 * P0 + 1) * (2 ^ K / 2)) =
      ((if P0 % 2 = 1 then P0 + 1 else P0 : ℕ) : ℝ) * 2 ^ K := by
  have hd := Model.roundAt_dyadic_grid fmt (FloatLib.Numerics.Dyadic.mk false (2 * P0 + 1) (K - 1))
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at hd
  have hfw : (fmt.fracWidth : ℤ) = 52 := by decide
  have hms : fmt.minSubnormalExponent = -1074 := by decide
  rw [hfw, hms] at hd
  have hb : Formats.Flocq.bpow FloatLib.Numerics.binaryRadix = fun t : ℤ => (2 : ℝ) ^ t := by
    funext t; simp [Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix, FloatLib.Numerics.Radix.toReal]
  rw [hb] at hd
  simp only at hd
  have hN0 : 2 * P0 + 1 ≠ 0 := by omega
  have hL : (2 * P0 + 1).log2 < 54 := (Nat.log2_lt hN0).2 (by omega)
  have ht : max (((2 * P0 + 1).log2 : ℤ) + (K - 1) - 52) (-1074) = K := by
    rcases hn with hn | hn
    · have hL1 : 53 ≤ (2 * P0 + 1).log2 := (Nat.le_log2 hN0).2 (by omega)
      have : (2 * P0 + 1).log2 = 53 := by omega
      rw [this]; omega
    · subst hn; omega
  rw [ht] at hd
  have e : (2 : ℝ) ^ (K - 1) = 2 ^ K / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  rw [← e, show (2 * (P0 : ℝ) + 1) = ((2 * P0 + 1 : ℕ) : ℝ) by push_cast; ring, hd]
  unfold Model.roundMantissaAtExponentEven
  rw [ite_eq_left (show K - 1 ≤ K by omega),
    show (K - (K - 1)).toNat = 1 by omega, FloatLib.Numerics.roundShiftRightEven_one]
  congr 2
  have h2 : (2 * P0 + 1) / 2 = P0 := by omega
  by_cases hp : P0 % 2 = 1
  · simp only [show (2 * P0 + 1) % 4 = 3 by omega, hp, h2, ite_true]
  · simp only [show ¬ (2 * P0 + 1) % 4 = 3 by omega, hp, h2, ite_false]

set_option maxRecDepth 100000 in
/-- **The word of a midpoint**: `eb·2^52 + P + (P mod 2)` holds `RN64((2P + 1)·2^(eb-1075))`. -/
theorem px_round {P eb : ℕ} (hP : P < 2 ^ 53) (heb : eb ≤ 2045) (hn : 2 ^ 52 ≤ P ∨ eb = 0) :
    RN64 (ExecFloat.Binary.ofNatBits (eb * 2 ^ 52 + (P + P % 2)))
      ((2 * P + 1) * (2 : ℝ) ^ ((eb : ℤ) - 1075)) := by
  set K : ℤ := (eb : ℤ) - 1074 with hK
  have hKv : (2 : ℝ) ^ ((eb : ℤ) - 1075) = 2 ^ K / 2 := by
    rw [hK, show (eb : ℤ) - 1074 = ((eb : ℤ) - 1075) + 1 by ring, zpow_add₀ (by norm_num)]; ring
  have hpe : (if P % 2 = 1 then P + 1 else P) = P + P % 2 := by split_ifs <;> omega
  have ht := pd_tie (K := K) hP (by omega) (by rcases hn with h | h; exact Or.inl h; right; omega)
  rw [hpe] at ht
  rw [hKv]
  have hr0 : (0 : ℝ) ≤ (2 * P + 1) * (2 ^ K / 2) := by positivity
  by_cases hov : eb = 2045 ∧ P = 2 ^ 53 - 1
  · -- `(2^54 - 1)·2^970 = ovf64`: `+∞`
    obtain ⟨h1, h2⟩ := hov
    have hw : eb * 2 ^ 52 + (P + P % 2) = 0x7ff0000000000000 := by subst h1 h2; norm_num
    rw [hw]
    refine rn64_inf (le_of_eq ?_)
    rw [ovf64_def, hK, h1, h2]; norm_num
  have hlt : (2 * P + 1) * (2 ^ K / 2) < ovf64 := by
    have hK' : K ≤ 971 := by omega
    have h2K : (2 : ℝ) ^ K ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hK'
    have hPr : (P : ℝ) ≤ 2 ^ 53 - 1 := by
      have : (P : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show P + 1 ≤ 2 ^ 53 by omega)
      linarith only [this]
    rcases lt_or_eq_of_le hK' with hK2 | hK2
    · have h2K' : (2 : ℝ) ^ K ≤ 2 ^ (970 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [ovf64_def]
      have : (2 * (P : ℝ) + 1) * (2 ^ K / 2) ≤ (2 * (2 ^ 53 - 1) + 1) * (2 ^ (970 : ℤ) / 2) := by
        gcongr
      refine lt_of_le_of_lt this ?_
      norm_num
    · have hP' : P < 2 ^ 53 - 1 := by
        have : eb = 2045 := by omega
        by_contra h; exact hov ⟨this, by omega⟩
      have hPr' : (P : ℝ) ≤ 2 ^ 53 - 2 := by
        have : (P : ℝ) + 2 ≤ 2 ^ 53 := by exact_mod_cast (show P + 2 ≤ 2 ^ 53 by omega)
        linarith only [this]
      rw [ovf64_def, hK2]
      have : (2 * (P : ℝ) + 1) * (2 ^ (971 : ℤ) / 2) ≤ (2 * (2 ^ 53 - 2) + 1) * (2 ^ (971 : ℤ) / 2) := by
        gcongr
      refine lt_of_le_of_lt this ?_
      norm_num
  -- the finite word
  have hPe : P + P % 2 ≤ 2 ^ 53 := by omega
  rcases Nat.lt_or_ge eb 2045 with heb' | heb'
  · obtain ⟨hf, hv⟩ := Mathri.F64.val_ofNatBits_grid false eb (P + P % 2) hPe (by omega)
      (by rcases hn with h | h; right; omega; left; exact h)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at hf hv
    refine rn64_fin hr0 hlt hf ?_
    rw [hv, ht, hK]
  · -- `eb = 2045`, `P < 2^53 - 1`: the significand stays below `2^53`
    have h1 : eb = 2045 := by omega
    have hP' : P + P % 2 < 2 ^ 53 := by
      have : P < 2 ^ 53 - 1 := by by_contra h; exact hov ⟨h1, by omega⟩
      omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal false 2046 (P + P % 2 - 2 ^ 52) (by norm_num) (by norm_num)
      (by omega)
    have hw : (if false = true then 2 ^ 63 else 0) + 2046 * 2 ^ 52 + (P + P % 2 - 2 ^ 52) =
        eb * 2 ^ 52 + (P + P % 2) := by
      simp only [Bool.false_eq_true, ite_false]; rcases hn with h | h <;> omega
    rw [hw] at hf hv
    refine rn64_fin hr0 hlt hf ?_
    have hP52' : 2 ^ 52 ≤ P := by rcases hn with h | h; exact h; omega
    have hP52 : 2 ^ 52 + (P + P % 2 - 2 ^ 52) = P + P % 2 :=
      Nat.add_sub_cancel' (le_trans hP52' (Nat.le_add_right _ _))
    rw [hv, ht, hK, h1, hP52]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    norm_num

end Mathri.Pow
