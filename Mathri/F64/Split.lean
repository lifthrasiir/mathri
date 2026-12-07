/-
Splitting a binary64 number without FMA: clearing the low `k` bits of its word, `(w >> k) << k`,
keeps the top `53 - k` bits of its significand. The high part `ah` is an integer of fewer than
`2^(53-k)` times a power of two, and `a - ah` is a binary64 value, so `RN(a - ah) = a - ah`.
Products of two high parts of at most 53 bits in all are then exact: the steps an FMA does for
`TwoProd`, here done by plain products.
-/
import Mathri.Sin.F64.CR.AccOut
import Mathri.Sin.F64.Word

namespace Mathri.NoFma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- The word with its low `k` bits cleared, as the IR computes it with two shifts. -/
def hiWord (a : Binary64) (k : ℕ) : ℕ :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> k) <<< k).toNat

/-- The high part of `a`. -/
def hi (a : Binary64) (k : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (hiWord a k)

theorem hiWord_eq (a : Binary64) (k : ℕ) (_hk : k < 64) :
    hiWord a k = ExecFloat.Binary.toNatBits a - ExecFloat.Binary.toNatBits a % 2 ^ k := by
  have hw := toNatBits_lt64 a
  unfold hiWord
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 := Nat.div_add_mod (ExecFloat.Binary.toNatBits a) (2 ^ k)
  have h2 : ExecFloat.Binary.toNatBits a / 2 ^ k * 2 ^ k < 2 ^ 64 := by
    have := Nat.div_mul_le_self (ExecFloat.Binary.toNatBits a) (2 ^ k); omega
  rw [Nat.mod_eq_of_lt h2]
  have : ExecFloat.Binary.toNatBits a / 2 ^ k * 2 ^ k = 2 ^ k * (ExecFloat.Binary.toNatBits a / 2 ^ k) :=
    Nat.mul_comm _ _
  omega

set_option maxRecDepth 10000 in
/-- **The split.** For a finite `a` that is zero or normal and `k ∈ {26, 27}`: the high part is
finite, `M·2^e` with `|M| < 2^(53-k)` and `e ≥ -1074 + k`, the low part `a - ah` is a binary64
value of at most `2^(k-52)·|a|`, and `|ah| ≤ |a|`. -/
theorem hi_spec {a : Binary64} (ha : Fin64 a) (h0 : val a = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val a|) (k : ℕ)
    (hk : k = 26 ∨ k = 27) :
    Fin64 (hi a k) ∧
      (∃ M e : ℤ, val (hi a k) = M * 2 ^ e ∧ |M| < 2 ^ (53 - k) ∧ -1074 + (k : ℤ) ≤ e) ∧
      OnGrid (val a - val (hi a k)) ∧
      |val a - val (hi a k)| ≤ 2 ^ ((k : ℤ) - 52) * |val a| ∧ |val (hi a k)| ≤ |val a| := by
  have hw := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 ha
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hk64 : k < 64 := by omega
  have hW := hiWord_eq a k hk64
  rw [← hwdef] at hW
  set w' := hiWord a k with hw'def
  have hw' : w' < 2 ^ 64 := by omega
  have hb' : ExecFloat.Binary.toNatBits (hi a k) = w' := toNatBits_ofNatBits64 w' hw'
  -- the fields of the high word
  have hE' : w' / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 := by
    rw [hW]; rcases hk with rfl | rfl <;> omega
  have hF' : w' % 2 ^ 52 = w % 2 ^ 52 - w % 2 ^ 52 % 2 ^ k := by
    rw [hW]; rcases hk with rfl | rfl <;> omega
  have hS' : w' / 2 ^ 63 = w / 2 ^ 63 := by
    rw [hW]; rcases hk with rfl | rfl <;> omega
  have hfin : Fin64 (hi a k) := fin_ofNatBits w' hw' (by rw [hE']; exact hfw)
  refine ⟨hfin, ?_⟩
  by_cases hE0 : w / 2 ^ 52 % 2048 = 0
  · -- zero: the word is `±0`, and so is its high part
    have hz : val a = 0 := by
      rcases h0 with h | h
      · exact h
      · exfalso
        have h' := abs_lt_of_word ha (T := 1) le_rfl (by rw [← hwdef]; omega)
        have := h.trans_lt h'
        norm_num at this
    -- a zero word has no fraction bits: otherwise it is subnormal and not zero
    have hF0 : w % 2 ^ 52 = 0 := by
      by_contra hF
      obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel a = m := ⟨_, rfl⟩
      have hb : w = m.bits.toNat := by rw [hwdef, ← hm]; rfl
      obtain ⟨-, hE, hFf⟩ := fields_of_word m
      rw [← hb] at hE hFf
      have hv : val a = m.toReal := by rw [← hm]; rfl
      have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
      have h2047 : fmt.expAllOnesNat = 2047 := by decide
      have hfm : m.isFinite = true := by rw [← hm]; exact ha
      rw [Model.toReal_eq, Model.toDyadic?, ite_eq_left fmt_ieee, Model.ieeeToDyadic?] at hv
      have hc : (Model.IEEE.isNaN m || Model.IEEE.isInfinite m) = false := by
        simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, hE, hE0]; simp
      rw [hc] at hv
      simp only [Bool.false_eq_true, ite_false, hE, hE0, hms, beq_self_eq_true, ite_true] at hv
      have hfz : (m.fracField == 0) = false := by rw [hFf]; simpa using hF
      rw [hfz] at hv
      simp only [Bool.false_eq_true, ite_false] at hv
      rw [Model.Dyadic.toReal_mk] at hv
      rw [hz] at hv
      have : (m.fracField : ℝ) ≠ 0 := by rw [hFf]; exact_mod_cast hF
      have h2 : (bpow binaryRadix (-1074) : ℝ) ≠ 0 := by
        simp only [bpow, binaryRadix, Radix.toReal]; positivity
      have hs : (if m.signBit = true then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
      exact absurd hv.symm (mul_ne_zero (mul_ne_zero hs this) h2)
    have hwa : w' = w := by rw [hW]; rcases hk with rfl | rfl <;> omega
    have hha : hi a k = a := by
      unfold hi; rw [← hw'def, hwa, hwdef]; exact ExecFloat.Binary.ofNatBits_toNatBits a
    rw [hha, sub_self, abs_zero, hz, abs_zero, mul_zero]
    exact ⟨⟨0, 0, by simp, by positivity, by rcases hk with rfl | rfl <;> norm_num⟩, onGrid_zero,
      le_rfl, le_rfl⟩
  -- normal
  have hv := val_of_word a ha hE0
  have hv' := val_of_word (hi a k) hfin (by rw [hb', hE']; exact hE0)
  rw [hb', hE', hF', hS'] at hv'
  rw [← hwdef] at hv
  set E := w / 2 ^ 52 % 2048
  set f := w % 2 ^ 52 with hfdef
  have hf : f < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  set g := f % 2 ^ k with hgdef
  have hg : g < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hgf : g ≤ f := Nat.mod_le _ _
  set σ : ℝ := if w / 2 ^ 63 = 1 then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set P : ℝ := (2 : ℝ) ^ ((E : ℤ) - 1075) with hP
  have hP0 : 0 < P := two_zpow_pos _
  -- the low part
  have hlow : val a - val (hi a k) = σ * (g : ℝ) * P := by
    rw [hv, hv']
    have : ((2 ^ 52 + (f - g) : ℕ) : ℝ) = ((2 ^ 52 + f : ℕ) : ℝ) - g := by
      rw [Nat.cast_add, Nat.cast_sub hgf, Nat.cast_add]; ring
    rw [this]; ring
  -- `2^52 + f - g` is a multiple of `2^k`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 ^ 52 + (f - g) = M * 2 ^ k ∧ M < 2 ^ (53 - k) := by
    refine ⟨(2 ^ 52 + f) / 2 ^ k, ?_, ?_⟩ <;> rcases hk with rfl | rfl <;> omega
  refine ⟨⟨(if w / 2 ^ 63 = 1 then -1 else 1) * (M : ℤ), (E : ℤ) - 1075 + k, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hv', hM.1, hσ, hP]
    push_cast
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    split_ifs <;> ring
  · have : |(if w / 2 ^ 63 = 1 then (-1 : ℤ) else 1) * (M : ℤ)| = M := by
      split_ifs <;> simp
    rw [this]; exact_mod_cast hM.2
  · have : 1 ≤ E := Nat.one_le_iff_ne_zero.2 hE0
    omega
  · rw [hlow]
    refine ⟨(if w / 2 ^ 63 = 1 then -1 else 1) * (g : ℤ), (E : ℤ) - 1075, ?_, ?_, ?_⟩
    · rw [hσ]; push_cast; split_ifs <;> ring
    · have : |(if w / 2 ^ 63 = 1 then (-1 : ℤ) else 1) * (g : ℤ)| = g := by split_ifs <;> simp
      rw [this]
      have : g < 2 ^ 53 := by rcases hk with rfl | rfl <;> omega
      exact_mod_cast this
    · have : 1 ≤ E := Nat.one_le_iff_ne_zero.2 hE0
      omega
  · rw [hlow, hv, abs_mul, abs_mul, abs_mul, abs_mul, hσ1, abs_of_pos hP0, Nat.abs_cast, Nat.abs_cast]
    have hg' : (g : ℝ) ≤ 2 ^ ((k : ℤ) - 52) * ((2 ^ 52 + f : ℕ) : ℝ) := by
      have h1 : (g : ℝ) ≤ 2 ^ k := by exact_mod_cast hg.le
      have h2 : (2 : ℝ) ^ ((k : ℤ) - 52) * 2 ^ 52 = 2 ^ k := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have h3 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + f : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
      calc (g : ℝ) ≤ 2 ^ k := h1
        _ = 2 ^ ((k : ℤ) - 52) * 2 ^ 52 := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 1 * (g : ℝ) * P ≤ 1 * (2 ^ ((k : ℤ) - 52) * ((2 ^ 52 + f : ℕ) : ℝ)) * P := by gcongr
      _ = _ := by ring
  · rw [hv, hv', abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hP0, Nat.abs_cast, Nat.abs_cast]
    have hs : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    rw [hs]
    gcongr
    omega

set_option maxRecDepth 10000 in
/-- A product of two split parts is exact: `M1·2^e1` and `M2·2^e2` with `|M1| < 2^27`,
`|M2| < 2^26`, neither below `2^-500`. -/
theorem onGrid_mul_split {x y : ℝ} {M1 e1 M2 e2 : ℤ} (hx : x = M1 * 2 ^ e1) (hy : y = M2 * 2 ^ e2)
    (hM1 : |M1| < 2 ^ 27) (hM2 : |M2| < 2 ^ 26) (hx0 : 2 ^ (-500 : ℤ) ≤ |x|)
    (hy0 : 2 ^ (-500 : ℤ) ≤ |y|) : OnGrid (x * y) := by
  have bound : ∀ (z : ℝ) (M e : ℤ) (n : ℕ), z = M * 2 ^ e → |M| < 2 ^ n → n ≤ 27 →
      2 ^ (-500 : ℤ) ≤ |z| → -528 ≤ e := by
    intro z M e n hz hM hn hz0
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-528 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM' : |(M : ℝ)| < 2 ^ 27 := by
      have : |M| < 2 ^ 27 := hM.trans_le (pow_le_pow_right₀ (by norm_num) hn)
      rw [← Int.cast_abs]; exact_mod_cast this
    have h2 : |z| ≤ |(M : ℝ)| * 2 ^ (-528 : ℤ) := by
      rw [hz, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : |(M : ℝ)| * 2 ^ (-528 : ℤ) < 2 ^ 27 * 2 ^ (-528 : ℤ) :=
      mul_lt_mul_of_pos_right hM' (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
    have h4 : (2 : ℝ) ^ 27 * 2 ^ (-528 : ℤ) < 2 ^ (-500 : ℤ) := by
      rw [show (2 : ℝ) ^ 27 = 2 ^ (27 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have he1 := bound x M1 e1 27 hx hM1 le_rfl hx0
  have he2 := bound y M2 e2 26 hy hM2 (by norm_num) hy0
  refine ⟨M1 * M2, e1 + e2, ?_, ?_, by omega⟩
  · rw [hx, hy, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]
    have := mul_lt_mul'' hM1 hM2 (abs_nonneg _) (abs_nonneg _)
    norm_num at this ⊢; omega

end Mathri.NoFma
