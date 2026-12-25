/-
Splitting a binary64 number without FMA: clearing the low `k` bits of its word, `(w >> k) << k`,
keeps the top `53 - k` bits of its significand. The high part `ah` is an integer of fewer than
`2^(53-k)` times a power of two, and `a - ah` is a binary64 value, so `RN(a - ah) = a - ah`.
Products of two high parts of at most 53 bits in all are then exact: the steps an FMA does for
`TwoProd`, here done by plain products.
-/
module

import Mathri.F64.Word
import Mathri.F64.Scale
public import Mathri.IR
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.NoFma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- The word with its low `k` bits cleared, as the IR computes it with two shifts. -/
def hiWord (a : Binary64) (k : ℕ) : ℕ :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) >>> k) <<< k).toNat

/-- The high part of `a`. -/
def hi (a : Binary64) (k : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (hiWord a k)

/-- `hi(a, k)` as a program: the word with its low `k` bits cleared. -/
def hiIR {Γ : List Mathri.IR.Ty} (a : Mathri.IR.Exp Γ .f64) (k : Nat) : Mathri.IR.Exp Γ .f64 :=
  .ofBits64 (.shl (.shr (.bits64 a) k) k)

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
/-- **The split.** For a finite `a` that is zero or normal and `26 ≤ k ≤ 31`: the high part is
finite, `M·2^e` with `|M| < 2^(53-k)` and `e ≥ -1074 + k`, the low part `a - ah` is a binary64
value of at most `2^(k-52)·|a|`, and `|ah| ≤ |a|`. -/
theorem hi_spec {a : Binary64} (ha : Fin64 a) (h0 : val a = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val a|) (k : ℕ)
    (hk : 26 ≤ k ∧ k ≤ 31) :
    Fin64 (hi a k) ∧
      (∃ M e : ℤ, val (hi a k) = M * 2 ^ e ∧ |M| < 2 ^ (53 - k) ∧ -1074 + (k : ℤ) ≤ e) ∧
      OnGrid (val a - val (hi a k)) ∧
      |val a - val (hi a k)| ≤ 2 ^ ((k : ℤ) - 52) * |val a| ∧ |val (hi a k)| ≤ |val a| := by
  have hw := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 ha
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hk64 : k < 64 := by omega
  have hk' : k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  have hW := hiWord_eq a k hk64
  rw [← hwdef] at hW
  set w' := hiWord a k with hw'def
  have hw' : w' < 2 ^ 64 := by omega
  have hb' : ExecFloat.Binary.toNatBits (hi a k) = w' := toNatBits_ofNatBits64 w' hw'
  -- the fields of the high word
  have hE' : w' / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 := by
    rw [hW]; rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hF' : w' % 2 ^ 52 = w % 2 ^ 52 - w % 2 ^ 52 % 2 ^ k := by
    rw [hW]; rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hS' : w' / 2 ^ 63 = w / 2 ^ 63 := by
    rw [hW]; rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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
    have hwa : w' = w := by rw [hW]; rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hha : hi a k = a := by
      unfold hi; rw [← hw'def, hwa, hwdef]; exact ExecFloat.Binary.ofNatBits_toNatBits a
    rw [hha, sub_self, abs_zero, hz, abs_zero, mul_zero]
    exact ⟨⟨0, 0, by simp, by positivity,
      by rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num⟩, onGrid_zero, le_rfl, le_rfl⟩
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
    refine ⟨(2 ^ 52 + f) / 2 ^ k, ?_, ?_⟩ <;>
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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
      have : g < 2 ^ 53 := by rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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

set_option maxRecDepth 10000 in
/-- The high part of `1` is `1`: its low 52 bits are zero. -/
theorem hi_one {r : Binary64} (fr : Fin64 r) (hv : val r = 1) {k : ℕ} (hk : k ≤ 52) :
    hi r k = r := by
  have hw := toNatBits_lt64 r
  have hc := word_cmp fr (c := 0x3ff0000000000000) (by norm_num)
  have h1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  rw [h1, hv, abs_one] at hc
  have hm : ExecFloat.Binary.toNatBits r % 2 ^ 63 = 0x3ff0000000000000 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits r % 2 ^ 63) 0x3ff0000000000000 with h | h | h
    · exact absurd (hc.1 h) (lt_irrefl _)
    · exact h
    · exact absurd (hc.2.2 h) (lt_irrefl _)
  have hs : ExecFloat.Binary.toNatBits r < 2 ^ 63 := by
    by_contra h
    push Not at h
    have := (sign_word fr (by omega)).2 h
    rw [hv] at this; norm_num at this
  have hb : ExecFloat.Binary.toNatBits r = 0x3ff0000000000000 := by omega
  unfold hi
  have hd : 2 ^ k ∣ 0x3ff0000000000000 :=
    (pow_dvd_pow 2 hk).trans (by norm_num : 2 ^ 52 ∣ 0x3ff0000000000000)
  rw [hiWord_eq r k (by omega), hb, Nat.mod_eq_zero_of_dvd hd, Nat.sub_zero, ← hb]
  exact ExecFloat.Binary.ofNatBits_toNatBits r

/-! ## Multiples of a power of two -/

/-- `v` is an integer multiple of `2^K`. -/
def IsMul (K : ℤ) (v : ℝ) : Prop := ∃ n : ℤ, v = n * 2 ^ K

theorem IsMul.add {K : ℤ} {a b : ℝ} (ha : IsMul K a) (hb : IsMul K b) : IsMul K (a + b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m + n, by push_cast; ring⟩

theorem IsMul.sub {K : ℤ} {a b : ℝ} (ha : IsMul K a) (hb : IsMul K b) : IsMul K (a - b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; exact ⟨m - n, by push_cast; ring⟩

theorem IsMul.mul {K L : ℤ} {a b : ℝ} (ha : IsMul K a) (hb : IsMul L b) : IsMul (K + L) (a * b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb
  exact ⟨m * n, by push_cast; rw [zpow_add₀ (by norm_num)]; ring⟩

/-- A multiple of `2^K` is a multiple of `2^L` for `L ≤ K`. -/
theorem IsMul.mono {K L : ℤ} {a : ℝ} (ha : IsMul K a) (h : L ≤ K) : IsMul L a := by
  obtain ⟨m, rfl⟩ := ha
  refine ⟨m * 2 ^ (K - L).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

theorem IsMul.one {K : ℤ} (h : K ≤ 0) : IsMul K 1 :=
  IsMul.mono ⟨1, by norm_num⟩ h

/-- A binary64 value of magnitude at least `1/2` is a multiple of `2^-53`. -/
theorem isMul_half {v : ℝ} (hv : OnGrid v) (h : 1 / 2 ≤ |v|) : IsMul (-53) v := by
  obtain ⟨n, hn⟩ := exists_int_of_le hv (-1) (by
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num⟩

/-- A nonzero multiple of `2^K` is at least `2^K`. -/
theorem IsMul.ge {K : ℤ} {a : ℝ} (ha : IsMul K a) : a = 0 ∨ 2 ^ K ≤ |a| := by
  obtain ⟨m, rfl⟩ := ha
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) K)]
    have : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) K]

set_option maxRecDepth 10000 in
/-- **Rounding keeps a multiple of `2^K`** (`K ≥ -1074`). -/
theorem round_isMul {K : ℤ} (hK : -1074 ≤ K) {x : ℝ} (hx : IsMul K x) :
    IsMul K (Model.roundAt fmt x) := by
  obtain ⟨n, rfl⟩ := hx
  by_cases hn : |n| < 2 ^ 53
  · exact ⟨n, roundAt_int_mul n K hn hK⟩
  push Not at hn
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have hB : (2 : ℝ) ^ (K + 53) = 2 ^ 53 * 2 ^ K := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hBg : OnGrid ((2 : ℝ) ^ (K + 53)) := ⟨1, K + 53, by simp, by norm_num, by omega⟩
  have hn' : (2 : ℝ) ^ 53 ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn
  have hx : (2 : ℝ) ^ (K + 53) ≤ |(n : ℝ) * 2 ^ K| := by
    rw [hB, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right hn' hp.le
  have hr : (2 : ℝ) ^ (K + 53) ≤ |Model.roundAt fmt ((n : ℝ) * 2 ^ K)| := by
    rcases le_abs'.1 hx with h | h
    · have := Model.roundAt_mono fmt h
      rw [roundAt_of_onGrid (onGrid_neg hBg)] at this
      rw [abs_of_neg (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (K + 53)])]
      linarith
    · have := Model.roundAt_mono fmt h
      rw [roundAt_of_onGrid hBg] at this
      exact this.trans (le_abs_self _)
  obtain ⟨M, e, hMe, hM, -⟩ := onGrid_roundAt ((n : ℝ) * 2 ^ K)
  have he : K < e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hc
    have hM' : |(M : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hM
    have : |Model.roundAt fmt ((n : ℝ) * 2 ^ K)| < 2 ^ (K + 53) := by
      rw [hMe, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e), hB]
      calc |(M : ℝ)| * 2 ^ e ≤ |(M : ℝ)| * 2 ^ K := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 53 * 2 ^ K := mul_lt_mul_of_pos_right hM' hp
    linarith
  rw [hMe]
  exact IsMul.mono ⟨M, rfl⟩ he.le

/-- A multiple of `2^K` below `2^(K+53)` is a binary64 value. -/
theorem onGrid_isMul {K : ℤ} (hK : -1074 ≤ K) {x B : ℝ} (hx : IsMul K x) (hb : |x| ≤ B)
    (hB : B < 2 ^ (K + 53)) : OnGrid x := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨n, K, rfl, ?_, hK⟩
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have e : (2 : ℝ) ^ (K + 53) = 2 ^ 53 * 2 ^ K := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  rw [abs_mul, abs_of_pos hp] at hb
  rw [e] at hB
  have h2 : |(n : ℝ)| < 2 ^ 53 := lt_of_mul_lt_mul_right (hb.trans_lt hB) hp.le
  rw [← Int.cast_abs] at h2; exact_mod_cast h2

/-- A split part `M·2^e` with `|M| < 2^n`, at least `2^E`, is a multiple of `2^L` for
`L + n ≤ E + 1`. -/
theorem isMul_split {v : ℝ} {M e E L : ℤ} {n : ℕ} (hv : v = M * 2 ^ e) (hM : |M| < 2 ^ n)
    (hE : (2 : ℝ) ^ E ≤ |v|) (hL : L + n ≤ E + 1) : IsMul L v := by
  refine IsMul.mono ⟨M, hv⟩ ?_
  by_contra hc
  push Not at hc
  have h1 : (2 : ℝ) ^ (e + n) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hM' : |(M : ℝ)| < 2 ^ n := by rw [← Int.cast_abs]; exact_mod_cast hM
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) e
  have : |v| < 2 ^ (e + n) :=
    calc |v| = |(M : ℝ)| * 2 ^ e := by rw [hv, abs_mul, abs_of_pos hp]
      _ < 2 ^ n * 2 ^ e := mul_lt_mul_of_pos_right hM' hp
      _ = 2 ^ (e + n) := by rw [zpow_add₀ (by norm_num), zpow_natCast]; ring
  linarith

set_option exponentiation.threshold 2000

/-- One rounding, with the absolute part bounded by `2^-200`. -/
theorem rnd200 (z : ℝ) :
    |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
  have := roundAt_err z
  rw [show u = 1 / 9007199254740992 by norm_num, show η = 2 ^ (-1075 : ℤ) from rfl] at this
  have h : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 200 := by norm_num
  linarith only [this, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The split product**, for any two factors `a`, `b` with `2^-64 ≤ |a| ≤ 4` and `|b| ≤ 2^64`,
`b` zero or at least `2^-200`: `p = hi(a, 27)·hi(b, 26)` is exact, within `2^-23·|a|·|b|` of `a·b`, and
`pe = hi(a, 27)·(b - hi(b, 26)) + (a - hi(a, 27))·b` is within `2^-73·|a|·|b| + 2^-190` of
`a·b - p`. -/
theorem nf_prod4 {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha0 : 1 / 2 ^ 64 ≤ |val a|)
    (ha1 : |val a| ≤ 4) (hb0 : val b = 0 ∨ 1 / 2 ^ 200 ≤ |val b|) (hb1 : |val b| ≤ 2 ^ 64) :
    Fin64 (hi a 27 * hi b 26) ∧ Fin64 (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) ∧
      |val a * val b - val (hi a 27 * hi b 26)| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) ∧
      |val (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) -
        (val a * val b - val (hi a 27 * hi b 26))| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have nrm : ∀ {v : ℝ}, 1 / 2 ^ 200 ≤ |v| → v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h => by
    right
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -200)).trans ?_
    rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; exact h
  obtain ⟨fah, ⟨M1, e1, hM1e, hM1, -⟩, ga, hal, hab⟩ :=
    hi_spec fa (nrm (le_trans (by norm_num) ha0)) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨fbh, ⟨M2, e2, hM2e, hM2, -⟩, gb, hbl, hbb⟩ :=
    hi_spec fb (hb0.elim Or.inl nrm) 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hal
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hbl
  generalize hi a 27 = ah at fah hM1e ga hal hab ⊢
  generalize hi b 26 = bh at fbh hM2e gb hbl hbb ⊢
  set P := |val a| * |val b| with hP
  have hA0 := abs_nonneg (val a)
  have hB0 := abs_nonneg (val b)
  have hP0 : 0 ≤ P := mul_nonneg hA0 hB0
  have hP1 : P ≤ 2 ^ 66 := by
    calc P ≤ 4 * 2 ^ 64 := mul_le_mul ha1 hb1 hB0 (by norm_num)
      _ = 2 ^ 66 := by norm_num
  -- `p = ah·bh`, exact
  have hpb : |val ah * val bh| ≤ P := by
    rw [abs_mul]; exact mul_le_mul hab hbb (abs_nonneg _) hA0
  have fp : Fin64 (ah * bh) := mul_fin fah fbh (big (by linarith only [hpb, hP1]))
  have hpv : val (ah * bh) = val ah * val bh := by
    refine mul_exact fp ?_
    rcases hb0 with hb0 | hb0
    · have : val bh = 0 := abs_nonpos_iff.1 (by rw [hb0, abs_zero] at hbb; exact hbb)
      rw [this, mul_zero]; exact onGrid_zero
    rw [mul_comm]
    refine onGrid_mul_split hM2e hM1e (by simpa using hM2) (by simpa using hM1) ?_ ?_
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -202)).trans ?_
      rw [show (2 : ℝ) ^ (-202 : ℤ) = 1 / 2 ^ 202 by norm_num]
      have : |val b| ≤ |val bh| + |val b - val bh| := by
        have := abs_add_le (val bh) (val b - val bh); rwa [add_sub_cancel] at this
      linarith only [this, hbl, hb0]
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -66)).trans ?_
      rw [show (2 : ℝ) ^ (-66 : ℤ) = 1 / 2 ^ 66 by norm_num]
      have : |val a| ≤ |val ah| + |val a - val ah| := by
        have := abs_add_le (val ah) (val a - val ah); rwa [add_sub_cancel] at this
      linarith only [this, hal, ha0]
  -- the remainders
  have fbl : Fin64 (b - bh) := sub_fin fb fbh (big (by
    have := abs_sub (val b) (val bh); linarith only [this, hbb, hb1]))
  have hblv : val (b - bh) = val b - val bh := sub_exact fbl gb
  have fal : Fin64 (a - ah) := sub_fin fa fah (big (by
    have := abs_sub (val a) (val ah); linarith only [this, hab, ha1]))
  have halv : val (a - ah) = val a - val ah := sub_exact fal ga
  -- `q1 = RN(ah·(b - bh))`, `q2 = RN((a - ah)·b)`
  have t1 : |val ah * val (b - bh)| ≤ 1 / 2 ^ 26 * P := by
    rw [hblv, abs_mul]
    calc |val ah| * |val b - val bh| ≤ |val a| * (1 / 2 ^ 26 * |val b|) :=
          mul_le_mul hab hbl (abs_nonneg _) hA0
      _ = _ := by rw [hP]; ring
  have t2 : |val (a - ah) * val b| ≤ 1 / 2 ^ 25 * P := by
    rw [halv, abs_mul]
    calc |val a - val ah| * |val b| ≤ (1 / 2 ^ 25 * |val a|) * |val b| :=
          mul_le_mul_of_nonneg_right hal hB0
      _ = _ := by rw [hP]; ring
  have fq1 : Fin64 (ah * (b - bh)) := mul_fin fah fbl (big (by linarith only [t1, hP1]))
  have eq1 := rnd200 (val ah * val (b - bh))
  rw [← mul_val fq1] at eq1
  have fq2 : Fin64 ((a - ah) * b) := mul_fin fal fb (big (by linarith only [t2, hP1]))
  have eq2 := rnd200 (val (a - ah) * val b)
  rw [← mul_val fq2] at eq2
  have bq1 : |val (ah * (b - bh))| ≤ 1 / 2 ^ 25 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (ah * (b - bh))) (val ah * val (b - bh))
    linarith only [this, eq1, t1, hP0]
  have bq2 : |val ((a - ah) * b)| ≤ 1 / 2 ^ 24 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val ((a - ah) * b)) (val (a - ah) * val b)
    linarith only [this, eq2, t2, hP0]
  have tq : |val (ah * (b - bh)) + val ((a - ah) * b)| ≤ 1 / 2 ^ 23 * P + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bq1, bq2, hP0])
  have fpe : Fin64 (ah * (b - bh) + (a - ah) * b) := add_fin fq1 fq2 (big (by
    linarith only [tq, hP1]))
  have epe := rnd200 (val (ah * (b - bh)) + val ((a - ah) * b))
  rw [← add_val fpe] at epe
  have ept : val a * val b - val (ah * bh) = val ah * val (b - bh) + val (a - ah) * val b := by
    rw [hpv, hblv, halv]; ring
  refine ⟨fp, fpe, ?_, ?_⟩
  · rw [ept]; exact (abs_add_le _ _).trans (by linarith only [t1, t2, hP0])
  · rw [ept]
    have e : val (ah * (b - bh) + (a - ah) * b) - (val ah * val (b - bh) + val (a - ah) * val b) =
        (val (ah * (b - bh) + (a - ah) * b) - (val (ah * (b - bh)) + val ((a - ah) * b))) +
          (val (ah * (b - bh)) - val ah * val (b - bh)) +
          (val ((a - ah) * b) - val (a - ah) * val b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add epe eq1)) eq2)
      |>.trans ?_
    linarith only [tq, t1, t2, hP0]

/-- `nf_prod4` for `|a| ≤ 2`. -/
theorem nf_prod2 {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha0 : 1 / 2 ^ 64 ≤ |val a|)
    (ha1 : |val a| ≤ 2) (hb0 : val b = 0 ∨ 1 / 2 ^ 200 ≤ |val b|) (hb1 : |val b| ≤ 2 ^ 64) :
    Fin64 (hi a 27 * hi b 26) ∧ Fin64 (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) ∧
      |val a * val b - val (hi a 27 * hi b 26)| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) ∧
      |val (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) -
        (val a * val b - val (hi a 27 * hi b 26))| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 :=
  nf_prod4 fa fb ha0 (ha1.trans (by norm_num)) hb0 hb1

end Mathri.NoFma
