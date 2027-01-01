/-
The words of `csqrt_pe2`: the test for arguments that need no scaling (`midE`), the factor of the squares,
made of the roundings of `1 + 2^-60` and `1 - 2^-60` (`kwF`), and the scales of the others, powers of two by
the exponent of the larger argument (`scale_ok`).
-/
module

public import Mathri.Complex.Sqrt.F64.PE2.Bias
public import Mathri.Complex.Word
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Complex.Sqrt.F64.PE2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

set_option exponentiation.threshold 2000

/-! ## The range without scaling -/

/-- The word of `|a|` less that of `2^-64`: below `w` for `|a|` in `[2^-64, 2^64)`. -/
def offF (m : BitVec 64) : BitVec 64 := m - 0x3bf0000000000000#64

/-- The word of `|x|`. -/
def magF (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

theorem magF_toNat (x : Binary64) : (magF x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  F64.word64_abs_toNat x

def maxF (p q : BitVec 64) : BitVec 64 := if decide (p.toNat < q.toNat) = true then q else p

theorem maxF_toNat (p q : BitVec 64) : (maxF p q).toNat = max p.toNat q.toNat := by
  unfold maxF
  simp only [decide_eq_true_iff]
  split_ifs <;> omega

private theorem off_iff (m : BitVec 64) {n : ℕ} (h : m.toNat = n % 2 ^ 63) :
    (offF m).toNat < 0x0800000000000000 ↔
      0x3bf0000000000000 ≤ n % 2 ^ 63 ∧ n % 2 ^ 63 < 0x43f0000000000000 := by
  have e1 : (0x3bf0000000000000#64).toNat = 0x3bf0000000000000 := rfl
  unfold offF
  rw [BitVec.toNat_sub, h, e1]
  have : n % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  omega

private theorem range_val {x : Binary64}
    (h : 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x43f0000000000000) :
    Fin64 x ∧ (2 : ℝ) ^ (-64 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (64 : ℤ) := by
  have hf : Fin64 x := (F64.fin_iff_word64 x).2 (by omega)
  have hv := F64.val_word hf (by omega)
  have a : |val x| = F64.wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (F64.wordAbs_pos _)]
    split_ifs <;> simp
  obtain ⟨b1, b2⟩ := F64.wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  refine ⟨hf, ?_, ?_⟩
  · rw [a]
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) b1
    omega
  · rw [a]
    refine b2.le.trans (zpow_le_zpow_right₀ (by norm_num) ?_)
    omega

theorem mid_spec {x y : Binary64}
    (h : (maxF (offF (magF x)) (offF (magF y))).toNat < 0x0800000000000000) :
    (Fin64 x ∧ (2 : ℝ) ^ (-64 : ℤ) ≤ |val x| ∧ |val x| ≤ 2 ^ (64 : ℤ)) ∧
      (Fin64 y ∧ (2 : ℝ) ^ (-64 : ℤ) ≤ |val y| ∧ |val y| ≤ 2 ^ (64 : ℤ)) := by
  rw [maxF_toNat, max_lt_iff] at h
  exact ⟨range_val ((off_iff _ (magF_toNat x)).1 h.1), range_val ((off_iff _ (magF_toNat y)).1 h.2)⟩

/-! ## Words near powers of two -/

private theorem word_val {n k r : ℕ} (hn : n = k * 2 ^ 52 + r) (h0 : 0 < k) (h1 : k < 2047)
    (hr : r < 2 ^ 52) : Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = (4503599627370496 + r) * 2 ^ ((k : ℤ) - 1075) := by
  have lt : n < 2 ^ 63 := by omega
  have tb := F64.toNatBits_ofNatBits64 n (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) := by
    unfold Fin64; rw [F64.fin_iff_word64, tb]; omega
  refine ⟨f, ?_⟩
  rw [F64.val_word f (by rw [tb]; omega), tb, ite_eq_left lt, one_mul, Nat.mod_eq_of_lt lt]
  unfold F64.wordAbs
  rw [show n % 2 ^ 52 = r by omega, show n / 2 ^ 52 = k by omega]
  push_cast; rfl

/-- The word of `2^(k - 1023)`. -/
theorem pow_word {w : BitVec 64} {k : ℕ} {e : ℤ} (hw : w.toNat = k * 2 ^ 52) (h0 : 0 < k)
    (h1 : k < 2047) (he : e = k - 1023) :
    Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = 2 ^ e := by
  obtain ⟨f, v⟩ := word_val (r := 0) (hw.trans (Nat.add_zero _).symm) h0 h1 (by norm_num)
  refine ⟨f, v.trans ?_⟩
  rw [he, Nat.cast_zero, add_zero, show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- The word `w` of `2^i` with a part of `m`: that of `k·2^i`. -/
def Biased (m : Mode) (w : BitVec 64) (i : ℤ) : Prop :=
  ∃ lo hi k, BiasOk m lo hi k ∧ Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = k * 2 ^ i

/-- The word of 2 with the factor of the squares, of `tiny = 2^-60`. -/
def kwF (m : Mode) (tiny : Binary64) : BitVec 64 :=
  let up := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) tiny m))
  let dn := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) tiny m))
  0xff50000000000000#64 - up * 7#64 - dn <<< 2

theorem kwF_eq {m : Mode} (hm : m.InC) :
    (m = .nearest ∧ kwF m (ExecFloat.Binary.ofNatBits 0x3c30000000000000) = 0x4000000000000000#64) ∨
    ((m = .down ∨ m = .towardZero) ∧
      kwF m (ExecFloat.Binary.ofNatBits 0x3c30000000000000) = 0x4000000000000004#64) ∨
    (m = .up ∧ kwF m (ExecFloat.Binary.ofNatBits 0x3c30000000000000) = 0x3ffffffffffffff9#64) := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, by decide +kernel⟩
  · exact .inr (.inl ⟨.inl rfl, by decide +kernel⟩)
  · exact .inr (.inr ⟨rfl, by decide +kernel⟩)
  · exact .inr (.inl ⟨.inr rfl, by decide +kernel⟩)

/-- The same difference from the word of `2^(k - 1023)`. -/
theorem biased {m : Mode} (hm : m.InC) {w : BitVec 64} {k : ℕ} {i : ℤ} (hw : w.toNat = k * 2 ^ 52)
    (h0 : 1 < k) (h1 : k < 2047) (hi : i = k - 1023) :
    Biased m (kwF m (ExecFloat.Binary.ofNatBits 0x3c30000000000000) + (w - 0x4000000000000000#64)) i := by
  have e : ∀ j : ℕ, (2 : ℝ) ^ (((k : ℕ) : ℤ) - 1075 - j) * 2 ^ (52 + j) = 2 ^ i := fun j => by
    rw [hi, ← zpow_natCast (2 : ℝ) (52 + j), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have tn : ∀ a b : BitVec 64, (a + (w - b)).toNat =
      (a.toNat + (2 ^ 64 - b.toNat + w.toNat) % 2 ^ 64) % 2 ^ 64 := fun a b => by
    rw [BitVec.toNat_add, BitVec.toNat_sub]
  have t0 : (0x4000000000000000#64).toNat = 0x4000000000000000 := rfl
  rcases kwF_eq hm with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ <;> rw [hk]
  · obtain ⟨f, v⟩ := word_val (n := (0x4000000000000000#64 + (w - 0x4000000000000000#64)).toNat)
      (k := k) (r := 0) (by rw [tn, hw, t0]; omega) (by omega) h1 (by norm_num)
    refine ⟨_, _, _, .inl ⟨h, rfl, rfl, rfl⟩, f, v.trans ?_⟩
    rw [← e 0]; push_cast; ring_nf
  · obtain ⟨f, v⟩ := word_val (n := (0x4000000000000004#64 + (w - 0x4000000000000000#64)).toNat)
      (k := k) (r := 4) (by
        rw [tn, hw, t0, show (0x4000000000000004#64).toNat = 0x4000000000000004 from rfl]; omega)
      (by omega) h1 (by norm_num)
    refine ⟨_, _, _, .inr (.inl ⟨h, rfl, rfl, rfl⟩), f, v.trans ?_⟩
    rw [← e 0]; push_cast; ring_nf
  · obtain ⟨f, v⟩ := word_val (n := (0x3ffffffffffffff9#64 + (w - 0x4000000000000000#64)).toNat)
      (k := k - 1) (r := 2 ^ 52 - 7) (by
        rw [tn, hw, t0, show (0x3ffffffffffffff9#64).toNat = 0x3ffffffffffffff9 from rfl]; omega)
      (by omega) (by omega) (by norm_num)
    refine ⟨_, _, _, .inr (.inr ⟨h, rfl, rfl, rfl⟩), f, v.trans ?_⟩
    rw [← e 1, show (((k - 1 : ℕ) : ℤ) - 1075) = (k : ℤ) - 1075 - (1 : ℕ) by omega]
    norm_num; ring_nf

/-! ## The scales -/

/-- The words of `c`, `d` and `g` for the larger word `hi`. -/
def cwF (hi : BitVec 64) : BitVec 64 := 0x7fe0000000000000#64 - (hi >>> 58) <<< 58
def dwF (hi : BitVec 64) : BitVec 64 := (hi >>> 58) <<< 57 + 0x1ff0000000000000#64
def gwF (hi : BitVec 64) : BitVec 64 := 0x5fe0000000000000#64 - (hi >>> 58) <<< 57

/-- The scales, by the top bits `j` of the exponent. -/
theorem scale_words {hi : BitVec 64} {j : ℕ} (h : hi.toNat / 2 ^ 58 = j) (hj : j < 32) :
    (cwF hi).toNat = (2046 - 64 * j) * 2 ^ 52 ∧ (dwF hi).toNat = (511 + 32 * j) * 2 ^ 52 ∧
      (gwF hi).toNat = (1534 - 32 * j) * 2 ^ 52 := by
  have hq : hi >>> 58 = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat]
    omega
  unfold cwF dwF gwF
  rw [hq]
  clear hq h
  interval_cases j <;> decide +kernel

private theorem wordAbs_pow (k : ℕ) : F64.wordAbs (k * 2 ^ 52) = 2 ^ ((k : ℤ) - 1023) := by
  unfold F64.wordAbs
  rw [Nat.mul_mod_left, Nat.add_zero, Nat.mul_div_cancel _ (by positivity)]
  push_cast
  rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- What the top bits of the word say of a value. -/
theorem word_bounds {x : Binary64} (hx : Fin64 x) (j : ℕ) :
    ((magF x).toNat < (j + 1) * 2 ^ 58 → |val x| ≤ 2 ^ (64 * (j : ℤ) - 959)) ∧
      (0 < j → j * 2 ^ 58 ≤ (magF x).toNat → (2 : ℝ) ^ (64 * (j : ℤ) - 1023) ≤ |val x|) ∧
      (0 < (magF x).toNat → (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x|) := by
  rw [magF_toNat]
  refine ⟨fun h => ?_, fun h0 h => ?_, fun h => ?_⟩
  · have h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 64 * (j + 1) * 2 ^ 52 :=
      h.trans_eq (by ring)
    have := (F64.word_cmp hx (c := 64 * (j + 1) * 2 ^ 52) (by omega)).1 h'
    rw [wordAbs_pow] at this
    refine this.le.trans (le_of_eq ?_); congr 1; push_cast; ring
  · have h' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 64 * j * 2 ^ 52 :=
      not_lt.2 (le_of_eq_of_le (by ring) h)
    have := F64.word_ge hx (c := 64 * j * 2 ^ 52) (by omega) h'
    rw [wordAbs_pow] at this
    refine le_trans (le_of_eq ?_) this; congr 1
  · obtain ⟨M, e, hv, -, he⟩ := F64.onGrid_val hx
    have M0 : M ≠ 0 := by
      rintro rfl
      have : val x = 0 := by rw [hv]; simp
      have := F64.word_zero hx this
      omega
    rw [hv, abs_mul, abs_of_pos (F64.two_zpow_pos e), ← Int.cast_abs]
    refine (zpow_le_zpow_right₀ (by norm_num) he).trans
      (le_mul_of_one_le_left (F64.two_zpow_pos e).le ?_)
    exact_mod_cast Int.one_le_abs M0

end Mathri.Complex.Sqrt.F64.PE2
