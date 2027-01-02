/-
Words of the huge exponents of the binary64 powers and of the sign of `x^n`: `|y| ≥ 2^64` puts `x^y` past the range
(`huge_facts`), on the side `farUpIR` tells (`farUpIR_evalM`); the word `x & (n << 63)` is the sign of `x^n`
(`sw_eq`, `zpow_sign`); and `|x|` as a word (`axV`).
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Wide
public import Mathri.Pow.F64.AnyMode.NoFma.Ends
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2200

/-- The magnitude word of `x`. -/
abbrev mag (x : Binary64) : ℕ := ExecFloat.Binary.toNatBits x % 2 ^ 63

theorem w64n (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- What `hugeG` tests. -/
private theorem huge_words {any : Bool} {x y : Binary64}
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    (0 < (if any then mag x else ExecFloat.Binary.toNatBits x) ∧
      (if any then mag x else ExecFloat.Binary.toNatBits x) < 0x7ff0000000000000) ∧
    mag x ≠ 0x3ff0000000000000 ∧ 0x43f0000000000000 ≤ mag y ∧ mag y < 0x7ff0000000000000 := by
  obtain ⟨h12, h3⟩ := Mathri.Pow.F64.Fs.or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := Mathri.Pow.F64.Fs.or_zero h12
  have h3 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) -
      0x43f0000000000000#64).toNat < (0x3c00000000000000#64).toNat := Mathri.Pow.F64.Fs.ite_zero h3
  have ne : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 ≠
      0x3ff0000000000000#64 := fun e => by
    have h2 : (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
        0x3ff0000000000000#64) then 1#64 else 0#64) = 0#64 := h2
    rw [ite_eq_left (decide_eq_true e)] at h2
    exact absurd h2 (by decide)
  have ne' : mag x ≠ 0x3ff0000000000000 := fun e => ne (BitVec.eq_of_toNat_eq (by
    rw [word64_abs_toNat]; exact e))
  have my : mag y < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x43f0000000000000#64).toNat = 0x43f0000000000000 from rfl,
    show (0x3c00000000000000#64).toNat = 0x3c00000000000000 from rfl] at h3
  refine ⟨?_, ne', by simp only [mag] at *; omega, by simp only [mag] at *; omega⟩
  cases any
  · have h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h1
    rw [BitVec.toNat_sub, w64n, show (1#64).toNat = 1 from rfl,
      show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
    have := toNatBits_lt64 x
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h1
    rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
      show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
    have : mag x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    simp only [ite_true, mag] at *
    omega

/-- `|log2 |x||` of a double other than `±1` is at least `2^-53`. -/
theorem logb_far {x : Binary64} (fx : Fin64 x) (x0 : val x ≠ 0) :
    (0x3ff0000000000000 < mag x → 1 / 2 ^ 53 ≤ Real.logb 2 |val x|) ∧
      (mag x < 0x3ff0000000000000 → Real.logb 2 |val x| ≤ -(1 / 2 ^ 53)) := by
  have a : |val x| = wordVal (mag x) := abs_val_word fx
  have p : 0 < |val x| := abs_pos.2 x0
  have l2 := Mathri.Real.log2_lt
  have l0 := Mathri.Real.log2_gt
  have l20 : 0 < Real.log 2 := by linarith only [l0]
  constructor
  · intro h
    have v : (1 : ℝ) + 1 / 2 ^ 52 ≤ |val x| := by
      rw [a]
      refine le_trans (le_of_eq ?_) (wordVal_le (show 0x3ff0000000000001 ≤ mag x by omega))
      unfold wordVal wordAbs
      norm_num
    have m : (1 : ℝ) / 2 ^ 53 ≤ Real.log |val x| := by
      have q : (0 : ℝ) < 1 + 1 / 2 ^ 52 := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos q
      refine le_trans ?_ (h1.trans (Real.log_le_log q v))
      norm_num
    rw [Real.logb, le_div_iff₀ l20]
    refine le_trans ?_ m
    have : 1 / 2 ^ 53 * Real.log 2 ≤ 1 / 2 ^ 53 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    linarith only [this]
  · intro h
    have v : |val x| ≤ 1 - 1 / 2 ^ 53 := by
      rw [a]
      refine le_trans (wordVal_le (show mag x ≤ 0x3fefffffffffffff by omega)) (le_of_eq ?_)
      unfold wordVal wordAbs
      norm_num
    have m : Real.log |val x| ≤ -(1 / 2 ^ 53) := by
      have h1 := Real.log_le_sub_one_of_pos p
      linarith only [h1, v]
    rw [Real.logb, div_le_iff₀ l20]
    refine m.trans ?_
    have : 1 / 2 ^ 53 * Real.log 2 ≤ 1 / 2 ^ 53 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    linarith only [this]

/-- **The huge exponents**: `x^y` is `2^X`, `X = y·log2 |x|`, past `±2048` on the side of `|x| > 1 ↔ y > 0`. -/
theorem huge_facts {any : Bool} {x y : Binary64}
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ (∃ k : ℤ, val y = ((k + k : ℤ) : ℝ)) ∧ val y ≠ 0 ∧
      mag x ≠ 0x3ff0000000000000 ∧ (any = false → 0 < val x) ∧
      ∃ X : ℝ, powR (val x) (val y) = (2 : ℝ) ^ X ∧
        ((0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) → 2048 ≤ X) ∧
        (¬ (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) → X ≤ -2048) := by
  obtain ⟨⟨x1, x2⟩, x3, y1, y2⟩ := huge_words h
  have mx : 0 < mag x ∧ mag x < 0x7ff0000000000000 := by
    cases any
    · simp only [Bool.false_eq_true, ite_false] at x1 x2
      simp only [mag]; omega
    · simp only [ite_true] at x1 x2
      exact ⟨x1, x2⟩
  have nx := toNatBits_lt64 x
  have ny := toNatBits_lt64 y
  have fx : Fin64 x := (fin_iff_word64 x).2 (by simp only [mag] at mx; omega)
  have fy : Fin64 y := (fin_iff_word64 y).2 (by simp only [mag] at y2; omega)
  have x0 : val x ≠ 0 := (val_word_sign x fx).2.2.1 (by simp only [mag] at mx; omega)
  have pos : any = false → 0 < val x := fun ha => by
    rw [ha] at x1 x2
    simp only [Bool.false_eq_true, ite_false] at x1 x2
    exact lt_of_le_of_ne ((val_word_sign x fx).1 (by omega)) x0.symm
  -- `|y| = a word past `2^64`: an even integer
  have ay : |val y| = wordVal (mag y) := abs_val_word fy
  have Y : (2 : ℝ) ^ 64 ≤ |val y| := by
    rw [ay]
    refine le_trans (le_of_eq ?_) (wordVal_le y1)
    unfold wordVal wordAbs
    norm_num
  have even : ∃ k : ℤ, val y = ((k + k : ℤ) : ℝ) := by
    have e : |val y| = ((2 ^ 52 + mag y % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((mag y / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [ay, wordVal, ite_eq_right (by omega), wordAbs]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ((mag y / 2 ^ 52 : ℕ) : ℤ) - 1075 = (t : ℤ) + 1 := by
      refine ⟨(((mag y / 2 ^ 52 : ℕ) : ℤ) - 1076).toNat, ?_⟩
      have : 1087 ≤ mag y / 2 ^ 52 := by omega
      omega
    rw [ht, zpow_add_one₀ (by norm_num), zpow_natCast] at e
    generalize 2 ^ 52 + mag y % 2 ^ 52 = M at e
    obtain ⟨n, hn⟩ : ∃ n : ℤ, |val y| = ((n + n : ℤ) : ℝ) :=
      ⟨(M : ℤ) * 2 ^ t, by rw [e]; push_cast; ring⟩
    rcases abs_cases (val y) with ⟨c, -⟩ | ⟨c, -⟩
    · exact ⟨n, by rw [← c, hn]⟩
    · refine ⟨-n, ?_⟩
      have : val y = -|val y| := by linarith only [c]
      rw [this, hn]; push_cast; ring
  obtain ⟨k, hk⟩ := even
  have P : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 |val x|) := by
    have q : 0 < |val x| := abs_pos.2 x0
    have e1 : powR (val x) (val y) = |val x| ^ (val y) := by
      unfold powR
      rw [hk, Real.rpow_intCast, Real.rpow_intCast]
      exact ((Even.add_self k).zpow_abs (val x)).symm
    rw [e1, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) q]
  have yne : val y ≠ 0 := fun e => by
    rw [e, abs_zero] at Y; norm_num at Y
  have L := logb_far fx x0
  have big : ∀ {a b : ℝ}, 2 ^ 64 ≤ a → 1 / 2 ^ 53 ≤ b → 2048 ≤ a * b := fun ha hb => by
    refine le_trans (by norm_num) (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))
  have s := val_word_sign y fy
  refine ⟨fx, x0, fy, ⟨k, hk⟩, yne, x3, pos, _, P, ?_, ?_⟩
  · intro c
    by_cases c1 : 0x3ff0000000000000 < mag x
    · have yp : |val y| = val y := abs_of_nonneg (s.1 (c.1 c1))
      exact big (yp ▸ Y) (L.1 c1)
    · have c2 : ¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 := fun h => c1 (c.2 h)
      have yn : |val y| = -val y := abs_of_nonpos (s.2.1 (not_lt.1 c2))
      have c1' : mag x < 0x3ff0000000000000 := by simp only [mag] at x3 c1 ⊢; omega
      have := big (yn ▸ Y) (show 1 / 2 ^ 53 ≤ -Real.logb 2 |val x| by linarith only [L.2 c1'])
      linarith only [this]
  · intro c
    by_cases c1 : 0x3ff0000000000000 < mag x
    · have c2 : ¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 := fun h => c ⟨fun _ => h, fun _ => c1⟩
      have yn : |val y| = -val y := abs_of_nonpos (s.2.1 (not_lt.1 c2))
      have := big (yn ▸ Y) (L.1 c1)
      linarith only [this]
    · have c2 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
        by_contra h
        exact c ⟨fun h' => absurd h' c1, fun h' => absurd h' h⟩
      have yp : |val y| = val y := abs_of_nonneg (s.1 c2)
      have c1' : mag x < 0x3ff0000000000000 := by simp only [mag] at x3 c1 ⊢; omega
      have := big (yp ▸ Y) (show 1 / 2 ^ 53 ≤ -Real.logb 2 |val x| by linarith only [L.2 c1'])
      linarith only [this]

/-- The top bit of `(1 - a) ^ b`, on words. -/
theorem farUp_word {a : BitVec 64} (b : BitVec 64) (ha : a.toNat < 2 ^ 63) :
    (0x7fffffffffffffff#64).toNat < ((0x3ff0000000000000#64 - a) ^^^ b).toNat ↔
      (0x3ff0000000000000 < a.toNat ↔ b.toNat < 2 ^ 63) := by
  have top (w : BitVec 64) : (0x7fffffffffffffff#64).toNat < w.toNat ↔ w.msb = true := by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    omega
  have xor (a b : Bool) : (a ^^ b) = true ↔ (a = true ↔ b = false) := by
    cases a <;> cases b <;> decide
  rw [top, BitVec.msb_xor, xor, BitVec.msb_eq_decide, BitVec.msb_eq_decide,
    BitVec.toNat_sub, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- The side of a far result: `|x| > 1` exactly when `y ≥ 0`. -/
theorem farUpIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farUpIR.evalM m pool (.cons y (.cons x .nil)) = true ↔
      (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 ↔
        ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
  simp only [farUpIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [farUp_word _ (by rw [word64_abs_toNat]; exact Nat.mod_lt _ (by norm_num)), word64_abs_toNat, w64n]

/-- `x^n` is negative: the sign of `x` and an odd `n`. -/
def negN (x : Binary64) (n : BitVec 64) : Bool := (word64 x).msb && n.getLsbD 0

theorem sw_and (x : Binary64) (n : BitVec 64) :
    (word64 x &&& (n <<< 63)) &&& wSgn = if negN x n then wSgn else 0#64 := by
  have e : ∀ a b : BitVec 64, (a &&& (b <<< 63)) &&& wSgn = if a.msb && b.getLsbD 0 then wSgn else 0#64 := by
    intro a b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have s : wSgn.getLsbD i = decide (i = 63) := by
      unfold wSgn
      rw [show (0x8000000000000000#64) = BitVec.twoPow 64 63 from rfl, BitVec.getLsbD_twoPow]
      by_cases h : i = 63
      · subst h; rfl
      · simp [h, Ne.symm h]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, s]
    by_cases h : i = 63
    · subst h
      rw [BitVec.msb_eq_getLsbD_last]
      cases ha : a.getLsbD 63 <;> cases hb : b.getLsbD 0 <;> simp [s]
    · rw [decide_eq_false h, Bool.and_false]
      split
      · rw [s, decide_eq_false h]
      · rw [BitVec.getLsbD_zero]
  exact e _ _

/-- The word `x & (n << 63)` is the sign of `x^n`. -/
theorem sw_eq (x : Binary64) (n : BitVec 64) :
    word64 x &&& (n <<< 63) = if negN x n then wSgn else 0#64 := by
  have t : (n <<< 63) &&& wSgn = n <<< 63 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have s : wSgn.getLsbD i = decide (i = 63) := by
      unfold wSgn
      rw [show (0x8000000000000000#64) = BitVec.twoPow 64 63 from rfl, BitVec.getLsbD_twoPow]
      simp [eq_comm]
    rw [BitVec.getLsbD_and, s, BitVec.getLsbD_shiftLeft]
    by_cases c : i = 63
    · simp [c]
    · have : i < 63 := by omega
      simp [this, c]
  rw [← sw_and, BitVec.and_assoc, t]

/-- `x^n` from `|x|^n`. -/
theorem zpow_sign {x : Binary64} (fx : Fin64 x) (_ : val x ≠ 0) (n : BitVec 64) :
    val x ^ n.toInt = sg (negN x n) (|val x| ^ n.toInt) := by
  have W := val_word_sign x fx
  have w : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have m : (word64 x).msb = decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) := by
    rw [BitVec.msb_eq_decide, w]
  have o : n.getLsbD 0 = true ↔ Odd n.toInt := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq, Int.odd_iff, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  unfold negN
  rw [m]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [decide_eq_false (not_le.2 h), Bool.false_and, abs_of_nonneg (W.1 h)]
    rfl
  have le : val x ≤ 0 := W.2.1 (not_lt.1 h)
  rw [decide_eq_true (not_lt.1 h), Bool.true_and, abs_of_nonpos le]
  cases hb : n.getLsbD 0
  · have e : Even n.toInt := Int.not_odd_iff_even.1 fun c => by rw [o.2 c] at hb; cases hb
    simp only [sg, Bool.false_eq_true, ite_false, e.neg_zpow]
  · simp only [sg, ite_true, (o.1 hb).neg_zpow, neg_neg]

/-- `|x|`. -/
def axV (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (word64 x &&& wMag).toNat

theorem axV_eq (x : Binary64) : axV x = ExecFloat.Binary.abs x := by
  unfold axV
  rw [abs_eq_word, word64, wMag, word64_abs_toNat]

theorem word_axV (x : Binary64) : word64 (axV x) = word64 x &&& wMag := by
  rw [axV_eq]
  apply BitVec.eq_of_toNat_eq
  rw [word64, word64, wMag, word64_abs_toNat, BitVec.toNat_ofNat, toNatBits_abs64, Nat.mod_eq_of_lt]
  omega

end Mathri.Pow.F64.AnyMode.NoFma
