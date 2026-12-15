/-
The shell of `powf` (`Mathri.Pow.powfG`) keeps its promises around any core: the special values
of Annex F (`powfG_ends`), and on the domain of the real power, `1` at `y = ±0` and `x = +1`, else the
core's magnitude word with the sign of `x^y` (`powfG_dom`): `-|x|^y` for `x < 0` and an odd
integer `y`, `|x|^y` otherwise (`powR_sign`).
-/
module

public import Mathri.Pow.F32.Word
import Mathri.F32.Class
public import Mathri.F64.Cvt
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat wordOf nan_of_word word_not_nan word_inf word_fin word_zero word_nonzero
  not_nan_of_fin fin_of_magword inf_of_magword zero_of_magword nan_not_fin)

set_option exponentiation.threshold 2000

/-! ## Words -/

theorem of_toRat32' {v : Binary32} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    F32.Fin32 v ∧ F32.val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩


private theorem ux_toNat (x : Binary32) : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)]

theorem sx_toNat (x : Binary32) :
    (wordOf x &&& 0x80000000#32).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 2 ^ 31 := by
  rw [BitVec.toNat_and, ux_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  have := F32.bits32_lt x
  split_ifs with h
  · have : (ExecFloat.Binary.toNatBits x).testBit 31 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : (ExecFloat.Binary.toNatBits x).testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

theorem bv32_eq_dec (w : BitVec 32) (c : ℕ) (hc : c < 2 ^ 32) :
    decide (w = BitVec.ofNat 32 c) = decide (w.toNat = c) := by
  apply decide_eq_decide.2
  constructor
  · rintro rfl; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem bit_eq_dec (p q : Bool) :
    decide ((if p then 1#32 else 0#32) = (if q then 1#32 else 0#32)) = decide (p = q) := by
  cases p <;> cases q <;> decide

theorem ofW32_ofNat (c : ℕ) (hc : c < 2 ^ 32) :
    ofW32 (BitVec.ofNat 32 c) = (ExecFloat.Binary.ofNatBits c : Binary32) := by
  show ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 c).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The sign of a finite nonzero `x`, from its word. -/
theorem neg_word {x : Binary32} (hf : F32.Fin32 x) (h : F32.val x < 0) :
    2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  by_contra hc
  have := (F32.val_word_sign x hf).1 (by omega)
  linarith

theorem pos_word {x : Binary32} (hf : F32.Fin32 x) (h : 0 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  by_contra hc
  have := (F32.val_word_sign x hf).2.1 (by omega)
  linarith

set_option maxRecDepth 8000 in
/-- `|x|` against `1`, from the word without the sign bit. -/
theorem abs_one_word {x : Binary32} (hf : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 127 * 2 ^ 23 → |F32.val x| < 1) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 127 * 2 ^ 23 → |F32.val x| = 1) ∧
      (127 * 2 ^ 23 < ExecFloat.Binary.toNatBits x % 2 ^ 31 → 1 < |F32.val x|) := by
  obtain ⟨hlo, hhi⟩ := abs_val_word hf
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with ha
  have hlt : a < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  refine ⟨hlo, fun h => ?_, fun h => ?_⟩
  · rw [hhi h.ge, h]; norm_num
  · rw [hhi h.le]
    set k := a / 2 ^ 23 - 127 with hk
    have he : ((a / 2 ^ 23 : ℕ) - 150 : ℤ) = (k : ℤ) + -23 := by omega
    rw [he, zpow_add₀ (by norm_num), zpow_natCast]
    have hM : 2 ^ 23 < (2 ^ 23 + a % 2 ^ 23) * 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero, mul_one]; omega
      · have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h0
        have := Nat.mul_le_mul (show 2 ^ 23 ≤ 2 ^ 23 + a % 2 ^ 23 by omega) this
        omega
    have hM' : (2 : ℝ) ^ 23 < ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ k := by exact_mod_cast hM
    have : (2 : ℝ) ^ (-23 : ℤ) * 2 ^ 23 = 1 := by norm_num
    have h23 : (0 : ℝ) < 2 ^ (-23 : ℤ) := by positivity
    calc (1 : ℝ) = 2 ^ (-23 : ℤ) * 2 ^ 23 := this.symm
      _ < 2 ^ (-23 : ℤ) * (((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ k) :=
          mul_lt_mul_of_pos_left hM' h23
      _ = _ := by ring

/-! ## The shell in numbers -/

section
variable (mag : BitVec 32 → Binary64 → BitVec 32)

/-- `y` (not a NaN) is finite and an odd integer. -/
def yoN (y : Binary32) : Bool :=
  if decide (ExecFloat.Binary.toNatBits y % 2147483648 < 0x7f800000) then
    yOddW (wordOf y &&& 0x7fffffff#32)
  else decide (ExecFloat.Binary.toNatBits y % 2147483648 < 0x7f800000)

/-- `powfG` with every test on the numbers `B`, `C` of the words of `x` and `y`. -/
def powfN (x y : Binary32) : Binary32 :=
  let B := ExecFloat.Binary.toNatBits x
  let C := ExecFloat.Binary.toNatBits y
  let ax := wordOf x &&& 0x7fffffff#32
  let ay := wordOf y &&& 0x7fffffff#32
  if decide (C % 2 ^ 31 < 1) then ExecFloat.Binary.ofNatBits 0x3f800000
  else if decide (B = 0x3f800000) then ExecFloat.Binary.ofNatBits 0x3f800000
  else if decide (0x7f800000 < B % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if decide (0x7f800000 < C % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else
    let yneg := decide (2147483647 < C)
    let xneg := decide (2147483647 < B)
    let fy := decide (C % 2 ^ 31 < 0x7f800000)
    let yo := yoN y
    if decide (B % 2 ^ 31 < 1) then
      (if yneg then (if yo then ExecFloat.Binary.ofNatBits (if B < 2 ^ 31 then 0x7f800000 else 0xff800000)
          else ExecFloat.Binary.ofNatBits 0x7f800000)
        else (if yo then x else ExecFloat.Binary.ofNatBits 0))
    else if decide (B % 2 ^ 31 = 0x7f800000) then
      (if (if xneg then yo else xneg) then
          (if yneg then ExecFloat.Binary.ofNatBits 0x80000000 else ExecFloat.Binary.ofNatBits 0xff800000)
        else (if yneg then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7f800000))
    else if fy then
      (if (if xneg then (if yIntW ay then false else true) else xneg) then
          ExecFloat.Binary.ofNatBits 0x7fc00000
        else ofW32 (mag ax (extF y) ||| (if (if xneg then yo else xneg) then 0x80000000#32 else 0#32)))
    else if decide (B % 2 ^ 31 = 0x3f800000) then ExecFloat.Binary.ofNatBits 0x3f800000
    else if decide (decide (B % 2 ^ 31 < 0x3f800000) = yneg) then ExecFloat.Binary.ofNatBits 0x7f800000
    else ExecFloat.Binary.ofNatBits 0

theorem sx_inf (x : Binary32) :
    ofW32 ((wordOf x &&& 0x80000000#32) ||| 0x7f800000#32) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0x7f800000 else 0xff800000) := by
  have h1 : (wordOf x &&& 0x80000000#32) =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0#32 else 0x80000000#32 := by
    apply BitVec.eq_of_toNat_eq; rw [sx_toNat]; split_ifs <;> rfl
  rw [h1]
  split_ifs <;> rfl

private theorem powfG_eq (x y : Binary32) : powfG mag x y = powfN mag x y := by
  have hB : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (F32.bits32_lt x)
  have hC : ExecFloat.Binary.toNatBits y % 4294967296 = ExecFloat.Binary.toNatBits y :=
    Nat.mod_eq_of_lt (F32.bits32_lt y)
  unfold powfG powfN
  simp only [ax_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv32_eq_dec _ _ (by norm_num : 0x3f800000 < 2 ^ 32), bv32_eq_dec _ _ (by norm_num : 0x7f800000 < 2 ^ 32),
    bit_eq_dec, sx_inf, hB, hC, yoN, yNotIntW_eq]
  simp only [ofW32_ofNat _ (by norm_num : 0x3f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0x7fc00000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0x7f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0x80000000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0xff800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0 < 2 ^ 32)]
  rfl

/-- Facts on the word of a finite nonzero `y` read by the shell. -/
private theorem y_fin_words {y : Binary32} (hf : F32.Fin32 y) (h0 : F32.val y ≠ 0) :
    ¬ ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1 ∧ ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7f800000 := by
  have := word_fin hf
  have := word_nonzero hf h0
  omega

theorem notZero_word {y : Binary32} (h : ¬ PZero ExecFloat.Binary.isFinite F32.val y) :
    ¬ ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1 := by
  intro h1; exact h (zero_of_magword (by omega))

private theorem yo_iff {y : Binary32} (hz : ¬ PZero ExecFloat.Binary.isFinite F32.val y) :
    yoN y = true ↔ (ExecFloat.Binary.isFinite y = true ∧ IsOddInt (F32.val y)) := by
  unfold yoN
  rw [show (2147483648 : ℕ) = 2 ^ 31 by norm_num]
  by_cases hfy : ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7f800000
  · have hf := fin_of_magword hfy
    have h0 : F32.val y ≠ 0 := fun h => hz ⟨hf, h⟩
    simp only [hfy, decide_true, ite_true, hf, true_and]
    exact isOddInt_val_iff hf h0 _ (ax_toNat y)
  · simp only [hfy, decide_false, Bool.false_eq_true, ite_false, false_iff, not_and]
    intro hf; exact absurd (word_fin hf) hfy

open Classical in
private theorem powfN_yinf {x y : Binary32} (hyf : ExecFloat.Binary.isFinite y = false)
    (hyn : ExecFloat.Binary.isNaN y = false) (hxf : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    powfN mag x y = if |F32.val x| = 1 then ExecFloat.Binary.ofNatBits 0x3f800000
      else if (|F32.val x| < 1 ↔ 0x80000000 ≤ ExecFloat.Binary.toNatBits y) then
        ExecFloat.Binary.ofNatBits 0x7f800000 else ExecFloat.Binary.ofNatBits 0 := by
  have hY := word_inf hyf hyn
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  obtain ⟨hlo, heq, hhi⟩ := abs_one_word hxf
  have hC := F32.bits32_lt y
  have hz' : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1 := by omega
  have hYn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 := by omega
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
  have hfy : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7f800000 := by omega
  have hyneg : (2147483647 < ExecFloat.Binary.toNatBits y) ↔ 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by
    omega
  simp only [powfN, hz', hYn, hXn, hX0, hXi, hfy, decide_false, Bool.false_eq_true, ite_false]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 1065353216 with hl | he | hg
  · have h1 := hlo hl
    have hne : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := by omega
    have hne' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
    rw [ite_eq_right (show ¬ |F32.val x| = 1 by linarith)]
    simp only [hne, hne', hl, decide_false, decide_true, Bool.false_eq_true, ite_false, h1, true_iff]
    by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
    · simp [hy, hyneg.1 hy]
    · simp [hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
  · have h1 := heq he
    rw [ite_eq_left h1]
    simp only [show ExecFloat.Binary.toNatBits x % 2 ^ 31 = 1065353216 from he, decide_true, ite_true]
    split_ifs <;> rfl
  · have h1 := hhi hg
    have hne : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := by omega
    have hne' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
    have hl : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by omega
    rw [ite_eq_right (show ¬ |F32.val x| = 1 by linarith)]
    simp only [hne, hne', hl, decide_false, Bool.false_eq_true, ite_false,
      show ¬ |F32.val x| < 1 by linarith, false_iff]
    by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
    · simp [hy, hyneg.1 hy]
    · simp [hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]

/-- **The special values of `powf`**, around any core. -/
theorem powfG_ends : PowEnds32 (powfG mag) := by
  unfold PowEnds32 PowEnds
  simp only [powfG_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `y = ±0`
    rintro x y ⟨hf, h0⟩
    have := word_zero hf h0
    simp only [powfN]
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    rfl
  · -- `x = +1`
    intro y
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 0x3f800000 := by
      decide
    simp only [powfN, h1, decide_true, ite_true]
    split_ifs <;> rfl
  · -- NaN
    intro x y hn hz h1
    have hz' := notZero_word hz
    have h1' : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := h1
    simp only [powfN, hz', h1', decide_false, Bool.false_eq_true, ite_false]
    rcases hn with hn | hn
    · have : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        by_contra hc
        rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
        · exact nan_not_fin hn (fin_of_magword h)
        · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn
      simp only [this, decide_true, ite_true]; decide
    · have : 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        by_contra hc
        rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
        · exact nan_not_fin hn (fin_of_magword h)
        · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn
      simp only [this, decide_true, ite_true]
      split_ifs <;> decide
  · -- `x = ±0`
    rintro x y ⟨hxf, hx0⟩ hyn hz
    have hX := word_zero hxf hx0
    have hz' := notZero_word hz
    have hY := word_not_nan hyn
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := by
      have := F32.bits32_lt x; omega
    have hY' : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 := by omega
    have hyo := yo_iff hz
    simp only [powfN, hz', hx1, hX, hY', decide_false, Bool.false_eq_true, ite_false,
      show ¬ 0x7f800000 < 0 by norm_num, show 0 < 1 by norm_num, decide_true, ite_true]
    unfold PSg PNeg
    simp only [pw32]
    have hB := F32.bits32_lt x
    have hC := F32.bits32_lt y
    by_cases hyo' : ExecFloat.Binary.isFinite y = true ∧ IsOddInt (F32.val y)
    · rw [ite_eq_left hyo', hyo.2 hyo']
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 <;>
        by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
      · simp [hy, show ExecFloat.Binary.toNatBits x < 2147483648 by omega,
          show 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ (0x80000000 ≤ ExecFloat.Binary.toNatBits x) by omega]
      · simp [hy, show ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hy, show ¬ ExecFloat.Binary.toNatBits x < 2147483648 by omega,
          show 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega,
          show (0x80000000 ≤ ExecFloat.Binary.toNatBits x) by omega]
      · simp [hy, show ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega]
    · rw [ite_eq_right hyo', show yoN y = false by simpa using fun h => hyo' (hyo.1 h)]
      by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
      · simp [hy, show 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hy, show ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y by omega]
  · -- `y = ±∞`
    rintro x y ⟨hyf, hyn⟩ hxf hx0
    convert powfN_yinf mag hyf hyn hxf hx0 using 3 <;> simp only [pw32]; rfl
  · -- `x = ±∞`
    rintro x y ⟨hxf, hxn⟩ hyn hz
    have hX := word_inf hxf hxn
    have hz' := notZero_word hz
    have hY := word_not_nan hyn
    have hB := F32.bits32_lt x
    have hC := F32.bits32_lt y
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := by omega
    have hYn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 := by omega
    have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
    have hyo := yo_iff hz
    simp only [powfN, hz', hx1, hYn, hX, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true]
    unfold PNeg
    simp only [pw32, Nat.reduceAdd]
    by_cases hs : 2147483647 < ExecFloat.Binary.toNatBits x
    · have hs' : 2147483648 ≤ ExecFloat.Binary.toNatBits x := by omega
      by_cases hyo' : ExecFloat.Binary.isFinite y = true ∧ IsOddInt (F32.val y)
      · rw [hyo.2 hyo']
        by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
        · simp [hs, hs', hyo', hy, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
        · simp [hs, hs', hyo', hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
      · rw [show yoN y = false by simpa using fun h => hyo' (hyo.1 h)]
        have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.isFinite y = true ∧
            IsOddInt (F32.val y)) := fun h => hyo' h.2
        by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
        · simp [hs, this, hy, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
        · simp [hs, this, hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
    · have : ¬ (2147483648 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.isFinite y = true ∧
          IsOddInt (F32.val y)) := fun h => hs (by omega)
      by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
      · simp [hs, this, hy, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hs, this, hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
  · -- finite `x < 0`, finite non-integer `y`
    intro x y hxf hx0 hyf hyi
    have hy0 : F32.val y ≠ 0 := fun h => hyi ⟨0, by rw [h]; simp⟩
    obtain ⟨hz', hYn, hfy⟩ := y_fin_words hyf hy0
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne
    have hs := neg_word hxf hx0
    have hB := F32.bits32_lt x
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3f800000 := by omega
    have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
    have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
    have hint : yIntW (wordOf y &&& 0x7fffffff#32) = false := by
      have := isInt_val_iff hyf hy0 _ (ax_toNat y)
      cases h : yIntW (wordOf y &&& 0x7fffffff#32)
      · rfl
      · exact absurd (this.1 h) hyi
    simp only [powfN, hz', hx1, hYn, hXn, hX0, hXi, hfy, hint, decide_false, decide_true,
      Bool.false_eq_true, ite_false, ite_true, show 2147483647 < ExecFloat.Binary.toNatBits x by omega]
    decide

end

/-! ## The domain of the real power -/

open Classical in
/-- The sign of `x^y` on its domain: `-|x|^y` for `x < 0` and an odd integer `y`. -/
theorem powR_sign {x y : ℝ} (hx : x ≠ 0) (hd : 0 < x ∨ IsInt y) :
    powR x y = (if x < 0 ∧ IsOddInt y then -1 else 1) * |x| ^ y := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · obtain ⟨n, rfl⟩ := hd.resolve_left (not_lt.2 hn.le)
    obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = -a := ⟨-x, by linarith, by ring⟩
    rw [powR_int, Real.rpow_intCast, abs_neg, abs_of_pos ha]
    rcases Int.even_or_odd n with he | ho
    · have : ¬ IsOddInt (n : ℝ) := by
        rintro ⟨k, hk⟩
        have : n = 2 * k + 1 := by exact_mod_cast hk
        obtain ⟨j, hj⟩ := he; omega
      rw [ite_eq_right (fun h => this h.2), one_mul, he.neg_zpow]
    · have : IsOddInt (n : ℝ) := by
        obtain ⟨k, hk⟩ := ho; exact ⟨k, by rw [hk]; push_cast; ring⟩
      rw [ite_eq_left ⟨hn, this⟩, ho.neg_zpow]
      ring
  · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hp.le)), one_mul, abs_of_pos hp]; rfl

/-- The word of `|x|`. -/
theorem ofW32_ax (x : Binary32) : ofW32 (wordOf x &&& 0x7fffffff#32) = ExecFloat.Binary.abs x := by
  show ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat = _
  rw [ax_toNat, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]

/-- `|y| ≤ 2^128` for a finite binary32. -/
theorem abs_le_128 {y : Binary32} (hf : F32.Fin32 y) : |F32.val y| ≤ 2 ^ (128 : ℤ) := by
  have := Model.abs_toReal_le_posMaxFinite_of_isFinite (ExecFloat.Binary.toModel y) hf
  have hp := F32.posMax_eq
  have : |F32.val y| ≤ 16777215 * 2 ^ (104 : ℤ) := by rw [← hp]; exact this
  refine this.trans ?_
  norm_num

section
variable (mag : BitVec 32 → Binary64 → BitVec 32)

open Classical in
/-- **The shell on the domain, around two cores**: for a property `Q` of two results and a real
value, that holds of `1` and the cores' words, and passes to the negation, `Q` holds of the two
`powf`. -/
theorem powfG_dom2 (mag₁ mag₂ : BitVec 32 → Binary64 → BitVec 32) (Q : Binary32 → Binary32 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 31 → m₂.toNat < 2 ^ 31 → Q (ofW32 m₁) (ofW32 m₂) r →
      Q (ofW32 (m₁ ||| 0x80000000#32)) (ofW32 (m₂ ||| 0x80000000#32)) (-r))
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 → (mag₁ ax (extF y)).toNat < 2 ^ 31 ∧ (mag₂ ax (extF y)).toNat < 2 ^ 31 ∧
        Q (ofW32 (mag₁ ax (extF y))) (ofW32 (mag₂ ax (extF y))) (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowDom32 x y) :
    Q (powfG mag₁ x y) (powfG mag₂ x y) (powR (F32.val x) (F32.val y)) := by
  obtain ⟨hxf, hyf, hx0, hdom⟩ := hd
  rw [powfG_eq mag₁, powfG_eq mag₂]
  by_cases hy0 : F32.val y = 0
  · have := word_zero hyf hy0
    simp only [powfN]
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega),
      ite_eq_left (by simp only [decide_eq_true_eq]; omega), hy0, powR, Real.rpow_zero]
    exact hQ1
  obtain ⟨hz', hYn, hfy⟩ := y_fin_words hyf hy0
  by_cases hx1 : ExecFloat.Binary.toNatBits x = 0x3f800000
  · have hv : F32.val x = 1 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hx1]
      exact (of_toRat32' (q := 1) (by decide +kernel)).2.trans (by norm_num)
    simp only [powfN, hz', hx1, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
    rw [hv, powR, Real.one_rpow]
    exact hQ1
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hB := F32.bits32_lt x
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
  have hyo : yoN y = true ↔ IsOddInt (F32.val y) := by
    rw [yo_iff (fun h => hy0 h.2)]; exact ⟨fun h => h.2, fun h => ⟨hyf, h⟩⟩
  have hint := isInt_val_iff hyf hy0 _ (ax_toNat y)
  -- the core's arguments
  have hax := ofW32_ax x
  have haf : F32.Fin32 (ofW32 (wordOf x &&& 0x7fffffff#32)) := by rw [hax]; exact F32.abs_fin hxf
  have hav : F32.val (ofW32 (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
    rw [hax]; exact F32.val_abs hxf
  obtain ⟨hm₁, hm₂, hQ⟩ := hmag (wordOf x &&& 0x7fffffff#32) y haf (by rw [hav]; exact abs_pos.2 hx0) hyf hy0
  rw [hav] at hQ
  rw [powR_sign hx0 hdom]
  simp only [powfN, hz', hx1, hXn, hYn, hX0, hXi, hfy, decide_false, decide_true, Bool.false_eq_true,
    ite_false, ite_true]
  by_cases hs : 2147483647 < ExecFloat.Binary.toNatBits x
  · have hxn : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hxf).2.1 (by omega)) hx0
    have hi : yIntW (wordOf y &&& 0x7fffffff#32) = true :=
      hint.2 ((hdom.resolve_left (not_lt.2 hxn.le)))
    simp only [hs, decide_true, ite_true, hi, Bool.false_eq_true, ite_false]
    by_cases ho : IsOddInt (F32.val y)
    · rw [show (if F32.val x < 0 ∧ IsOddInt (F32.val y) then (-1 : ℝ) else 1) = -1 from
        ite_eq_left_iff.2 (fun h => absurd ⟨hxn, ho⟩ h), neg_one_mul]
      simp only [hyo.2 ho, ite_true]
      exact hQneg _ _ _ hm₁ hm₂ hQ
    · rw [show (if F32.val x < 0 ∧ IsOddInt (F32.val y) then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.2 ho), one_mul]
      rw [show yoN y = false by simpa using fun h => ho (hyo.1 h)]
      simp only [Bool.false_eq_true, ite_false, BitVec.or_zero]
      exact hQ
  · have hxp : ¬ F32.val x < 0 := fun h => hs (by have := neg_word hxf h; omega)
    simp only [hs, decide_false, Bool.false_eq_true, ite_false, BitVec.or_zero,
      ite_eq_right (fun h : F32.val x < 0 ∧ IsOddInt (F32.val y) => hxp h.1), one_mul]
    exact hQ


open Classical in
/-- **The shell on the domain**: for a property `Q` of a result and a real value, that holds of
`1` and the core's words, and passes to the negation, `Q` holds of `powf`. -/
theorem powfG_dom (Q : Binary32 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 31 → Q (ofW32 m) r → Q (ofW32 (m ||| 0x80000000#32)) (-r))
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 →
        (mag ax (extF y)).toNat < 2 ^ 31 ∧ Q (ofW32 (mag ax (extF y))) (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowDom32 x y) : Q (powfG mag x y) (powR (F32.val x) (F32.val y)) :=
  powfG_dom2 mag mag (fun z _ r => Q z r) hQ1 (fun m₁ _ r h1 _ h => hQneg m₁ r h1 h)
    (fun ax y a b c d => ⟨(hmag ax y a b c d).1, (hmag ax y a b c d).1, (hmag ax y a b c d).2⟩) hd
end

end Mathri.Pow
