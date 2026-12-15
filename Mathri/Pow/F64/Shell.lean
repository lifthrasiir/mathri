/-
The shell of `pow` (`Mathri.Pow.powG`) keeps its promises around any core: the special values
of Annex F (`powG_endsD`), and on the domain of the real power, `1` at `y = ±0` and `x = +1`, else the
core's magnitude word with the sign of `x^y` (`powG_domD`): `-|x|^y` for `x < 0` and an odd
integer `y`, `|x|^y` otherwise (`powR_sign`).
-/
module

public import Mathri.Pow.F64.Word
import Mathri.Pow.F32.Shell
import Mathri.F64.Class
public import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

theorem of_toRat64' {v : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin64 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩


theorem ux_toNatD (x : Binary64) : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

theorem ax_toNatD (x : Binary64) :
    (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, ux_toNatD]

theorem sx_toNatD (x : Binary64) :
    (word64 x &&& 0x8000000000000000#64).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0 else 2 ^ 63 := by
  rw [BitVec.toNat_and, ux_toNatD, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow]
  have := toNatBits_lt64 x
  split_ifs with h
  · have : (ExecFloat.Binary.toNatBits x).testBit 63 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : (ExecFloat.Binary.toNatBits x).testBit 63 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

theorem bv64_eq_dec (w : BitVec 64) (c : ℕ) (hc : c < 2 ^ 64) :
    decide (w = BitVec.ofNat 64 c) = decide (w.toNat = c) := by
  apply decide_eq_decide.2
  constructor
  · rintro rfl; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem bit_eq_decD (p q : Bool) :
    decide ((if p then 1#64 else 0#64) = (if q then 1#64 else 0#64)) = decide (p = q) := by
  cases p <;> cases q <;> decide

theorem ofW64_ofNat (c : ℕ) (hc : c < 2 ^ 64) :
    ofW64 (BitVec.ofNat 64 c) = (ExecFloat.Binary.ofNatBits c : Binary64) := by
  show ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 c).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The sign of a finite nonzero `x`, from its word. -/
theorem neg_wordD {x : Binary64} (hf : Fin64 x) (h : val x < 0) :
    2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
  by_contra hc
  have := (val_word_sign x hf).1 (by omega)
  linarith

theorem pos_wordD {x : Binary64} (hf : Fin64 x) (h : 0 < val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
  by_contra hc
  have := (val_word_sign x hf).2.1 (by omega)
  linarith

set_option maxRecDepth 8000 in
/-- `|x|` against `1`, from the word without the sign bit. -/
theorem abs_one_wordD {x : Binary64} (hf : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 → |val x| < 1) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 1023 * 2 ^ 52 → |val x| = 1) ∧
      (1023 * 2 ^ 52 < ExecFloat.Binary.toNatBits x % 2 ^ 63 → 1 < |val x|) := by
  obtain ⟨hlo, hhi⟩ := abs_val_wordD hf
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 63 with ha
  have hlt : a < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  refine ⟨hlo, fun h => ?_, fun h => ?_⟩
  · rw [hhi h.ge, h]; norm_num
  · rw [hhi h.le]
    set k := a / 2 ^ 52 - 1023 with hk
    have he : ((a / 2 ^ 52 : ℕ) - 1075 : ℤ) = (k : ℤ) + -52 := by omega
    rw [he, zpow_add₀ (by norm_num), zpow_natCast]
    have hM : 2 ^ 52 < (2 ^ 52 + a % 2 ^ 52) * 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero, mul_one]; omega
      · have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h0
        have := Nat.mul_le_mul (show 2 ^ 52 ≤ 2 ^ 52 + a % 2 ^ 52 by omega) this
        omega
    have hM' : (2 : ℝ) ^ 52 < ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) * 2 ^ k := by exact_mod_cast hM
    have : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by norm_num
    have h23 : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
    calc (1 : ℝ) = 2 ^ (-52 : ℤ) * 2 ^ 52 := this.symm
      _ < 2 ^ (-52 : ℤ) * (((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) * 2 ^ k) :=
          mul_lt_mul_of_pos_left hM' h23
      _ = _ := by ring

/-! ## The shell in numbers -/

section
variable (mag : BitVec 64 → Binary64 → BitVec 64)

/-- `y` (not a NaN) is finite and an odd integer. -/
def yoND (y : Binary64) : Bool :=
  if decide (ExecFloat.Binary.toNatBits y % 9223372036854775808 < 0x7ff0000000000000) then
    yOddD (word64 y &&& 0x7fffffffffffffff#64)
  else decide (ExecFloat.Binary.toNatBits y % 9223372036854775808 < 0x7ff0000000000000)

/-- `powG` with every test on the numbers `B`, `C` of the words of `x` and `y`. -/
def powND (x y : Binary64) : Binary64 :=
  let B := ExecFloat.Binary.toNatBits x
  let C := ExecFloat.Binary.toNatBits y
  let ax := word64 x &&& 0x7fffffffffffffff#64
  let ay := word64 y &&& 0x7fffffffffffffff#64
  if decide (C % 2 ^ 63 < 1) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else if decide (B = 0x3ff0000000000000) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else if decide (0x7ff0000000000000 < B % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if decide (0x7ff0000000000000 < C % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else
    let yneg := decide (9223372036854775807 < C)
    let xneg := decide (9223372036854775807 < B)
    let fy := decide (C % 2 ^ 63 < 0x7ff0000000000000)
    let yo := yoND y
    if decide (B % 2 ^ 63 < 1) then
      (if yneg then (if yo then ExecFloat.Binary.ofNatBits (if B < 2 ^ 63 then 0x7ff0000000000000 else 0xfff0000000000000)
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
        else (if yo then x else ExecFloat.Binary.ofNatBits 0))
    else if decide (B % 2 ^ 63 = 0x7ff0000000000000) then
      (if (if xneg then yo else xneg) then
          (if yneg then ExecFloat.Binary.ofNatBits 0x8000000000000000 else ExecFloat.Binary.ofNatBits 0xfff0000000000000)
        else (if yneg then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7ff0000000000000))
    else if fy then
      (if (if xneg then (if yIntD ay then false else true) else xneg) then
          ExecFloat.Binary.ofNatBits 0x7ff8000000000000
        else ofW64 (mag ax y ||| (if (if xneg then yo else xneg) then 0x8000000000000000#64 else 0#64)))
    else if decide (B % 2 ^ 63 = 0x3ff0000000000000) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
    else if decide (decide (B % 2 ^ 63 < 0x3ff0000000000000) = yneg) then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0

theorem sx_infD (x : Binary64) :
    ofW64 ((word64 x &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x7ff0000000000000 else 0xfff0000000000000) := by
  have h1 : (word64 x &&& 0x8000000000000000#64) =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    apply BitVec.eq_of_toNat_eq; rw [sx_toNatD]; split_ifs <;> rfl
  rw [h1]
  split_ifs <;> rfl

private theorem powG_eqD (x y : Binary64) : powG mag x y = powND mag x y := by
  have hB : ExecFloat.Binary.toNatBits x % 18446744073709551616 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have hC : ExecFloat.Binary.toNatBits y % 18446744073709551616 = ExecFloat.Binary.toNatBits y :=
    Nat.mod_eq_of_lt (toNatBits_lt64 y)
  unfold powG powND
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64),
    bit_eq_decD, sx_infD, hB, hC, yoND, yNotIntD_eq]
  simp only [ofW64_ofNat _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0x7ff8000000000000 < 2 ^ 64),
    ofW64_ofNat _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0x8000000000000000 < 2 ^ 64),
    ofW64_ofNat _ (by norm_num : 0xfff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0 < 2 ^ 64)]
  rfl

/-- Facts on the word of a finite nonzero `y` read by the shell. -/
theorem y_fin_wordsD {y : Binary64} (hf : Fin64 y) (h0 : val y ≠ 0) :
    ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 ∧ ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := by
  have := word_fin hf
  have := word_nonzero hf h0
  omega

theorem notZero_wordD {y : Binary64} (h : ¬ PZero ExecFloat.Binary.isFinite val y) :
    ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 := by
  intro h1; exact h (zero_of_magword (by omega))

private theorem yo_iffD {y : Binary64} (hz : ¬ PZero ExecFloat.Binary.isFinite val y) :
    yoND y = true ↔ (ExecFloat.Binary.isFinite y = true ∧ IsOddInt (val y)) := by
  unfold yoND
  rw [show (9223372036854775808 : ℕ) = 2 ^ 63 by norm_num]
  by_cases hfy : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000
  · have hf := fin_of_magword hfy
    have h0 : val y ≠ 0 := fun h => hz ⟨hf, h⟩
    simp only [hfy, decide_true, ite_true, hf, true_and]
    exact isOddInt_valD_iff hf h0 _ (ax_toNatD y)
  · simp only [hfy, decide_false, Bool.false_eq_true, ite_false, false_iff, not_and]
    intro hf; exact absurd (word_fin hf) hfy

open Classical in
private theorem powN_yinfD {x y : Binary64} (hyf : ExecFloat.Binary.isFinite y = false)
    (hyn : ExecFloat.Binary.isNaN y = false) (hxf : Fin64 x) (hx0 : val x ≠ 0) :
    powND mag x y = if |val x| = 1 then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else if (|val x| < 1 ↔ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y) then
        ExecFloat.Binary.ofNatBits 0x7ff0000000000000 else ExecFloat.Binary.ofNatBits 0 := by
  have hY := word_inf hyf hyn
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  obtain ⟨hlo, heq, hhi⟩ := abs_one_wordD hxf
  have hC := toNatBits_lt64 y
  have hz' : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 := by omega
  have hYn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  have hfy : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have hyneg : (9223372036854775807 < ExecFloat.Binary.toNatBits y) ↔ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y := by
    omega
  simp only [powND, hz', hYn, hXn, hX0, hXi, hfy, decide_false, Bool.false_eq_true, ite_false]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 4607182418800017408 with hl | he | hg
  · have h1 := hlo hl
    have hne : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by omega
    have hne' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    rw [ite_eq_right (show ¬ |val x| = 1 by linarith)]
    simp only [hne, hne', hl, decide_false, decide_true, Bool.false_eq_true, ite_false, h1, true_iff]
    by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
    · simp [hy, hyneg.1 hy]
    · simp [hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
  · have h1 := heq he
    rw [ite_eq_left h1]
    simp only [show ExecFloat.Binary.toNatBits x % 2 ^ 63 = 4607182418800017408 from he, decide_true, ite_true]
    split_ifs <;> rfl
  · have h1 := hhi hg
    have hne : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by omega
    have hne' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    have hl : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by omega
    rw [ite_eq_right (show ¬ |val x| = 1 by linarith)]
    simp only [hne, hne', hl, decide_false, Bool.false_eq_true, ite_false,
      show ¬ |val x| < 1 by linarith, false_iff]
    by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
    · simp [hy, hyneg.1 hy]
    · simp [hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]

/-- **The special values of `pow`**, around any core. -/
theorem powG_endsD : PowEnds64 (powG mag) := by
  unfold PowEnds64 PowEnds
  simp only [powG_eqD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `y = ±0`
    rintro x y ⟨hf, h0⟩
    have := word_zero hf h0
    simp only [powND]
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    rfl
  · -- `x = +1`
    intro y
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = 0x3ff0000000000000 := by
      decide
    simp only [powND, h1, decide_true, ite_true]
    split_ifs <;> rfl
  · -- NaN
    intro x y hn hz h1
    have hz' := notZero_wordD hz
    have h1' : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := h1
    simp only [powND, hz', h1', decide_false, Bool.false_eq_true, ite_false]
    rcases hn with hn | hn
    · have : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        by_contra hc
        rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
        · exact nan_not_fin hn (fin_of_magword h)
        · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn
      simp only [this, decide_true, ite_true]; decide
    · have : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
        by_contra hc
        rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
        · exact nan_not_fin hn (fin_of_magword h)
        · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn
      simp only [this, decide_true, ite_true]
      split_ifs <;> decide
  · -- `x = ±0`
    rintro x y ⟨hxf, hx0⟩ hyn hz
    have hX := word_zero hxf hx0
    have hz' := notZero_wordD hz
    have hY := word_not_nan hyn
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
      have := toNatBits_lt64 x; omega
    have hY' : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
    have hyo := yo_iffD hz
    simp only [powND, hz', hx1, hX, hY', decide_false, Bool.false_eq_true, ite_false,
      show ¬ 0x7ff0000000000000 < 0 by norm_num, show 0 < 1 by norm_num, decide_true, ite_true]
    unfold PSg PNeg
    simp only [pw64]
    have hB := toNatBits_lt64 x
    have hC := toNatBits_lt64 y
    by_cases hyo' : ExecFloat.Binary.isFinite y = true ∧ IsOddInt (val y)
    · rw [ite_eq_left hyo', hyo.2 hyo']
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 <;>
        by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
      · simp [hy, show ExecFloat.Binary.toNatBits x < 9223372036854775808 by omega,
          show 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x) by omega]
      · simp [hy, show ¬ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hy, show ¬ ExecFloat.Binary.toNatBits x < 9223372036854775808 by omega,
          show 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega,
          show (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x) by omega]
      · simp [hy, show ¬ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega]
    · rw [ite_eq_right hyo', show yoND y = false by simpa using fun h => hyo' (hyo.1 h)]
      by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
      · simp [hy, show 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hy, show ¬ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y by omega]
  · -- `y = ±∞`
    rintro x y ⟨hyf, hyn⟩ hxf hx0
    convert powN_yinfD mag hyf hyn hxf hx0 using 3 <;> simp only [pw64]; rfl
  · -- `x = ±∞`
    rintro x y ⟨hxf, hxn⟩ hyn hz
    have hX := word_inf hxf hxn
    have hz' := notZero_wordD hz
    have hY := word_not_nan hyn
    have hB := toNatBits_lt64 x
    have hC := toNatBits_lt64 y
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by omega
    have hYn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
    have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
    have hyo := yo_iffD hz
    simp only [powND, hz', hx1, hYn, hX, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true]
    unfold PNeg
    simp only [pw64, Nat.reduceAdd]
    by_cases hs : 9223372036854775807 < ExecFloat.Binary.toNatBits x
    · have hs' : 9223372036854775808 ≤ ExecFloat.Binary.toNatBits x := by omega
      by_cases hyo' : ExecFloat.Binary.isFinite y = true ∧ IsOddInt (val y)
      · rw [hyo.2 hyo']
        by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
        · simp [hs, hs', hyo', hy, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
        · simp [hs, hs', hyo', hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
      · rw [show yoND y = false by simpa using fun h => hyo' (hyo.1 h)]
        have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.isFinite y = true ∧
            IsOddInt (val y)) := fun h => hyo' h.2
        by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
        · simp [hs, this, hy, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
        · simp [hs, this, hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
    · have : ¬ (9223372036854775808 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.isFinite y = true ∧
          IsOddInt (val y)) := fun h => hs (by omega)
      by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
      · simp [hs, this, hy, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
      · simp [hs, this, hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
  · -- finite `x < 0`, finite non-integer `y`
    intro x y hxf hx0 hyf hyi
    have hy0 : val y ≠ 0 := fun h => hyi ⟨0, by rw [h]; simp⟩
    obtain ⟨hz', hYn, hfy⟩ := y_fin_wordsD hyf hy0
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne
    have hs := neg_wordD hxf hx0
    have hB := toNatBits_lt64 x
    have hx1 : ¬ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by omega
    have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
    have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
    have hint : yIntD (word64 y &&& 0x7fffffffffffffff#64) = false := by
      have := isInt_valD_iff hyf hy0 _ (ax_toNatD y)
      cases h : yIntD (word64 y &&& 0x7fffffffffffffff#64)
      · rfl
      · exact absurd (this.1 h) hyi
    simp only [powND, hz', hx1, hYn, hXn, hX0, hXi, hfy, hint, decide_false, decide_true,
      Bool.false_eq_true, ite_false, ite_true, show 9223372036854775807 < ExecFloat.Binary.toNatBits x by omega]
    decide

end

/-! ## The domain of the real power -/

/-- The word of `|x|`. -/
theorem ofW64_ax (x : Binary64) : ofW64 (word64 x &&& 0x7fffffffffffffff#64) = ExecFloat.Binary.abs x := by
  show ExecFloat.Binary.ofNatBits (word64 x &&& 0x7fffffffffffffff#64).toNat = _
  rw [ax_toNatD, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]

section
variable (mag : BitVec 64 → Binary64 → BitVec 64)

open Classical in
/-- **The shell on the domain, around two cores**, from their words on `x`, `y` alone (`|x| ≠ 1`):
for a property `Q` of two results and a real value, that holds of `1` and the cores' words, and
passes to the negation, `Q` holds of the two `pow`. -/
theorem powG_dom2_at (mag₁ mag₂ : BitVec 64 → Binary64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 63 → m₂.toNat < 2 ^ 63 → Q (ofW64 m₁) (ofW64 m₂) r →
      Q (ofW64 (m₁ ||| 0x8000000000000000#64)) (ofW64 (m₂ ||| 0x8000000000000000#64)) (-r))
    {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 →
        (mag₁ (word64 x &&& 0x7fffffffffffffff#64) y).toNat < 2 ^ 63 ∧
        (mag₂ (word64 x &&& 0x7fffffffffffffff#64) y).toNat < 2 ^ 63 ∧
          Q (ofW64 (mag₁ (word64 x &&& 0x7fffffffffffffff#64) y))
            (ofW64 (mag₂ (word64 x &&& 0x7fffffffffffffff#64) y))
            (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowDom64 x y) : Q (powG mag₁ x y) (powG mag₂ x y) (powR (val x) (val y)) := by
  obtain ⟨hxf, hyf, hx0, hdom⟩ := hd
  rw [powG_eqD mag₁, powG_eqD mag₂]
  by_cases hy0 : val y = 0
  · have := word_zero hyf hy0
    simp only [powND]
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega),
      ite_eq_left (by simp only [decide_eq_true_eq]; omega), hy0, powR, Real.rpow_zero]
    exact hQ1
  obtain ⟨hz', hYn, hfy⟩ := y_fin_wordsD hyf hy0
  by_cases hx1 : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000
  · have hv : val x = 1 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hx1]
      exact (of_toRat64' (q := 1) (by decide +kernel)).2.trans (by norm_num)
    simp only [powND, hz', hx1, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]
    rw [hv, powR, Real.one_rpow]
    exact hQ1
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hB := toNatBits_lt64 x
  have hXn : ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by omega
  have hyo : yoND y = true ↔ IsOddInt (val y) := by
    rw [yo_iffD (fun h => hy0 h.2)]; exact ⟨fun h => h.2, fun h => ⟨hyf, h⟩⟩
  have hint := isInt_valD_iff hyf hy0 _ (ax_toNatD y)
  -- the core's arguments
  have hax := ofW64_ax x
  have haf : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) := by rw [hax]; exact abs_fin hxf
  have hav : val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) = |val x| := by
    rw [hax]; exact val_abs hxf
  obtain ⟨hm₁, hm₂, hQ⟩ := hmag haf (by rw [hav]; exact abs_pos.2 hx0) hyf hy0 hx1
  rw [hav] at hQ
  rw [powR_sign hx0 hdom]
  simp only [powND, hz', hx1, hXn, hYn, hX0, hXi, hfy, decide_false, decide_true, Bool.false_eq_true,
    ite_false, ite_true]
  by_cases hs : 9223372036854775807 < ExecFloat.Binary.toNatBits x
  · have hxn : val x < 0 := lt_of_le_of_ne ((val_word_sign x hxf).2.1 (by omega)) hx0
    have hi : yIntD (word64 y &&& 0x7fffffffffffffff#64) = true :=
      hint.2 ((hdom.resolve_left (not_lt.2 hxn.le)))
    simp only [hs, decide_true, ite_true, hi, Bool.false_eq_true, ite_false]
    by_cases ho : IsOddInt (val y)
    · rw [show (if val x < 0 ∧ IsOddInt (val y) then (-1 : ℝ) else 1) = -1 from
        ite_eq_left_iff.2 (fun h => absurd ⟨hxn, ho⟩ h), neg_one_mul]
      simp only [hyo.2 ho, ite_true]
      exact hQneg _ _ _ hm₁ hm₂ hQ
    · rw [show (if val x < 0 ∧ IsOddInt (val y) then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.2 ho), one_mul]
      rw [show yoND y = false by simpa using fun h => ho (hyo.1 h)]
      simp only [Bool.false_eq_true, ite_false, BitVec.or_zero]
      exact hQ
  · have hxp : ¬ val x < 0 := fun h => hs (by have := neg_wordD hxf h; omega)
    simp only [hs, decide_false, Bool.false_eq_true, ite_false, BitVec.or_zero,
      ite_eq_right (fun h : val x < 0 ∧ IsOddInt (val y) => hxp h.1), one_mul]
    exact hQ

/-- **The shell on the domain**, from the core's word on `x`, `y` alone (`|x| ≠ 1`): for a property
`Q` of a result and a real value, that holds of `1` and the core's word, and passes to the
negation, `Q` holds of `pow`. -/
theorem powG_domD_at (Q : Binary64 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 63 → Q (ofW64 m) r → Q (ofW64 (m ||| 0x8000000000000000#64)) (-r))
    {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 →
        (mag (word64 x &&& 0x7fffffffffffffff#64) y).toNat < 2 ^ 63 ∧
          Q (ofW64 (mag (word64 x &&& 0x7fffffffffffffff#64) y))
            (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowDom64 x y) : Q (powG mag x y) (powR (val x) (val y)) :=
  powG_dom2_at mag mag (fun z _ r => Q z r) hQ1 (fun m₁ _ r h1 _ h => hQneg m₁ r h1 h)
    (fun a b c d e => ⟨(hmag a b c d e).1, (hmag a b c d e).1, (hmag a b c d e).2⟩) hd

/-- **The shell on the domain, around two cores**. -/
theorem powG_dom2 (mag₁ mag₂ : BitVec 64 → Binary64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m₁ m₂ r, m₁.toNat < 2 ^ 63 → m₂.toNat < 2 ^ 63 → Q (ofW64 m₁) (ofW64 m₂) r →
      Q (ofW64 (m₁ ||| 0x8000000000000000#64)) (ofW64 (m₂ ||| 0x8000000000000000#64)) (-r))
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y → val y ≠ 0 →
      (mag₁ ax y).toNat < 2 ^ 63 ∧ (mag₂ ax y).toNat < 2 ^ 63 ∧
        Q (ofW64 (mag₁ ax y)) (ofW64 (mag₂ ax y)) (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowDom64 x y) : Q (powG mag₁ x y) (powG mag₂ x y) (powR (val x) (val y)) :=
  powG_dom2_at mag₁ mag₂ Q hQ1 hQneg (fun h1 h2 h3 h4 _ => hmag _ y h1 h2 h3 h4) hd

/-- **The shell on the domain**: for a property `Q` of a result and a real value, that holds of
`1` and the core's words, and passes to the negation, `Q` holds of `pow`. -/
theorem powG_domD (Q : Binary64 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 63 → Q (ofW64 m) r → Q (ofW64 (m ||| 0x8000000000000000#64)) (-r))
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      val y ≠ 0 →
        (mag ax y).toNat < 2 ^ 63 ∧ Q (ofW64 (mag ax y)) (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowDom64 x y) : Q (powG mag x y) (powR (val x) (val y)) :=
  powG_domD_at mag Q hQ1 hQneg (fun h1 h2 h3 h4 _ => hmag _ y h1 h2 h3 h4) hd

end

end Mathri.Pow
