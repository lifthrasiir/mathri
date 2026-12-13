/-
The reduction of the accurate path of the correctly rounded binary64 `exp`, as a model on natural
numbers: from the word `w` of `x` (finite, `-1075·log 2 < x < 1024·log 2`, `|x| ≥ 2^-56`, so `x` is
normal),

    m = 2^52 + (w mod 2^52), E = the exponent field        |x| = m·2^(E - 1075)
    P = ⌊m·2^(E - 967)·I/2^128⌋                            I ≈ 2^148/log 2, from below
    Y = 2^139 + P,  or  2^139 - 2 - P for x < 0            Y ≈ (x/log 2 + 2048)·2^128

`P` is at most `|x|/log 2·2^128` and less than one unit (plus `2^-9`) below it, so `Y` lies at
most `2` below `(x/log 2 + 2048)·2^128` and not above it (`ae64Red_spec`). The accurate path of
`exp2` then runs on `Y` (`Mathri.Exp2.a64AccY`): it needs `Y` from below.

`I` is checked against `log 2` to `2^-191` (`ln2Lo192`): `x/log 2` needs about `2^-137`.
-/
module

import Mathri.Exp2.F64.CR.AccRed
import Mathri.Real.Exp
public import Mathri.F64.Bits
import Mathri.F64.FixOut

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `log 2` to `2^-191` -/

/-- A lower bound of `log 2`: `⌊log 2·2^192⌋` (or one below) over `2^192`. -/
def ln2Lo192 : ℚ := 4350955369971217654477563090224794165364344896676135745069 / 2 ^ 192

/-- An upper bound of `log 2`, `2^-191` above `ln2Lo192`. -/
def ln2Hi192 : ℚ := 4350955369971217654477563090224794165364344896676135745071 / 2 ^ 192

private theorem ln2Fixed_192 :
    FloatLib.Numerics.Enclosure.Constants.ln2Fixed 192 =
      4350955369971217654477563090224794165364344896676135745069 := by
  decide +kernel

theorem ln2_mem192 : (ln2Lo192 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ln2Hi192 := by
  obtain ⟨h1, h2⟩ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 192
  rw [ln2Fixed_192] at h1 h2
  push_cast at h1 h2
  constructor
  · unfold ln2Lo192; push_cast
    rw [div_le_iff₀ (by positivity)]; linarith
  · unfold ln2Hi192; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith

/-! ## The reduction -/

/-- `Y ≈ (x/log 2 + 2048)·2^128` from the word `w` of `x`, from below. -/
def ae64Red (I w : ℕ) : ℕ :=
  let P := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 967) * I / 2 ^ 128
  if w / 2 ^ 63 % 2 = 1 then 2 ^ 139 - 2 - P else 2 ^ 139 + P

/-- The obligations on `I`: within `2` below `2^148/log 2`. -/
structure AE64Inst (I : ℕ) : Prop where
  lo : (I : ℚ) ≤ 2 ^ 148 / ln2Hi192
  hi : 2 ^ 148 / ln2Lo192 ≤ (I : ℚ) + 2
  /-- So that `Y` stays below `2^140` (`gRedEY`). -/
  lt : I < 3 * 2 ^ 147

private theorem AE64Inst.real {I : ℕ} (h : AE64Inst I) :
    (I : ℝ) ≤ 2 ^ 148 / Real.log 2 ∧ 2 ^ 148 / Real.log 2 ≤ (I : ℝ) + 2 := by
  obtain ⟨l1, l2⟩ := ln2_mem192
  have hl0 : (0 : ℝ) < ln2Lo192 := by unfold ln2Lo192; norm_num
  have a1 : 2 ^ 148 / (ln2Hi192 : ℝ) ≤ 2 ^ 148 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) Mathri.Real.log2_pos l2
  have a2 : 2 ^ 148 / Real.log 2 ≤ 2 ^ 148 / (ln2Lo192 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hl0 l1
  have i1 : (I : ℝ) ≤ 2 ^ 148 / (ln2Hi192 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h.lo; push_cast at this; exact this
  have i2 : 2 ^ 148 / (ln2Lo192 : ℝ) ≤ (I : ℝ) + 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h.hi; push_cast at this; exact this
  exact ⟨i1.trans a1, a2.trans i2⟩

/-- `P` against `A·(2^148/log 2)/2^128`, for `A < 2^118`. -/
private theorem ae64P {I A : ℕ} (hI : AE64Inst I) (hA : A < 2 ^ 118) :
    ((A * I / 2 ^ 128 : ℕ) : ℝ) ≤ A * (2 ^ 148 / Real.log 2) / 2 ^ 128 ∧
      (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 ≤ ((A * I / 2 ^ 128 : ℕ) : ℝ) + 2 := by
  obtain ⟨i1, i2⟩ := hI.real
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hAr : (A : ℝ) < 2 ^ 118 := by exact_mod_cast hA
  have f1 : ((A * I / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 ≤ (A : ℝ) * I := by
    have := Nat.div_mul_le_self (A * I) (2 ^ 128); exact_mod_cast this
  have f2 : (A : ℝ) * I < (((A * I / 2 ^ 128 : ℕ) : ℝ) + 1) * 2 ^ 128 := by
    have h := Nat.lt_div_mul_add (a := A * I) (b := 2 ^ 128) (by positivity)
    have : ((A * I : ℕ) : ℝ) < ((A * I / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢; linarith only [this]
  have m1 : (A : ℝ) * I ≤ A * (2 ^ 148 / Real.log 2) := mul_le_mul_of_nonneg_left i1 hA0
  have m2 : (A : ℝ) * (2 ^ 148 / Real.log 2) ≤ A * I + 2 * A := by
    have := mul_le_mul_of_nonneg_left i2 hA0; linarith only [this]
  constructor
  · rw [le_div_iff₀ hS]; linarith only [f1, m1]
  · rw [div_le_iff₀ hS]; linarith only [f2, m2, hAr]

/-- **The reduction**, for any `|x| < 1075·log 2` (the binary64 `cosh` runs it up to
`1025·log 2`): `Y` lies at most `2` below `(x/log 2 + 2048)·2^128`. -/
theorem ae64Red_spec_abs {I : ℕ} (hI : AE64Inst I) {x : Binary64} (hx : Fin64 x)
    (hab : |val x| < 1075 * Real.log 2) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1032 ∧
      ((ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) ≤ (val x / Real.log 2 + 2048) * 2 ^ 128 ∧
      (val x / Real.log 2 + 2048) * 2 ^ 128 ≤ ((ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) + 2 := by
  obtain ⟨hE1, -, -, -⟩ := Mathri.F64.acc_word_input_k (k := 56) (by norm_num) hx htiny
  have hv := val_of_word x hx (by omega)
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hL2 : Real.log 2 < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hL1]
  unfold ae64Red
  simp only
  set w := ExecFloat.Binary.toNatBits x with hw
  set E := w / 2 ^ 52 % 2048 with hE
  set m := 2 ^ 52 + w % 2 ^ 52 with hm
  set M : ℝ := (m : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) with hM
  have hM0 : 0 < M := by positivity
  have hm52 : 2 ^ 52 ≤ m := by omega
  have hm53 : m < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  have hvx : val x = (if w / 2 ^ 63 = 1 then -1 else 1) * M := by rw [hv, hM, mul_assoc]
  have habs : |val x| = M := by
    rw [hvx]; split_ifs <;> simp [abs_of_pos hM0]
  have hM746 : M < 746 := by
    rw [← habs]
    have := mul_lt_mul_of_pos_left hL2 (by norm_num : (0 : ℝ) < 1075); linarith only [this, hab]
  have hE2 : E ≤ 1032 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 52 ≤ m := by exact_mod_cast hm52
    have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-42 : ℤ) ≤ M := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ 52 * 2 ^ (-42 : ℤ) = 1024 := by norm_num
    linarith only [h3, h4, hM746]
  refine ⟨hE1, hE2, ?_⟩
  -- `|x|/log 2·2^128 = A·(2^148/log 2)/2^128`
  set A := m * 2 ^ (E - 967) with hAd
  have hA : A < 2 ^ 118 := by
    calc A < 2 ^ 53 * 2 ^ 65 :=
          Nat.mul_lt_mul_of_lt_of_le hm53 (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 118 := by norm_num
  have hAM : M * 2 ^ 128 / Real.log 2 = (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 := by
    have h1 : (2 : ℝ) ^ (E - 967) = (2 : ℝ) ^ ((E : ℤ) - 967) := by
      rw [← zpow_natCast]; congr 1; omega
    have hp : (2 : ℝ) ^ ((E : ℤ) - 1075) * (2 : ℝ) ^ (128 : ℕ) =
        (2 : ℝ) ^ (E - 967) * (2 : ℝ) ^ (20 : ℕ) := by
      rw [h1, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; ring
    have hMA : M * 2 ^ 128 = (A : ℝ) * 2 ^ 20 := by
      rw [hM, hAd, mul_assoc, hp]; push_cast; ring
    rw [hMA]; field_simp
  obtain ⟨p1, p2⟩ := ae64P hI hA
  set P := A * I / 2 ^ 128 with hPd
  have hXp : val x / Real.log 2 * 2 ^ 128 = (if w / 2 ^ 63 = 1 then -1 else 1) *
      ((A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128) := by
    rw [← hAM, hvx]; ring
  have hXpa : (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 < 2 ^ 139 - 2 := by
    rw [← hAM, div_lt_iff₀ hL0]
    have := mul_lt_mul_of_pos_right hM746 (show (0 : ℝ) < 2 ^ 128 by positivity)
    nlinarith only [this, hL1]
  have hsgn : w / 2 ^ 63 % 2 = w / 2 ^ 63 := by have := toNatBits_lt64 x; omega
  rw [hsgn]
  have e2048 : (2048 : ℝ) * 2 ^ 128 = 2 ^ 139 := by norm_num
  split_ifs with hs
  · simp only [hs, ↓reduceIte] at hXp
    have hPle : P + 2 ≤ 2 ^ 139 := by
      have : ((P + 2 : ℕ) : ℝ) < ((2 ^ 139 : ℕ) : ℝ) := by push_cast; linarith only [p1, hXpa]
      exact_mod_cast this.le
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    constructor <;> linarith only [hXp, p1, p2, e2048]
  · simp only [hs, ↓reduceIte] at hXp
    push_cast
    constructor <;> linarith only [hXp, p1, p2, e2048]

/-- **The reduction**: `Y` lies at most `2` below `(x/log 2 + 2048)·2^128`. -/
theorem ae64Red_spec {I : ℕ} (hI : AE64Inst I) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 * Real.log 2 < val x) (hhi : val x < 1024 * Real.log 2)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1032 ∧
      ((ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) ≤ (val x / Real.log 2 + 2048) * 2 ^ 128 ∧
      (val x / Real.log 2 + 2048) * 2 ^ 128 ≤ ((ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) + 2 :=
  ae64Red_spec_abs hI hx (abs_lt.2 ⟨by linarith only [hlo], by nlinarith only [hhi, Mathri.Real.log2_pos]⟩) htiny

end Mathri.Exp
