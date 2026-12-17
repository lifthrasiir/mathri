/-
The reduction of the accurate path of the correctly rounded binary64 `exp10`, as a model on
natural numbers: the binary64 `exp`'s `Mathri.Exp.ae64Red` with `I ≈ 2^148·log2 10` in place of
`2^148/log 2`. From the word `w` of `x` (finite, `|x·log2 10| < 1075`, `|x| ≥ 2^-56`, so `x` is
normal and below `2^9`),

    m = 2^52 + (w mod 2^52), E = the exponent field        |x| = m·2^(E - 1075)
    P = ⌊m·2^(E - 967)·I/2^128⌋                            I ≈ 2^148·log2 10, from below
    Y = 2^139 + P,  or  2^139 - 2 - P for x < 0            Y ≈ (x·log2 10 + 2048)·2^128

`Y` lies at most `2` below `(x·log2 10 + 2048)·2^128` and not above it (`ae10Red_spec`), as the
accurate path of `exp2` needs (`Mathri.Exp2.a64AccY`). `I` has 150 bits, one more than the
binary64 `exp`'s, but `|x| < 2^9` keeps `m·2^(E - 967)` below `2^117`, so `P` stays below `2^139`.

`I` is checked against `log 10` and `log 2` to `2^-252` (`ln10_mem256`, `Mathri.Real.ln2_256`).
-/
module

public import Mathri.Exp.F64.CR.AccRed
public import Mathri.Exp10.Real
import Mathri.Real.Log2
public import Mathri.F64.Bits
import Mathri.F64.FixOut

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `log 10` to `2^-252` -/

/-- A lower bound of `log 10·2^256`. -/
def ln10N256 : ℕ := 266621138564480548222253459415182587429914225440519472036001743423645469947330

/-- `log 10` to 256 bits: `ln10N256 ≤ log 10·2^256 ≤ ln10N256 + 16`. -/
theorem ln10_mem256 : (ln10N256 : ℝ) / 2 ^ 256 ≤ Real.log 10 ∧
    Real.log 10 ≤ ((ln10N256 : ℝ) + 16) / 2 ^ 256 := by
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log ((5 / 4 : ℚ) : ℝ) := by
    have : (10 : ℝ) = 2 ^ 3 * ((5 / 4 : ℚ) : ℝ) := by push_cast; norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  obtain ⟨a1, a2⟩ := Mathri.Real.log_mem_logSeries (5 / 4) (by norm_num) 90
  obtain ⟨b1, b2⟩ := Mathri.Real.ln2_256
  have c1 : 3 * (Mathri.Real.ln2N256 : ℚ) / 2 ^ 256 +
      (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 90).lo ≥ (ln10N256 : ℚ) / 2 ^ 256 := by
    unfold ln10N256 Mathri.Real.ln2N256; decide +kernel
  have c2 : 3 * ((Mathri.Real.ln2N256 : ℚ) + 2) / 2 ^ 256 +
      (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 90).hi ≤ ((ln10N256 : ℚ) + 16) / 2 ^ 256 := by
    unfold ln10N256 Mathri.Real.ln2N256; decide +kernel
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1' c2'
  rw [h10]
  constructor <;> nlinarith only [c1', c2', a1, a2, b1, b2]

/-! ## The reduction -/

/-- The obligations on `I`: within `2` below `2^148·log2 10`, with the enclosures of `log 10` and
`log 2` to 256 bits. -/
structure AE10Inst (I : ℕ) : Prop where
  lo : (I : ℚ) * ((Mathri.Real.ln2N256 : ℚ) + 2) ≤ 2 ^ 148 * ln10N256
  hi : 2 ^ 148 * ((ln10N256 : ℚ) + 16) ≤ ((I : ℚ) + 2) * Mathri.Real.ln2N256
  /-- So that `P` stays below `2^139 - 2` (`gRedEY`). -/
  lt : I < 7 * 2 ^ 147

theorem AE10Inst.real {I : ℕ} (h : AE10Inst I) :
    (I : ℝ) ≤ 2 ^ 148 * (Real.log 10 / Real.log 2) ∧
      2 ^ 148 * (Real.log 10 / Real.log 2) ≤ (I : ℝ) + 2 := by
  obtain ⟨l1, l2⟩ := ln10_mem256
  obtain ⟨b1, b2⟩ := Mathri.Real.ln2_256
  have hL2 := Mathri.Real.log2_pos
  have i1 : (I : ℝ) * ((Mathri.Real.ln2N256 : ℝ) + 2) ≤ 2 ^ 148 * ln10N256 := by
    have := (Rat.cast_le (K := ℝ)).2 h.lo; push_cast at this; exact this
  have i2 : 2 ^ 148 * ((ln10N256 : ℝ) + 16) ≤ ((I : ℝ) + 2) * Mathri.Real.ln2N256 := by
    have := (Rat.cast_le (K := ℝ)).2 h.hi; push_cast at this; exact this
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hL2]
    have e1 : (I : ℝ) * (Real.log 2 * 2 ^ 256) ≤ I * ((Mathri.Real.ln2N256 : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left b2.le hI0
    have e2 : (2 : ℝ) ^ 148 * ln10N256 ≤ 2 ^ 148 * (Real.log 10 * 2 ^ 256) := by
      have := (div_le_iff₀ hS).1 l1; nlinarith only [this]
    nlinarith only [e1, e2, i1, hS]
  · rw [mul_div_assoc', div_le_iff₀ hL2]
    have e1 : ((I : ℝ) + 2) * Mathri.Real.ln2N256 ≤ ((I : ℝ) + 2) * (Real.log 2 * 2 ^ 256) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have e2 : (2 : ℝ) ^ 148 * (Real.log 10 * 2 ^ 256) ≤ 2 ^ 148 * ((ln10N256 : ℝ) + 16) := by
      have := (le_div_iff₀ hS).1 l2; nlinarith only [this]
    nlinarith only [e1, e2, i2, hS]

/-- `P` against `A·(2^148·log2 10)/2^128`, for `A < 2^118`. -/
private theorem ae10P {I A : ℕ} (hI : AE10Inst I) (hA : A < 2 ^ 118) :
    ((A * I / 2 ^ 128 : ℕ) : ℝ) ≤ A * (2 ^ 148 * (Real.log 10 / Real.log 2)) / 2 ^ 128 ∧
      (A : ℝ) * (2 ^ 148 * (Real.log 10 / Real.log 2)) / 2 ^ 128 ≤
        ((A * I / 2 ^ 128 : ℕ) : ℝ) + 2 := by
  obtain ⟨i1, i2⟩ := hI.real
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hAr : (A : ℝ) < 2 ^ 118 := by exact_mod_cast hA
  have f1 : ((A * I / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 ≤ (A : ℝ) * I := by
    have := Nat.div_mul_le_self (A * I) (2 ^ 128); exact_mod_cast this
  have f2 : (A : ℝ) * I < (((A * I / 2 ^ 128 : ℕ) : ℝ) + 1) * 2 ^ 128 := by
    have h := Nat.lt_div_mul_add (a := A * I) (b := 2 ^ 128) (by positivity)
    have : ((A * I : ℕ) : ℝ) < ((A * I / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this ⊢; linarith only [this]
  have m1 : (A : ℝ) * I ≤ A * (2 ^ 148 * (Real.log 10 / Real.log 2)) :=
    mul_le_mul_of_nonneg_left i1 hA0
  have m2 : (A : ℝ) * (2 ^ 148 * (Real.log 10 / Real.log 2)) ≤ A * I + 2 * A := by
    have := mul_le_mul_of_nonneg_left i2 hA0; linarith only [this]
  constructor
  · rw [le_div_iff₀ hS]; linarith only [f1, m1]
  · rw [div_le_iff₀ hS]; linarith only [f2, m2, hAr]

/-- **The reduction**: for `|x·log2 10| < 1075` and `|x| ≥ 2^-56`, `Y` lies at most `2` below
`(x·log2 10 + 2048)·2^128`; the exponent field of `x` is at most `1031`. -/
theorem ae10Red_spec {I : ℕ} (hI : AE10Inst I) {x : Binary64} (hx : Fin64 x)
    (hab : |val x * (Real.log 10 / Real.log 2)| < 1075) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1031 ∧
      ((Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) ≤
        (val x * (Real.log 10 / Real.log 2) + 2048) * 2 ^ 128 ∧
      (val x * (Real.log 10 / Real.log 2) + 2048) * 2 ^ 128 ≤
        ((Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) : ℕ) : ℝ) + 2 := by
  obtain ⟨hE1, -, -, -⟩ := Mathri.F64.acc_word_input_k (k := 56) (by norm_num) hx htiny
  have hv := val_of_word x hx (by omega)
  obtain ⟨hL1, hL2⟩ := log2_10_mem
  set L := Real.log 10 / Real.log 2 with hLd
  have hL0 : (0 : ℝ) < L := by linarith only [hL1]
  unfold Mathri.Exp.ae64Red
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
  have hML : M * L < 1075 := by
    rw [← habs, ← abs_of_pos hL0, ← abs_mul]; exact hab
  have hM324 : M < 324 := by nlinarith only [hML, hL1, hM0]
  have hE2 : E ≤ 1031 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ 52 ≤ m := by exact_mod_cast hm52
    have h2 : (2 : ℝ) ^ (-43 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ 52 * 2 ^ (-43 : ℤ) ≤ M := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ 52 * 2 ^ (-43 : ℤ) = 512 := by norm_num
    linarith only [h3, h4, hM324]
  refine ⟨hE1, hE2, ?_⟩
  set A := m * 2 ^ (E - 967) with hAd
  have hA : A < 2 ^ 118 := by
    calc A < 2 ^ 53 * 2 ^ 65 :=
          Nat.mul_lt_mul_of_lt_of_le hm53 (Nat.pow_le_pow_right (by norm_num) (by omega))
            (by positivity)
      _ = 2 ^ 118 := by norm_num
  have hAM : M * L * 2 ^ 128 = (A : ℝ) * (2 ^ 148 * L) / 2 ^ 128 := by
    have h1 : (2 : ℝ) ^ (E - 967) = (2 : ℝ) ^ ((E : ℤ) - 967) := by
      rw [← zpow_natCast]; congr 1; omega
    have hp : (2 : ℝ) ^ ((E : ℤ) - 1075) * (2 : ℝ) ^ (128 : ℕ) =
        (2 : ℝ) ^ (E - 967) * (2 : ℝ) ^ (20 : ℕ) := by
      rw [h1, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; ring
    have hMA : M * 2 ^ 128 = (A : ℝ) * 2 ^ 20 := by
      rw [hM, hAd, mul_assoc, hp]; push_cast; ring
    rw [mul_right_comm, hMA]; ring
  obtain ⟨p1, p2⟩ := ae10P hI hA
  set P := A * I / 2 ^ 128 with hPd
  have hXp : val x * L * 2 ^ 128 = (if w / 2 ^ 63 = 1 then -1 else 1) *
      ((A : ℝ) * (2 ^ 148 * L) / 2 ^ 128) := by
    rw [← hAM, hvx]; ring
  have hXpa : (A : ℝ) * (2 ^ 148 * L) / 2 ^ 128 < 2 ^ 139 - 2 := by
    rw [← hAM]
    have := mul_lt_mul_of_pos_right hML (show (0 : ℝ) < 2 ^ 128 by positivity)
    linarith only [this]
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

end Mathri.Exp10
