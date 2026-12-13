/-
The tables of the binary64 `log2_p1` and `log_p1`, on the 128 intervals of `z` of the binary64
`log2` (`Mathri.Log2.Table`), and their constants.

An entry `R`, `Lh`, `Ll` of the interval `i` satisfies (`lq64EntryOK b2 i`):

* `0 < R ≤ 3/2`; `Lh` a multiple of `2^-42` with `|Lh| ≤ 0.52`, `|Ll| ≤ 2^-43`, `Lh + Ll` within
  `2^-94` of `-log R / L` (`Mathri.Log2.lamB_close`);
* with `R = 1`: `Lh = Ll = 0`, and the interval within `[1 - 1/69, 1 + 1/54]`: there `w = z - 1`,
  exactly;
* otherwise: `|z·R - 1| ≤ 1/256` at both ends, and the interval at least `1/70` away from `1`, so
  that `|log z| ≥ 1/71` there.

`CH + CL` approximates `log_b 2` (`lq64BaseOK`): `1 + 0` in base `2`; in base `e`, `CH` a multiple of
`2^-42` below `1` and `CH + CL` within `2^-95` of `log 2`, so that `k·CH + Lh` is exact.
-/
module

public import Mathri.Log2.P1.Table
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The obligations of the `i`-th entry. -/
def lq64EntryOK (b2 : Bool) (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo i) && decide (zHi i ≤ 141 / 100) && decide (0 < r) && decide (r ≤ 3 / 2) &&
  (lh * 2 ^ 42).den == 1 && decide (|lh| ≤ 52 / 100) && decide (|ll| ≤ 1 / 2 ^ 43) &&
  decide (|lh + ll - lamLoB b2 41 r| ≤ 1 / 2 ^ 94) &&
  decide (|lh + ll - lamHiB b2 41 r| ≤ 1 / 2 ^ 94) &&
  (if r = 1 then
    decide (lh = 0) && decide (ll = 0) && decide (1 - 1 / 69 ≤ zLo i) && decide (zHi i ≤ 1 + 1 / 54)
  else
    decide (|zLo i * r - 1| ≤ 1 / 256) && decide (|zHi i * r - 1| ≤ 1 / 256) &&
    (decide (zHi i ≤ 1 - 1 / 70) || decide (1 + 1 / 70 ≤ zLo i)))

/-- The three tables under `lq64EntryOK`. -/
abbrev lq64TabOK (b2 : Bool) (R Lh Ll : List (BitVec 64)) : Bool :=
  l2TabOKP (lq64EntryOK b2) R Lh Ll

/-- The constants `CH + CL ≈ log_b 2`. -/
def lq64BaseOK (b2 : Bool) (ch cl : ℚ) : Bool :=
  if b2 then decide (ch = 1) && decide (cl = 0)
  else (ch * 2 ^ 42).den == 1 && decide (0 ≤ ch) && decide (ch ≤ 1) && decide (|cl| ≤ 1 / 2 ^ 40) &&
    decide (|ch + cl - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 95) &&
    decide (|ch + cl - Mathri.Real.ln2Hi| ≤ 1 / 2 ^ 95)

/-- What the constants' obligations give. -/
theorem lq64Base_spec {b2 : Bool} {ch cl : ℚ} (h : lq64BaseOK b2 ch cl = true) :
    (∃ n : ℤ, (ch : ℝ) = n / 2 ^ 42) ∧ 0 ≤ (ch : ℝ) ∧ (ch : ℝ) ≤ 1 ∧ |(cl : ℝ)| ≤ 1 / 2 ^ 40 ∧
      |(ch : ℝ) + cl - Real.log 2 / baseL b2| ≤ 1 / 2 ^ 95 := by
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  cases b2
  · simp only [lq64BaseOK, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hd, h0⟩, h1⟩, hc⟩, hm1⟩, hm2⟩ := h
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    refine ⟨⟨(ch * 2 ^ 42).num, ?_⟩, by exact_mod_cast h0, by exact_mod_cast h1,
      by have := cast hc; push_cast at this; exact this, ?_⟩
    · have hq : (((ch * 2 ^ 42).num : ℚ) : ℝ) = ((ch * 2 ^ 42 : ℚ) : ℝ) :=
        congrArg _ ((Rat.den_eq_one_iff _).1 hd)
      push_cast at hq; rw [hq]; field_simp
    · obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
      have a1 := cast hm1
      have a2 := cast hm2
      push_cast at a1 a2
      exact abs_sub_le_of_between L1 L2 a1 a2
  · simp only [lq64BaseOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp only [baseL, ↓reduceIte, div_self Mathri.Real.log2_pos.ne']
    refine ⟨⟨2 ^ 42, by push_cast; norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- What an entry's obligations give on real numbers. -/
theorem lq64Entry_spec {b2 : Bool} {i : ℕ} {r lh ll : ℚ} (h : lq64EntryOK b2 i r lh ll = true) :
    (7 / 10 : ℝ) ≤ zLo i ∧ (zHi i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      (∃ n : ℤ, (lh : ℝ) = n / 2 ^ 42) ∧ |(lh : ℝ)| ≤ 52 / 100 ∧ |(ll : ℝ)| ≤ 1 / 2 ^ 43 ∧
      |(lh : ℝ) + ll - (-Real.log r / baseL b2)| ≤ 1 / 2 ^ 94 ∧
      (r = 1 → lh = 0 ∧ ll = 0 ∧ ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
        -(1 / 69) ≤ z - 1 ∧ z - 1 ≤ 1 / 54) ∧
      (r ≠ 1 → ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
        |z * r - 1| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z)) := by
  unfold lq64EntryOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hld⟩, hlh⟩, hll⟩, hm1⟩, hm2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨by have := cast hz1; push_cast at this; exact this,
    by have := cast hz2; push_cast at this; exact this, hr0',
    by have := cast hr1; push_cast at this; exact this, ?_,
    by have := cast hlh; push_cast at this; exact this,
    by have := cast hll; push_cast at this; exact this, ?_, ?_, ?_⟩
  · refine ⟨(lh * 2 ^ 42).num, ?_⟩
    have hq : (((lh * 2 ^ 42).num : ℚ) : ℝ) = ((lh * 2 ^ 42 : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hld)
    push_cast at hq; rw [hq]; field_simp
  · have := lamB_close (b2 := b2) (d := 41) hr0 hm1 hm2
    push_cast at this; exact this
  · intro hr
    simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    refine ⟨h1, h2, fun z hz1 hz2 => ?_⟩
    have a3 := cast h3
    have a4 := cast h4
    push_cast at a3 a4
    constructor <;> linarith
  · intro hr z hz1 hz2
    simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
    obtain ⟨⟨hw1, hw2⟩, hs⟩ := hc
    have hw1' : |(zLo i : ℝ) * r - 1| ≤ 1 / 256 := by
      have := cast hw1; push_cast at this; exact this
    have hw2' : |(zHi i : ℝ) * r - 1| ≤ 1 / 256 := by
      have := cast hw2; push_cast at this; exact this
    refine ⟨(abs_mul_sub_one_le_ends hr0'.le hz1 hz2).trans (max_le hw1' hw2'), ?_⟩
    rcases hs with hs | hs
    · have := cast hs; push_cast at this; left; linarith
    · have := cast hs; push_cast at this; right; linarith

end Mathri.Log2
