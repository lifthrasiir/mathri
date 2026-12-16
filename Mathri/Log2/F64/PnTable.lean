/-
The tables of the binary64 `log2_pN` and `log_pN` (`Mathri.Log2.F64.PnFn`), on the 128 intervals
of `z` of the binary64 `log2` (`Mathri.Log2.Table`), and their constants.

An entry `R`, `T` of the interval `i` satisfies (`lrEntryOK b2 i`):

* `0 < R ≤ 3/2`, `|T| ≤ 0.52`, `T` within `|T|·2^-53 + 2^-94` of `-log R / L` (a binary64 nearest
  to it; `Mathri.Log2.lamB_close`);
* with `R = 1`: `T = 0`, and the interval within `1/380` of `1`: there `w = z - 1`, exactly;
* otherwise: `|z·R - 1| ≤ 1/256` at both ends, and the interval at least `1/385` away from `1`, so
  that `|log z| ≥ 1/386` there.

`C` approximates `log_b 2` (`lrBaseOK`): `1` in base `2`, within `2^-55` of `log 2` in base `e`; in
base `e`, `C0 = 1` when `a` is an addition.
-/
module

public import Mathri.Log2.P1.Table
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The obligations of the `i`-th entry. -/
def lrEntryOK (b2 : Bool) (i : ℕ) (r t : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo i) && decide (zHi i ≤ 141 / 100) && decide (0 < r) && decide (r ≤ 3 / 2) &&
  decide (|t| ≤ 52 / 100) &&
  decide (|t - lamLoB b2 41 r| ≤ |t| / 2 ^ 53 + 1 / 2 ^ 94) &&
  decide (|t - lamHiB b2 41 r| ≤ |t| / 2 ^ 53 + 1 / 2 ^ 94) &&
  (if r = 1 then
    decide (t = 0) && decide (1 - 1 / 380 ≤ zLo i) && decide (zHi i ≤ 1 + 1 / 380)
  else
    decide (|zLo i * r - 1| ≤ 1 / 256) && decide (|zHi i * r - 1| ≤ 1 / 256) &&
    (decide (zHi i ≤ 1 - 1 / 385) || decide (1 + 1 / 385 ≤ zLo i)))

/-- The two tables under `lrEntryOK`. -/
def lrTabOK (b2 : Bool) (R T : List (BitVec 64)) : Bool :=
  R.length == 128 && T.length == 128 && (List.range 128).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) with
    | some r, some t => lrEntryOK b2 i r t
    | _, _ => false

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem lrTab_spec {b2 : Bool} {R T : List (BitVec 64)} (h : lrTabOK b2 R T = true) :
    R.length = 128 ∧ T.length = 128 ∧ ∀ i < 128, ∃ r t : ℚ,
      Fin64 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) = r ∧
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) = t ∧
      lrEntryOK b2 i r t = true := by
  unfold lrTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  refine ⟨h1, h2, fun i hi => ?_⟩
  have h' := h4 i hi
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary64) with
  | none => rw [ha] at h'; simp at h'
  | some r =>
    cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) with
    | none => rw [ha, hb] at h'; simp at h'
    | some t =>
      rw [ha, hb] at h'
      obtain ⟨f1, v1⟩ := of_toRat? ha
      obtain ⟨f2, v2⟩ := of_toRat? hb
      exact ⟨r, t, f1, v1, f2, v2, h'⟩

/-- The constants: `C ≈ log_b 2`, and `C0 = 1` when `a` is an addition. -/
def lrBaseOK (b2 : Bool) (addA : Bool) (c c0 : ℚ) : Bool :=
  (if b2 then decide (c = 1)
   else decide (|c - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 55) && decide (|c - Mathri.Real.ln2Hi| ≤ 1 / 2 ^ 55)) &&
  (!addA || decide (c0 = 1)) && decide (|c0| ≤ 3 / 2)

/-- What the constants' obligations give. -/
theorem lrBase_spec {b2 addA : Bool} {c c0 : ℚ} (h : lrBaseOK b2 addA c c0 = true) :
    |(c : ℝ) - Real.log 2 / baseL b2| ≤ 1 / 2 ^ 55 ∧ (b2 = true → (c : ℝ) = Real.log 2 / baseL b2) ∧
      0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1 ∧ (addA = true → c0 = 1) ∧ |(c0 : ℝ)| ≤ 3 / 2 := by
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  unfold lrBaseOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hb, ha⟩, h0⟩ := h
  have h0' : |(c0 : ℝ)| ≤ 3 / 2 := by have := cast h0; push_cast at this; exact this
  have ha' : addA = true → c0 = 1 := fun hA => by
    rcases ha with ha | ha
    · rw [hA] at ha; exact absurd ha (by decide)
    · exact ha
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hm1, hm2⟩ := hb
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
    have a1 := cast hm1
    have a2 := cast hm2
    push_cast at a1 a2
    have hc := abs_sub_le_of_between L1 L2 a1 a2
    have l1 := Mathri.Real.log2_gt
    have l2 := Mathri.Real.log2_lt
    have hc' := abs_le.1 hc
    refine ⟨hc, fun h => absurd h (by decide), by linarith, by linarith, ha', h0'⟩
  · simp only [↓reduceIte, decide_eq_true_eq] at hb
    subst hb
    simp only [baseL, ↓reduceIte, div_self Mathri.Real.log2_pos.ne']
    exact ⟨by norm_num, fun _ => by norm_num, by norm_num, by norm_num, ha', h0'⟩

/-- What an entry's obligations give on real numbers. -/
theorem lrEntry_spec {b2 : Bool} {i : ℕ} {r t : ℚ} (h : lrEntryOK b2 i r t = true) :
    (7 / 10 : ℝ) ≤ zLo i ∧ (zHi i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      |(t : ℝ)| ≤ 52 / 100 ∧
      |(t : ℝ) - (-Real.log r / baseL b2)| ≤ |(t : ℝ)| / 2 ^ 53 + 1 / 2 ^ 94 ∧
      (r = 1 → t = 0 ∧ ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i → |z - 1| ≤ 1 / 380) ∧
      (r ≠ 1 → ∀ z : ℝ, (zLo i : ℝ) ≤ z → z ≤ zHi i →
        |z * r - 1| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 385 ∨ 1 + 1 / 385 ≤ z)) := by
  unfold lrEntryOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hlt⟩, hm1⟩, hm2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨by have := cast hz1; push_cast at this; exact this,
    by have := cast hz2; push_cast at this; exact this, hr0',
    by have := cast hr1; push_cast at this; exact this,
    by have := cast hlt; push_cast at this; exact this, ?_, ?_, ?_⟩
  · have := lamB_close (b2 := b2) (d := 41) hr0 hm1 hm2
    push_cast at this; exact this
  · intro hr
    simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h3⟩, h4⟩ := hc
    refine ⟨h1, fun z hz1 hz2 => ?_⟩
    have a3 := cast h3
    have a4 := cast h4
    push_cast at a3 a4
    rw [abs_le]; constructor <;> linarith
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
