/-
The tables of the binary32 `log2f_p1` and `logf_p1`, on the 128 intervals of `z` read off binary32
words (`Mathri.Log2.lq32_red_word`), and their constants, all binary32 words.

An entry `R`, `Lh`, `Ll` of the interval `i` satisfies (`lq32EntryOK b2 i`):

* `0 < R ≤ 3/2`; `Lh` a multiple of `2^-16` with `|Lh| ≤ 0.52`, `|Ll| ≤ 2^-17`, `Lh + Ll` within
  `2^-40` of `-log R / L` (`Mathri.Log2.lamB_close`);
* with `R = 1`: `Lh = Ll = 0`, and the interval within `[1 - 9/512, 1 + 5/256]`: there `w = z - 1`,
  exactly;
* otherwise: `|z·R - 1| ≤ 1/256` at both ends, and the interval at least `1/57` away from `1`, so
  that `|log z| ≥ 1/58` there.

`CH + CL` approximates `log_b 2` (`lq32BaseOK`): `1 + 0` in base `2`; in base `e`, `CH` a multiple of
`2^-16` below `1` and `CH + CL` within `2^-40` of `log 2`, so that `k·CH + Lh` is exact.
-/
import Mathri.Log2.P1.Table
import Mathri.Log2.F32.P1.Red

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `wordAbs32` as a rational. -/
def wordAbs32Q (a : ℕ) : ℚ := ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem wordAbs32_eq (a : ℕ) : wordAbs32 a = (wordAbs32Q a : ℝ) := by
  unfold wordAbs32 wordAbs32Q; push_cast; rfl

/-- The ends of the `i`-th interval of `z`. -/
def zLo32 (i : ℕ) : ℚ := wordAbs32Q (wOff32 + i * 2 ^ 16)
def zHi32 (i : ℕ) : ℚ := wordAbs32Q (wOff32 + (i + 1) * 2 ^ 16)

/-- The obligations of the `i`-th entry. -/
def lq32EntryOK (b2 : Bool) (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ zLo32 i) && decide (zHi32 i ≤ 141 / 100) && decide (0 < r) &&
  decide (r ≤ 3 / 2) && (lh * 2 ^ 16).den == 1 && decide (|lh| ≤ 52 / 100) &&
  decide (|ll| ≤ 1 / 2 ^ 17) &&
  decide (|lh + ll - lamLoB b2 20 r| ≤ 1 / 2 ^ 40) &&
  decide (|lh + ll - lamHiB b2 20 r| ≤ 1 / 2 ^ 40) &&
  (if r = 1 then
    decide (lh = 0) && decide (ll = 0) && decide (1 - 9 / 512 ≤ zLo32 i) &&
      decide (zHi32 i ≤ 1 + 5 / 256)
  else
    decide (|zLo32 i * r - 1| ≤ 1 / 256) && decide (|zHi32 i * r - 1| ≤ 1 / 256) &&
    (decide (zHi32 i ≤ 1 - 1 / 57) || decide (1 + 1 / 57 ≤ zLo32 i)))

/-- The three tables: 128 binary32 words each, every word finite, every entry within its
obligations. -/
def lq32TabOK (b2 : Bool) (R Lh Ll : List (BitVec 32)) : Bool :=
  R.length == 128 && Lh.length == 128 && Ll.length == 128 && (List.range 128).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) with
    | some r, some lh, some ll => lq32EntryOK b2 i r lh ll
    | _, _, _ => false

theorem of_toRat32 {v : Binary32} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin32 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- The binary32 word `w` is finite with exact value `q`. -/
def dec32 (w : Nat) (q : ℚ) : Bool :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) == some q

theorem of_dec32 {w : Nat} {q : ℚ} (h : dec32 w q = true) :
    Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary32) = q :=
  of_toRat32 (by simpa [dec32] using h)

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem lq32Tab_spec {b2 : Bool} {R Lh Ll : List (BitVec 32)} (h : lq32TabOK b2 R Lh Ll = true) :
    R.length = 128 ∧ Lh.length = 128 ∧ Ll.length = 128 ∧ ∀ i < 128, ∃ r lh ll : ℚ,
      Fin32 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32) = r ∧
      Fin32 (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32) = lh ∧
      Fin32 (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) = ll ∧
      lq32EntryOK b2 i r lh ll = true := by
  unfold lq32TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  have h' := h4 i hi
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32) with
  | none => rw [ha] at h'; simp at h'
  | some r =>
    cases hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32) with
    | none => rw [ha, hb] at h'; simp at h'
    | some lh =>
      cases hc : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) with
      | none => rw [ha, hb, hc] at h'; simp at h'
      | some ll =>
        rw [ha, hb, hc] at h'
        obtain ⟨f1, v1⟩ := of_toRat32 ha
        obtain ⟨f2, v2⟩ := of_toRat32 hb
        obtain ⟨f3, v3⟩ := of_toRat32 hc
        exact ⟨r, lh, ll, f1, v1, f2, v2, f3, v3, h'⟩

/-- The constants `CH + CL ≈ log_b 2`. -/
def lq32BaseOK (b2 : Bool) (ch cl : ℚ) : Bool :=
  if b2 then decide (ch = 1) && decide (cl = 0)
  else (ch * 2 ^ 16).den == 1 && decide (0 ≤ ch) && decide (ch ≤ 1) && decide (|cl| ≤ 1 / 2 ^ 16) &&
    decide (|ch + cl - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 40) &&
    decide (|ch + cl - Mathri.Real.ln2Hi| ≤ 1 / 2 ^ 40)

/-- What the constants' obligations give. -/
theorem lq32Base_spec {b2 : Bool} {ch cl : ℚ} (h : lq32BaseOK b2 ch cl = true) :
    (∃ n : ℤ, (ch : ℝ) = n / 2 ^ 16) ∧ 0 ≤ (ch : ℝ) ∧ (ch : ℝ) ≤ 1 ∧ |(cl : ℝ)| ≤ 1 / 2 ^ 16 ∧
      |(ch : ℝ) + cl - Real.log 2 / baseL b2| ≤ 1 / 2 ^ 40 := by
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  cases b2
  · simp only [lq32BaseOK, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hd, h0⟩, h1⟩, hc⟩, hm1⟩, hm2⟩ := h
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    refine ⟨⟨(ch * 2 ^ 16).num, ?_⟩, by exact_mod_cast h0, by exact_mod_cast h1,
      by have := cast hc; push_cast at this; exact this, ?_⟩
    · have hq : (((ch * 2 ^ 16).num : ℚ) : ℝ) = ((ch * 2 ^ 16 : ℚ) : ℝ) :=
        congrArg _ ((Rat.den_eq_one_iff _).1 hd)
      push_cast at hq; rw [hq]; field_simp
    · obtain ⟨L1, L2⟩ := Mathri.Real.ln2_mem
      have a1 := cast hm1
      have a2 := cast hm2
      push_cast at a1 a2
      exact abs_sub_le_of_between L1 L2 a1 a2
  · simp only [lq32BaseOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp only [baseL, ↓reduceIte, div_self Mathri.Real.log2_pos.ne']
    refine ⟨⟨2 ^ 16, by push_cast; norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- What an entry's obligations give on real numbers. -/
theorem lq32Entry_spec {b2 : Bool} {i : ℕ} {r lh ll : ℚ} (h : lq32EntryOK b2 i r lh ll = true) :
    (7 / 10 : ℝ) ≤ zLo32 i ∧ (zHi32 i : ℝ) ≤ 141 / 100 ∧ (0 : ℝ) < r ∧ (r : ℝ) ≤ 3 / 2 ∧
      (∃ n : ℤ, (lh : ℝ) = n / 2 ^ 16) ∧ |(lh : ℝ)| ≤ 52 / 100 ∧ |(ll : ℝ)| ≤ 1 / 2 ^ 17 ∧
      |(lh : ℝ) + ll - (-Real.log r / baseL b2)| ≤ 1 / 2 ^ 40 ∧
      (r = 1 → lh = 0 ∧ ll = 0 ∧ ∀ z : ℝ, (zLo32 i : ℝ) ≤ z → z ≤ zHi32 i →
        -(9 / 512) ≤ z - 1 ∧ z - 1 ≤ 5 / 256) ∧
      (r ≠ 1 → ∀ z : ℝ, (zLo32 i : ℝ) ≤ z → z ≤ zHi32 i →
        |z * r - 1| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z)) := by
  unfold lq32EntryOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hr0⟩, hr1⟩, hld⟩, hlh⟩, hll⟩, hm1⟩, hm2⟩, hc⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨by have := cast hz1; push_cast at this; exact this,
    by have := cast hz2; push_cast at this; exact this, hr0',
    by have := cast hr1; push_cast at this; exact this, ?_,
    by have := cast hlh; push_cast at this; exact this,
    by have := cast hll; push_cast at this; exact this, ?_, ?_, ?_⟩
  · refine ⟨(lh * 2 ^ 16).num, ?_⟩
    have hq : (((lh * 2 ^ 16).num : ℚ) : ℝ) = ((lh * 2 ^ 16 : ℚ) : ℝ) :=
      congrArg _ ((Rat.den_eq_one_iff _).1 hld)
    push_cast at hq; rw [hq]; field_simp
  · have := lamB_close (b2 := b2) (d := 20) hr0 hm1 hm2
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
    have hw1' : |(zLo32 i : ℝ) * r - 1| ≤ 1 / 256 := by
      have := cast hw1; push_cast at this; exact this
    have hw2' : |(zHi32 i : ℝ) * r - 1| ≤ 1 / 256 := by
      have := cast hw2; push_cast at this; exact this
    refine ⟨(abs_mul_sub_one_le_ends hr0'.le hz1 hz2).trans (max_le hw1' hw2'), ?_⟩
    rcases hs with hs | hs
    · have := cast hs; push_cast at this; left; linarith
    · have := cast hs; push_cast at this; right; linarith

end Mathri.Log2
