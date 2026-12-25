/-
The tables of the double-double stage of `pow_cr` (`Mathri.Pow.F64.Dd`), as decidable checks and
their consequences on real numbers.

* `ddTabOK T`: the 1024 words of `T` are 256 rows `R, Lh, Ll, L`. The `i`-th row serves the `z` with
  words from `OFF + i·2^44` to `OFF + (i + 1)·2^44`. There `|z·R - 1| ≤ 3/1024`, and `z·R - 1` is a
  multiple of `2^-61`, so a binary64. Either `R = 1` and `Lh = Ll = 0` (around `1`), or `Lh`, a
  multiple of `2^-42` of at least `1.439/256`, and `Ll` add up to `-log2 R` within `2^-94`, and
  `|z - 1| ≥ 1/512`.
* `ddTab4OK T`: `L` is `Lh + Ll` but for `2^-53` of it, and `|z·R - 1| ≤ 29/10000`.
* `ddExpOK T`: the entries of the table of `exp2_p0` are within `2^-90` of `2^(j/256)`, relatively.
  Its own check asks for `2^-64`.
-/
module

public import Mathri.Log2.Table
public import Mathri.Exp2.F64.Table
import Mathri.F64.Bits
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.F64 FloatLib.Floats
open Mathri.Log2 (wordAbsQ wordAbs_eq wOff lamLo lamHi lam_close of_toRat? abs_mul_sub_one_le_ends)
open Mathri.Exp2 (tabW)

set_option exponentiation.threshold 50000

/-- The bottom and the top of the `i`-th cell of `z`. -/
def cLo (i : ℕ) : ℚ := wordAbsQ (wOff + i * 2 ^ 44)
def cHi (i : ℕ) : ℚ := wordAbsQ (wOff + (i + 1) * 2 ^ 44)

/-- The obligations of the `i`-th row. -/
def ddRowOK (i : ℕ) (r lh ll : ℚ) : Bool :=
  decide (7 / 10 ≤ cLo i) && decide (cHi i ≤ 141 / 100) && decide (0 < r) &&
  ((decide (1 ≤ cLo i) && (r * 2 ^ 9).den == 1) || (r * 2 ^ 8).den == 1) &&
  decide (|cLo i * r - 1| ≤ 3 / 1024) && decide (|cHi i * r - 1| ≤ 3 / 1024) &&
  ((r == 1 && lh == 0 && ll == 0) ||
    ((lh * 2 ^ 42).den == 1 && decide (1439 / 256000 ≤ |lh|) && decide (|lh| ≤ 52 / 100) &&
      decide (|ll| ≤ 1 / 2 ^ 43) && (decide (cHi i ≤ 1 - 1 / 512) || decide (1 + 1 / 512 ≤ cLo i)) &&
      decide (|lh + ll - lamLo 41 r| ≤ 1 / 2 ^ 94) && decide (|lh + ll - lamHi 41 r| ≤ 1 / 2 ^ 94)))

/-- The table of the logarithm: 256 rows of four words, the last checked by
`ddTab4OK`. -/
def ddTabOK (T : List (BitVec 64)) : Bool :=
  T.length == 1024 && (List.range 256).all fun i =>
    match ExecFloat.Binary.toRat? (tabW T (4 * i)), ExecFloat.Binary.toRat? (tabW T (4 * i + 1)),
      ExecFloat.Binary.toRat? (tabW T (4 * i + 2)) with
    | some r, some lh, some ll => ddRowOK i r lh ll
    | _, _, _ => false

private theorem int_of_den {q : ℚ} {G : ℕ} (h : (q * 2 ^ G).den = 1) : ∃ n : ℤ, (q : ℝ) = n / 2 ^ G := by
  refine ⟨(q * 2 ^ G).num, ?_⟩
  have hq : (((q * 2 ^ G).num : ℚ) : ℝ) = ((q * 2 ^ G : ℚ) : ℝ) :=
    congrArg _ ((Rat.den_eq_one_iff _).1 h)
  push_cast at hq; rw [hq]; field_simp

/-- What a row gives. -/
structure Row (i : ℕ) (R Lh Ll : Binary64) : Prop where
  fR : Fin64 R
  fh : Fin64 Lh
  fl : Fin64 Ll
  lo : (7 / 10 : ℝ) ≤ cLo i
  hi : (cHi i : ℝ) ≤ 141 / 100
  pos : 0 < val R
  grid : (1 ≤ (cLo i : ℝ) ∧ ∃ n : ℤ, val R = n / 2 ^ 9) ∨ ∃ n : ℤ, val R = n / 2 ^ 8
  red : ∀ z : ℝ, (cLo i : ℝ) ≤ z → z ≤ cHi i → |z * val R - 1| ≤ 3 / 1024
  row : (val R = 1 ∧ val Lh = 0 ∧ val Ll = 0) ∨
    ((∃ n : ℤ, val Lh = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |val Lh| ∧ |val Lh| ≤ 52 / 100 ∧
      |val Ll| ≤ 1 / 2 ^ 43 ∧ ((cHi i : ℝ) ≤ 1 - 1 / 512 ∨ 1 + 1 / 512 ≤ (cLo i : ℝ)) ∧
      |val Lh + val Ll - (-Real.log (val R) / Real.log 2)| ≤ 1 / 2 ^ 94)

theorem ddTab_spec {T : List (BitVec 64)} (h : ddTabOK T = true) :
    T.length = 1024 ∧ ∀ i < 256, Row i (tabW T (4 * i)) (tabW T (4 * i + 1)) (tabW T (4 * i + 2)) := by
  unfold ddTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h' := h.2 i hi
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  cases ha : ExecFloat.Binary.toRat? (tabW T (4 * i)) with
  | none => rw [ha] at h'; simp at h'
  | some r =>
  cases hb : ExecFloat.Binary.toRat? (tabW T (4 * i + 1)) with
  | none => rw [ha, hb] at h'; simp at h'
  | some lh =>
  cases hc : ExecFloat.Binary.toRat? (tabW T (4 * i + 2)) with
  | none => rw [ha, hb, hc] at h'; simp at h'
  | some ll =>
  rw [ha, hb, hc] at h'
  obtain ⟨f1, v1⟩ := of_toRat? ha
  obtain ⟨f2, v2⟩ := of_toRat? hb
  obtain ⟨f3, v3⟩ := of_toRat? hc
  simp only [ddRowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, r0⟩, g⟩, w1⟩, w2⟩, e⟩ := h'
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  refine ⟨f1, f2, f3, by simpa using cast z1, by simpa using cast z2, by rw [v1]; exact r0', ?_, ?_, ?_⟩
  · rw [v1]
    rcases g with ⟨g1, g2⟩ | g
    · exact .inl ⟨by simpa using cast g1, int_of_den g2⟩
    · exact .inr (int_of_den g)
  · intro z h1 h2
    rw [v1]
    refine (abs_mul_sub_one_le_ends r0'.le h1 h2).trans (max_le ?_ ?_)
    · have := cast w1; push_cast at this; exact this
    · have := cast w2; push_cast at this; exact this
  · rw [v1, v2, v3]
    rcases e with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
    · exact .inl ⟨by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num⟩
    · refine .inr ⟨int_of_den e1, ?_, ?_, ?_, ?_, ?_⟩
      · have := cast e2; push_cast at this; exact this
      · have := cast e3; push_cast at this; exact this
      · have := cast e4; push_cast at this; exact this
      · rcases e5 with e5 | e5
        · left; have := cast e5; push_cast at this; exact this
        · right; have := cast e5; push_cast at this; exact this
      · have := lam_close r0 e6 e7; push_cast at this; exact this

/-- The last word of each row: `Lh + Ll`, rounded. -/
def ddTab4OK (T : List (BitVec 64)) : Bool :=
  (List.range 256).all fun i =>
    match ExecFloat.Binary.toRat? (tabW T (4 * i + 1)), ExecFloat.Binary.toRat? (tabW T (4 * i + 2)),
      ExecFloat.Binary.toRat? (tabW T (4 * i + 3)), ExecFloat.Binary.toRat? (tabW T (4 * i)) with
    | some lh, some ll, some l, some r => decide (|l - (lh + ll)| * 2 ^ 53 ≤ |lh + ll|) && decide (0 < r) &&
      decide (|cLo i * r - 1| ≤ 29 / 10000) && decide (|cHi i * r - 1| ≤ 29 / 10000)
    | _, _, _, _ => false

theorem ddTab4_spec {T : List (BitVec 64)} (h : ddTab4OK T = true) {i : ℕ} (hi : i < 256) :
    Fin64 (tabW T (4 * i + 3)) ∧
      |val (tabW T (4 * i + 3)) - (val (tabW T (4 * i + 1)) + val (tabW T (4 * i + 2)))| ≤
        1 / 2 ^ 53 * |val (tabW T (4 * i + 1)) + val (tabW T (4 * i + 2))| ∧
      ∀ z : ℝ, (cLo i : ℝ) ≤ z → z ≤ cHi i → |z * val (tabW T (4 * i)) - 1| ≤ 29 / 10000 := by
  unfold ddTab4OK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h i hi
  cases ha : ExecFloat.Binary.toRat? (tabW T (4 * i + 1)) with
  | none => rw [ha] at h'; simp at h'
  | some a =>
  cases hb : ExecFloat.Binary.toRat? (tabW T (4 * i + 2)) with
  | none => rw [ha, hb] at h'; simp at h'
  | some b =>
  cases hc : ExecFloat.Binary.toRat? (tabW T (4 * i + 3)) with
  | none => rw [ha, hb, hc] at h'; simp at h'
  | some c =>
  cases hd : ExecFloat.Binary.toRat? (tabW T (4 * i)) with
  | none => rw [ha, hb, hc, hd] at h'; simp at h'
  | some r =>
  rw [ha, hb, hc, hd] at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h1, r0⟩, w1⟩, w2⟩ := h'
  obtain ⟨-, v1⟩ := of_toRat? ha
  obtain ⟨-, v2⟩ := of_toRat? hb
  obtain ⟨f3, v3⟩ := of_toRat? hc
  obtain ⟨-, v4⟩ := of_toRat? hd
  refine ⟨f3, ?_, fun z z1 z2 => ?_⟩
  · rw [v1, v2, v3]
    have this : |(c : ℝ) - (a + b)| * 2 ^ 53 ≤ |(a : ℝ) + b| := by exact_mod_cast h1
    linarith only [this]
  · rw [v4]
    have r0' : (0 : ℝ) < r := by exact_mod_cast r0
    refine (abs_mul_sub_one_le_ends r0'.le z1 z2).trans (max_le ?_ ?_)
    · have := (Rat.cast_le (K := ℝ)).2 w1; push_cast at this; exact this
    · have := (Rat.cast_le (K := ℝ)).2 w2; push_cast at this; exact this

/-- The table of `2^(j/256)` as `h·(1 + t)`, to `2^-90`. -/
def ddExpOK (T : List (BitVec 64)) : Bool :=
  (List.range 256).all fun j =>
    match ExecFloat.Binary.toRat? (tabW T (2 * j)), ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) with
    | some h, some t => decide (0 ≤ h * (1 + t)) &&
        decide ((h * (1 + t) * (1 - 1 / 2 ^ 90)) ^ 256 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (h * (1 + t) * (1 + 1 / 2 ^ 90)) ^ 256)
    | _, _ => false

theorem ddExp_spec {T : List (BitVec 64)} (h : ddExpOK T = true) {j : ℕ} (hj : j < 256) :
    |val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤
      val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 90 := by
  unfold ddExpOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h j hj
  cases ha : ExecFloat.Binary.toRat? (tabW T (2 * j)) with
  | none => rw [ha] at h'; simp at h'
  | some a =>
  cases hb : ExecFloat.Binary.toRat? (tabW T (2 * j + 1)) with
  | none => rw [ha, hb] at h'; simp at h'
  | some b =>
  rw [ha, hb] at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨h0, h1⟩, h2⟩ := h'
  rw [(of_toRat? ha).2, (of_toRat? hb).2]
  have h0' : (0 : ℝ) ≤ (a : ℝ) * (1 + b) := by exact_mod_cast h0
  have h1' : ((a : ℝ) * (1 + b) * (1 - 1 / 2 ^ 90)) ^ 256 ≤ 2 ^ j := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have h2' : (2 : ℝ) ^ j ≤ ((a : ℝ) * (1 + b) * (1 + 1 / 2 ^ 90)) ^ 256 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 256) (by norm_num)
    (by positivity) h1' h2'
  push_cast at l r
  rw [abs_le]; constructor <;> linarith only [l, r]

end Mathri.Pow.F64.Dd
