/-
The tables of the FMA-free binary32 `log2f_p1` and `logf_p1` (`Mathri.Log2.F32.P1.NoFma.Fn`), and
the obligations of an instance (`LQN32Inst`).

The interval `i` has its point `c` (`lqnC i`): `1` on the seven intervals `72..78` around `1`,
elsewhere the midpoint, the binary32 of word `OFF + i·2^16 + 2^15`. An entry `R`, `Lh`, `Ll` of
the interval `i` satisfies (`lqn32EntryOK b2 i`):

* the obligations of `p1`'s entries (`Mathri.Log2.lq32EntryOK`) for `1/c` in place of `R`: `Lh` a
  multiple of `2^-16`, `Lh + Ll` within `2^-40` of `log c / L`, `|z/c - 1| ≤ 1/256` off the
  intervals around `1`, which lie at least `1/57` away from `1`;
* `R = 1` where `c = 1`; elsewhere `c ≠ 1`, `|c·R - 1| ≤ 2^-24`, and `|z/c - 1|` at most a fifth
  of a lower bound of `|log z|` on the interval (`lqnD`).

The constants are those of `p1` (`LQ32Inst`), with `C0 = C0h + C0l` in base `2`, `C0h` a multiple
of `2^-4` at most `1.44` (so that `C0h·L ≤ 1`) and `|C0l| ≤ 2^-7` (`lqnSplitOK`), and `C0 = 1` in
base `e`.
-/
module

public import Mathri.Log2.F32.P1.Kernel
public import Mathri.Log2.F32.P1.NoFma.Fn
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The intervals around `1`, where `c = 1`. -/
def lqnOne (i : ℕ) : Bool := decide (72 ≤ i) && decide (i < 79)

/-- The word of `c` on the interval `i`. -/
def lqnCword (i : ℕ) : ℕ := if lqnOne i then wOne32 else wOff32 + i * 2 ^ 16 + 2 ^ 15

/-- `c` on the interval `i`. -/
def lqnC (i : ℕ) : ℚ := wordAbs32Q (lqnCword i)

/-- A lower bound of `|log z|` on the interval `i`, off `1`: `1 - z` below `1`, `1 - 1/z` above. -/
def lqnD (i : ℕ) : ℚ :=
  if zHi32 i ≤ 1 then 1 - zHi32 i else if 1 ≤ zLo32 i then 1 - 1 / zLo32 i else 0

/-- The obligations of the `i`-th entry. -/
def lqn32EntryOK (b2 : Bool) (i : ℕ) (r lh ll : ℚ) : Bool :=
  lq32EntryOK b2 i (1 / lqnC i) lh ll &&
    (if lqnOne i then decide (r = 1)
    else decide (lqnC i ≠ 1) && decide (|lqnC i * r - 1| ≤ 1 / 2 ^ 24) &&
      decide (|zLo32 i * (1 / lqnC i) - 1| ≤ lqnD i / 5) &&
      decide (|zHi32 i * (1 / lqnC i) - 1| ≤ lqnD i / 5))

/-- The three tables: 128 binary32 words each, every word finite, every entry within its
obligations. -/
def lqn32TabOK (b2 : Bool) (R Lh Ll : List (BitVec 32)) : Bool :=
  R.length == 128 && Lh.length == 128 && Ll.length == 128 && (List.range 128).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) with
    | some r, some lh, some ll => lqn32EntryOK b2 i r lh ll
    | _, _, _ => false

private theorem of_toRat32' {v : Binary32} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin32 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- The table words at `i < 128`: finite, with values satisfying the entry's obligations. -/
theorem lqn32Tab_spec {b2 : Bool} {R Lh Ll : List (BitVec 32)} (h : lqn32TabOK b2 R Lh Ll = true) :
    R.length = 128 ∧ Lh.length = 128 ∧ Ll.length = 128 ∧ ∀ i < 128, ∃ r lh ll : ℚ,
      Fin32 (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (R.getD i 0).toNat : Binary32) = r ∧
      Fin32 (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (Lh.getD i 0).toNat : Binary32) = lh ∧
      Fin32 (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (Ll.getD i 0).toNat : Binary32) = ll ∧
      lqn32EntryOK b2 i r lh ll = true := by
  unfold lqn32TabOK at h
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
        obtain ⟨f1, v1⟩ := of_toRat32' ha
        obtain ⟨f2, v2⟩ := of_toRat32' hb
        obtain ⟨f3, v3⟩ := of_toRat32' hc
        exact ⟨r, lh, ll, f1, v1, f2, v2, f3, v3, h'⟩

/-- What an entry's obligations give on real numbers, beyond `lq32Entry_spec` of `1/c`. -/
theorem lqn32Entry_r {b2 : Bool} {i : ℕ} {r lh ll : ℚ} (h : lqn32EntryOK b2 i r lh ll = true) :
    lq32EntryOK b2 i (1 / lqnC i) lh ll = true ∧ (lqnOne i = true → r = 1) ∧
      (lqnOne i = false → 1 / lqnC i ≠ 1 ∧ |(lqnC i : ℝ) * r - 1| ≤ 1 / 2 ^ 24 ∧
        ∀ z : ℝ, (zLo32 i : ℝ) ≤ z → z ≤ zHi32 i → |z * (1 / lqnC i) - 1| ≤ |Real.log z| / 5) := by
  unfold lqn32EntryOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  refine ⟨h1, fun ho => ?_, fun ho => ?_⟩
  · simpa [ho] using h2
  simp only [ho, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨hc1, hr⟩, he1⟩, he2⟩ := h2
  have hr' := cast hr; push_cast at hr'
  refine ⟨fun h => hc1 ?_, hr', fun z hz1 hz2 => ?_⟩
  · have := (div_eq_one_iff_eq (fun h0 => by rw [h0] at h; simp at h)).1 h; exact this.symm
  obtain ⟨hzl, -, hc0, -⟩ := lq32Entry_spec h1
  have hc0' : (0 : ℝ) ≤ 1 / (lqnC i : ℝ) := by push_cast at hc0; exact hc0.le
  have e1 := cast he1; have e2 := cast he2
  push_cast at e1 e2
  have hz0 : (0 : ℝ) < z := by linarith
  have hm := (abs_mul_sub_one_le_ends hc0' hz1 hz2).trans (max_le e1 e2)
  refine hm.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hz0
  unfold lqnD
  split
  · rename_i hh
    have hh' : (zHi32 i : ℝ) ≤ 1 := by exact_mod_cast hh
    push_cast
    rw [abs_of_nonpos (by linarith)]; linarith
  · split
    · rename_i _ hh
      have hh' : (1 : ℝ) ≤ zLo32 i := by exact_mod_cast hh
      push_cast
      have hz1' : (1 : ℝ) ≤ z := hh'.trans hz1
      have h3 : 1 / z ≤ 1 / (zLo32 i : ℝ) := one_div_le_one_div_of_le (by linarith) hz1
      have h4 : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz1'
      rw [abs_of_nonneg (by linarith)]; linarith
    · push_cast; exact abs_nonneg _

/-- The split of `C0` in base `2` (`C0h` a multiple of `2^-4`, at most `2`), and `C0 = 1` in base
`e`. -/
def lqnSplitOK (b2 : Bool) (c0 c0h c0l : ℚ) : Bool :=
  if b2 then decide (c0h + c0l = c0) && (c0h * 2 ^ 4).den == 1 && decide (|c0h| ≤ 36 / 25) &&
    decide (|c0l| ≤ 1 / 2 ^ 7)
  else decide (c0 = 1)

/-- The table of the words of `c`: `lqnCword i` at `i`. -/
def lqnCTabOK (C : List (BitVec 32)) : Bool :=
  C.length == 128 && (List.range 128).all fun i => (C.getD i 0).toNat == lqnCword i

/-- The obligations of an instance: those of `p1`'s constants, and the new tables. -/
structure LQN32Inst (b2 : Bool) (N : LQN32Words) (ch cl c0 c1 c2 c3 c0h c0l : ℚ) : Prop where
  base : LQ32Inst b2 N.P ch cl c0 c1 c2 c3
  hb : N.b2 = b2
  dec : (F32.decodes N.c0h c0h && F32.decodes N.c0l c0l) = true
  split : lqnSplitOK b2 c0 c0h c0l = true
  tab : lqn32TabOK b2 N.R N.Lh N.Ll = true
  ctab : lqnCTabOK N.C = true

end Mathri.Log2
