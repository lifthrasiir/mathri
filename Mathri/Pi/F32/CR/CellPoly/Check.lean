/-
The checks of one CellPoly `sinpif` or `cospif` instance besides the polynomial's accuracy and the
listed inputs (`Mathri.Pi.pcNearOK`), and what they mean:

* the **hard inputs** `(w, ys)` (signed words): the kernel's result in the mode `m` is the
  binary64 word `ys[modeIx m]` (`pcHardEval`, by evaluation), whose magnitude lies in the cell of
  `|f(x)|`, at an end of it only where the mode rounds like the interior for the sign of `x`
  (`pcHardOK`, `pcInCellS`);
* the **exceptions** `(w, z)`: `|z|` strictly inside the cell of `|f(x)|`, `x` in the domain of the
  axiom (`pcExcOK`), and `z` with the sign that the program's sign word gives (`pcExcSgn`);
* the words whose rational check is skipped have both signs among the hard inputs and the
  exceptions (`pcSkipOK`); the listed inputs of `sinpif` are no tiny inputs (`pcNoTiny`).

The kernel at `x` and at `|x|` is the same (`pcR_abs`): only `|x|` enters the reduction.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Fn
public import Mathri.F32.CellNeg
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The reduced argument: `cospi`'s or `sinpi`'s. -/
def pcR (cos : Bool) (m : Mode) (x : Binary32) : Binary64 := if cos then pcRC m x else pcRS m x

/-- The sign word: `cospi`'s or `sinpi`'s. -/
def pcSg (cos : Bool) (m : Mode) (x : Binary32) : BitVec 32 :=
  if cos then pcSgC m x else pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `|z|` strictly inside the cell `n`, at most the largest binary32. -/
def pcInCellAbs (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) && decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- A nonzero `z` whose magnitude lies in the cell `n`, at its lower end only if `m` rounds a value
of the sign of `z` toward zero in magnitude, at its upper end only if away. -/
def pcInCellSgn (m : Mode) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (q ≠ 0) &&
    (decide (g25Q n < |q|) || (decide (g25Q n = |q|) && F32.towardZeroMag m (decide (q < 0)))) &&
    (decide (|q| < g25Q (n + 1)) ||
      (decide (|q| = g25Q (n + 1)) && F32.awayMag m (decide (q < 0)))) &&
    decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- The hard inputs `(w, ys)` against the cells of `near`: `ys` holds the words of the program's
binary64 (with its sign) in the six modes. -/
def pcHardOK (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => allModes.all fun m => pcInCellSgn m n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- The program's binary64 at the hard inputs in the mode `m`, by evaluation. -/
def pcHardEval (cos : Bool) (m : Mode) (P : PCPoly) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    decide (pcSigned (pcSg cos m (ExecFloat.Binary.ofNatBits p.1))
      (pcKer m (f64w P.c) (P.cs.map f64w) (pcR cos m (ExecFloat.Binary.ofNatBits p.1))) =
        f64w (p.2.getD (modeIx m) 0))

/-- The binary32 of the word `w` is finite, with `lo ≤ |x| < 2^22` and `2x` no integer; `lo` is a
binary32 word. -/
def pcDom (lo w : ℕ) : Bool :=
  decide (w < 2 ^ 32) && decide (lo ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x4a800000) &&
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | some q => (2 * q).den != 1
  | none => false

/-- The exceptions: in the domain, listed in `near` with a cell that holds `|z|`, and `z` negative
exactly when its word has the sign bit. -/
def pcExcOK (lo : ℕ) (near E : List (ℕ × ℕ)) : Bool :=
  E.all fun p => pcDom lo p.1 &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => pcInCellAbs n (f64w p.2) &&
        match ExecFloat.Binary.toRat? (f64w p.2) with
        | some q => decide (q < 0 ↔ 2 ^ 63 ≤ p.2)
        | none => false
    | none => false

/-- The exceptions' `z` carry the sign word of the program in the mode `m`. -/
def pcExcSgn (cos : Bool) (m : Mode) (E : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (pcSg cos m (ExecFloat.Binary.ofNatBits p.1) =
    if 2 ^ 63 ≤ p.2 then 1#32 else 0#32)

/-- Every skipped word has both signs in `HE`. -/
def pcSkipOK (skip HE : List ℕ) : Bool :=
  skip.all fun a => HE.contains a && HE.contains (a + 2 ^ 31)

/-- No listed input lies below `2^-29`. -/
def pcNoTiny (near : List (ℕ × ℕ)) : Bool := near.all fun p => decide (0x31000000 ≤ p.1)

/-! ## Their meaning -/

theorem pcA_abs (m : Mode) (x : Binary32) : pcA m (ExecFloat.Binary.abs x) = pcA m x := by
  have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs (ExecFloat.Binary.abs x)) =
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) := by
    rw [F32.toNatBits_abs32, F32.toNatBits_abs32]; exact Nat.mod_mod _ _
  unfold pcA
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs (ExecFloat.Binary.abs x)), e,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- The binary32 of the word of `|x|` is `|x|`. -/
theorem ofNatBits_abs (x : Binary32) :
    (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) : Binary32) =
      ExecFloat.Binary.abs x := by
  rw [← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]

theorem pcR_abs (cos : Bool) (m : Mode) (x : Binary32) :
    pcR cos m (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31)) =
      pcR cos m x := by
  rw [ofNatBits_abs]
  cases cos <;> simp only [pcR, pcRC, pcRS, pcV, pcU, pcS, pcA_abs, Bool.false_eq_true, ite_false,
    ite_true]

theorem pcInCellAbs_spec {n : ℕ} {z : Binary64} (h : pcInCellAbs n z = true) :
    Fin64 z ∧ F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧ |val z| ≤ F32.maxR := by
  unfold pcInCellAbs at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have r1 := (Rat.cast_lt (K := ℝ)).2 h1
    have r2 := (Rat.cast_lt (K := ℝ)).2 h2
    have r3 := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at r1 r2 r3
    rw [g25Q_eq] at r1 r2
    refine ⟨hf, ?_, ?_, ?_⟩
    · rw [hv]; exact r1
    · rw [hv]; exact r2
    · rw [hv, F32.maxR, F32.posMax_eq,
        show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact r3

theorem pcInCellSgn_spec {m : Mode} {n : ℕ} {z : Binary64} (h : pcInCellSgn m n z = true) :
    Fin64 z ∧ val z ≠ 0 ∧ F32.g25 n ≤ |val z| ∧ |val z| ≤ F32.g25 (n + 1) ∧
      (F32.g25 n = |val z| → F32.towardZeroMag m (decide (val z < 0)) = true) ∧
      (|val z| = F32.g25 (n + 1) → F32.awayMag m (decide (val z < 0)) = true) ∧
      |val z| ≤ F32.maxR := by
  unfold pcInCellSgn at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have hd : decide (val z < 0) = decide (q < 0) := by
      rw [hv]; exact decide_eq_decide.2 Rat.cast_lt_zero
    have c1 : ∀ a b : ℚ, ((a : ℝ) < b ↔ a < b) := fun a b => Rat.cast_lt
    have c2 : ∀ a b : ℚ, ((a : ℝ) = b ↔ a = b) := fun a b => Rat.cast_inj
    rw [hd, hv, ← g25Q_eq, ← g25Q_eq, ← Rat.cast_abs]
    refine ⟨hf, by exact_mod_cast h0, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact ((c1 _ _).2 h1).le
      · exact ((c2 _ _).2 h1.1).le
    · rcases h2 with h2 | h2
      · exact ((c1 _ _).2 h2).le
      · exact ((c2 _ _).2 h2.1).le
    · intro he
      rcases h1 with h1 | h1
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h1)
      · exact h1.2
    · intro he
      rcases h2 with h2 | h2
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h2)
      · exact h2.2
    · rw [F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num, Rat.cast_abs]; exact this

/-- The kernel's result with its sign. -/
theorem pcSigned_spec (sg : BitVec 32) {y : Binary64} (hy : Fin64 y) :
    Fin64 (pcSigned sg y) ∧
      val (pcSigned sg y) = (if sg = 1#32 then -1 else 1) * val y := by
  unfold pcSigned
  split_ifs
  · exact ⟨neg_fin hy, by rw [val_neg hy]; ring⟩
  · exact ⟨hy, by ring⟩

/-- What `pcDom` gives about `x`. -/
theorem pcDom_spec {lo : ℕ} {x : Binary32} (h : pcDom lo (ExecFloat.Binary.toNatBits x) = true) :
    F32.Fin32 x ∧ lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4a800000 ∧ ∀ k : ℤ, 2 * F32.val x ≠ k := by
  unfold pcDom at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  generalize hq : ExecFloat.Binary.toRat? x = o at h3
  cases o with
  | none => exact absurd h3 (by simp)
  | some q =>
    have hf : F32.Fin32 x :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel x) hq
    have hv : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, h1, h2, fun k hk => ?_⟩
    rw [hv] at hk
    have : 2 * q = k := by exact_mod_cast hk
    simp only [this, Rat.den_intCast] at h3
    simp at h3

/-- A listed pair's facts, through `List.all`. -/
theorem all_mem {α : Type} {l : List α} {f : α → Bool} (h : l.all f = true) {a : α} (ha : a ∈ l) :
    f a = true := by
  rw [List.all_eq_true] at h; exact h a ha

end Mathri.Pi
