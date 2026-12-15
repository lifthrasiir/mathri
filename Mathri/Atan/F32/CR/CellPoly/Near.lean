/-
The checks of `mathri_atanf_cr` at the inputs the axiom lists (`Mathri.TMD.atanfCellNear`), on
the word `w` of `a = |x|`:

* `acpNearOK`: the kernel's exact value `Qx` (`Mathri.Atan.acpQX`), widened by the kernel's error
  bound (`acpKer_spec`), lies strictly inside the listed cell; in `ℚ`, so the kernel decides it.
  It skips a word whose both signs are covered otherwise (`acpSkip`): by an exception, or by a
  hard input for `x > 0` and an exception for `x < 0`;
* `acpExcOK`: an exception's binary64 has the sign of `x` and its magnitude in the cell;
* `acpHardOK`, `acpHardEval`: at a hard input (`x > 0`) the kernel's result, evaluated in each
  mode, lies in the cell, or at an end of it that the mode rounds to as it rounds the inside
  (`acpInCellM`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Err
import Mathri.F32.Cell

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `P` in `ℚ`. -/
def acpPolyQ (c2 c4 c6 h : ℚ) : ℚ := h * h * (c2 + h * h * (c4 + h * h * c6))

/-- The table's entry `i` in `ℚ` (`0` for a word that is not finite). -/
def acpTQ (W : ACPWords) (i : ℕ) : ℚ :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64)).getD 0

/-- `acpQX` in `ℚ`. -/
def acpQQ (W : ACPWords) (c2 c4 c6 : ℚ) (w : ℕ) : ℚ :=
  acpTQ W (acpIx w) + acpHQ w * (1 + acpPolyQ c2 c4 c6 (acpHQ w))

/-- `acpK` in `ℚ`. -/
def acpKQ (w : ℕ) : ℚ := if w < 0x3c800000 then 0 else 31 / 10 / 2 ^ 52

/-- The check of one listed word `w` with the cell `n`. -/
def acpNearOK1 (W : ACPWords) (c2 c4 c6 : ℚ) (w n : ℕ) : Bool :=
  let Q := acpQQ W c2 c4 c6 w
  let B := (1 + 1 / 256) / 2 ^ 52 * |Q| + acpKQ w * |acpHQ w|
  decide (g25Q n < Q - B) && decide (Q + B < g25Q (n + 1))

/-- A listed word that needs no check: both signs are exceptions, or `x > 0` is a hard input and
`x < 0` an exception. -/
def acpSkip (E : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) (w : ℕ) : Bool :=
  ((hard.map Prod.fst).contains w || (E.map Prod.fst).contains w) &&
    (E.map Prod.fst).contains (w + 2 ^ 31)

/-- Every listed word that is not skipped passes. -/
def acpNearOK (W : ACPWords) (c2 c4 c6 : ℚ) (E near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) :
    Bool :=
  near.all fun p => acpSkip E hard p.1 || acpNearOK1 W c2 c4 c6 p.1 p.2

/-- A binary64 of the sign `neg` whose magnitude lies strictly inside the cell `n`, at most the
largest binary32. -/
def acpInCellS (neg : Bool) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => (if neg then decide (q < 0) else decide (0 < q)) && decide (g25Q n < |q|) &&
      decide (|q| < g25Q (n + 1)) && decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every exception `(u, z)`: `u` a word of `±[2^-12, ∞)`, its magnitude listed in `near` with a
cell `n` that holds `|z|`, `z` of the sign of `u`. -/
def acpExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) && decide (0x39800000 ≤ p.1 % 2 ^ 31) &&
    decide (p.1 % 2 ^ 31 < 0x7f800000) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => acpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false

/-- A positive binary64 that rounds in the mode `m` as the inside of the cell `n` does: inside it,
or at an end that `m` rounds to it as it rounds the inside: the lower end rounding down or toward
zero, or being the point the mode selects (`F32.cellSel`); the upper end likewise. Unlike
`cpInCellM`, it admits a binary32 lower end in round-to-nearest. -/
def acpInCellM (m : Mode) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (0 < q) && decide (g25Q n < g25Q (n + 1)) &&
    (decide (g25Q n < q) ||
      decide (g25Q n = q ∧ (m = .down ∨ m = .towardZero ∨ F32.cellSel m n = n))) &&
    (decide (q < g25Q (n + 1)) ||
      decide (q = g25Q (n + 1) ∧ (m = .up ∨ m = .away ∨ F32.cellSel m n = n + 1))) &&
    decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every hard input `(w, ys)`: a word of `[2^-12, ∞)`, listed in `near` with a cell `n` such
that the binary64 word of `ys` at `modeIx m` rounds in each mode `m` as the cell does
(`acpInCellM`). -/
def acpHardOK (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (0x39800000 ≤ p.1) && decide (p.1 < 0x7f800000) &&
    match near.lookup p.1 with
    | some n => allModes.all fun m => acpInCellM m n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- At every hard input `(w, ys)` the kernel's result in the mode `m` is the word of `ys` at
`modeIx m`: a check by evaluation. -/
def acpHardEval (m : Mode) (W : ACPWords) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    decide (acpKerM m W (BitVec.ofNat 32 p.1) = f64w (p.2.getD (modeIx m) 0))

/-! ## Their meaning -/

theorem acpTQ_eq {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d) {i : ℕ}
    (hi : i ≤ 193) :
    ((acpTQ W i : ℚ) : ℝ) = val (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64) := by
  have hT := hI.T
  simp only [acpTOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hT
  have h := hT.2 i (by omega)
  unfold acpTQ
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v =>
    rw [Option.getD_some]
    exact (ExecFloat.Binary.toReal_of_toRat?_eq_some hv).symm

theorem acpQQ_eq {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d) (w : ℕ) :
    ((acpQQ W c2 c4 c6 w : ℚ) : ℝ) = acpQX W c2 c4 c6 w := by
  have hix : acpIx w ≤ 193 := by unfold acpIx; split_ifs <;> omega
  unfold acpQQ acpQX acpPolyQ acpPolyR
  push_cast
  rw [acpTQ_eq hI hix]; rfl

/-- **A listed word that passes**: a real within the kernel's error bound of `Qx` lies in the
cell `n`. -/
theorem acpNearOK_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (hok : acpNearOK W c2 c4 c6 E near hard = true) {w n : ℕ} (hl : (w, n) ∈ near)
    (hs : acpSkip E hard w = false) {y : ℝ}
    (hy : |y - acpQX W c2 c4 c6 w| ≤
      (1 + 1 / 256) / 2 ^ 52 * |acpQX W c2 c4 c6 w| + acpK w * |(acpHQ w : ℝ)|) :
    F32.g25 n < y ∧ y < F32.g25 (n + 1) := by
  have h1 := List.all_eq_true.1 hok _ hl
  simp only [hs, Bool.false_or] at h1
  unfold acpNearOK1 at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨c1', c2'⟩ := h1
  have r1 := (Rat.cast_lt (K := ℝ)).2 c1'
  have r2 := (Rat.cast_lt (K := ℝ)).2 c2'
  have hK : ((acpKQ w : ℚ) : ℝ) = acpK w := by
    unfold acpKQ acpK; split_ifs <;> push_cast <;> rfl
  push_cast at r1 r2
  rw [acpQQ_eq hI, hK, g25Q_eq] at r1 r2
  obtain ⟨a, b⟩ := abs_le.1 hy
  constructor <;> linarith only [a, b, r1, r2]

/-- **A hard input's result** rounds in `m` as the inside of the cell `n`. -/
theorem acpInCellM_spec {m : Mode} {n : ℕ} {z : Binary64} (h : acpInCellM m n z = true) :
    Fin64 z ∧ 0 < val z ∧ val z ≤ F32.maxR ∧
      Model.roundAt F32.fmt (val z) m = F32.g25 (F32.cellSel m n) := by
  unfold acpInCellM at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, hc⟩, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have hc' : F32.g25 n < F32.g25 (n + 1) := by
      rw [← g25Q_eq, ← g25Q_eq]; exact_mod_cast hc
    -- the point the mode selects is a fixed point of the rounding
    obtain ⟨a, ha1, ha2⟩ : ∃ a, F32.g25 n < a ∧ a < F32.g25 (n + 1) :=
      ⟨(F32.g25 n + F32.g25 (n + 1)) / 2, by linarith only [hc'], by linarith only [hc']⟩
    have ha := F32.roundAt_cell m n ha1 ha2
    have hfix : Model.roundAt F32.fmt (F32.g25 (F32.cellSel m n)) m = F32.g25 (F32.cellSel m n) := by
      rw [← ha]
      exact Model.roundAt_of_genericFormat F32.fmt (Model.genericFormat_roundAt F32.fmt a m) m
    refine ⟨hf, by rw [hv]; exact_mod_cast h0, ?_, ?_⟩
    · rw [hv, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this
    rw [hv]
    rcases h1 with h1 | ⟨e1, hm1⟩
    · have r1 : F32.g25 n < (q : ℝ) := by rw [← g25Q_eq]; exact_mod_cast h1
      rcases h2 with h2 | ⟨e2, hm2⟩
      · have r2 : (q : ℝ) < F32.g25 (n + 1) := by rw [← g25Q_eq]; exact_mod_cast h2
        exact F32.roundAt_cell m n r1 r2
      · have r2 : (q : ℝ) = F32.g25 (n + 1) := by rw [← g25Q_eq]; exact_mod_cast e2
        rcases hm2 with hm | hm | hs
        · exact F32.roundAt_cell_closed m n r1.le r2.le (fun e => absurd e r1.ne) (fun _ => Or.inl hm)
        · exact F32.roundAt_cell_closed m n r1.le r2.le (fun e => absurd e r1.ne) (fun _ => Or.inr hm)
        · rw [r2, ← hs]; exact hfix
    · have r1 : F32.g25 n = (q : ℝ) := by rw [← g25Q_eq]; exact_mod_cast e1
      have r2 : (q : ℝ) < F32.g25 (n + 1) := by rw [← r1]; exact hc'
      rcases hm1 with hm | hm | hs
      · exact F32.roundAt_cell_closed m n r1.le r2.le (fun _ => Or.inl hm) (fun e => absurd e r2.ne)
      · exact F32.roundAt_cell_closed m n r1.le r2.le (fun _ => Or.inr hm) (fun e => absurd e r2.ne)
      · rw [← r1]; conv_lhs => rw [← hs]
        exact hfix

end Mathri.Atan
