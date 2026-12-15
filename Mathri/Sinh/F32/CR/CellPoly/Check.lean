/-
The rational and evaluated checks of a generated CellPoly instance of `sinhf`, `coshf` or `tanhf`
(`Mathri.Sinh.F32.CR.CellPoly.Gen*`), beside the axiom `Mathri.TMD.<f>f_cell`, whose lists hold
words of positive inputs:

* `hcpInCellS`: a binary64 of the sign of `F(x)` whose magnitude lies strictly inside a cell of
  the 25-bit grid, at most the largest binary32;
* `hcpExcOK`: every exception `(w, z)` has `z` so placed in the cell listed for `|x|`;
* `hcpEvalOK`, `hcpEvalRun`: every evaluated input `(w, [(z, z')…])` (the listed inputs and their
  negatives) has, in each mode `m`, the kernel's result `z` (by evaluation), which rounds in `m`
  as `z'` does, and `z'` so placed in the cell listed for `|x|`. Mostly `z' = z`; where `z` falls
  on an end of the cell, `z'` is its neighbour inside;
* `hcpCover`: the evaluated inputs and the exceptions cover the listed inputs, of both signs.
-/
module

public import Mathri.F32.CellPoly
public import Mathri.Sinh.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Whether `F` is odd: the sign of its value is that of `x` (sinh, tanh), or positive (cosh). -/
def HKind.odd : HKind → Bool
  | .cosh => false
  | _ => true

/-- The sign of `F(x)` at the word `w` (`true`: negative). -/
def hcpNegW (kind : HKind) (w : ℕ) : Bool := kind.odd && decide (2 ^ 31 ≤ w)

/-- A nonzero binary64 of the sign `neg` whose magnitude lies strictly inside the cell `n`, at most
the largest binary32. -/
def hcpInCellS (neg : Bool) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => decide (q ≠ 0) && decide (decide (q < 0) = neg) && decide (g25Q n < |q|) &&
      decide (|q| < g25Q (n + 1)) && decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every exception `(w, z)`: `w` is a binary32 word whose magnitude is listed in `near` with a
cell `n` that holds `z`. -/
def hcpExcOK (kind : HKind) (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => hcpInCellS (hcpNegW kind p.1) n (f64w p.2)
    | none => false

/-- Every evaluated input `(w, zs)`: `w` is a binary32 word whose magnitude is listed in `near`
with a cell `n`, and the second word of `zs` at `modeIx m` lies in that cell, for every mode. -/
def hcpEvalOK (kind : HKind) (near : List (ℕ × ℕ)) (ev : List (ℕ × List (ℕ × ℕ))) : Bool :=
  ev.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => allModes.all fun m =>
        hcpInCellS (hcpNegW kind p.1) n (f64w (p.2.getD (modeIx m) (0, 0)).2)
    | none => false

/-- At every evaluated input `(w, zs)`, with `(z, z')` the pair of `zs` at `modeIx m`: the kernel
gives `z` in the mode `m`, and `z` rounds in `m` as `z'`. -/
def hcpEvalRun (m : Mode) (W : HCPWords) (kind : HKind) (ev : List (ℕ × List (ℕ × ℕ))) : Bool :=
  ev.all fun p =>
    decide (hcpKerM m W kind (BitVec.ofNat 32 p.1) = f64w (p.2.getD (modeIx m) (0, 0)).1) &&
      decide (rndM m (f64w (p.2.getD (modeIx m) (0, 0)).1) =
        rndM m (f64w (p.2.getD (modeIx m) (0, 0)).2))

/-- Every listed word and its negative are among `keys`. -/
def hcpCover (near : List (ℕ × ℕ)) (keys : List ℕ) : Bool :=
  near.all fun p => decide (p.1 < 2 ^ 31) && keys.contains p.1 && keys.contains (p.1 + 2 ^ 31)

theorem hcpEvalRun_append {m : Mode} {W : HCPWords} {kind : HKind} {a b : List (ℕ × List (ℕ × ℕ))}
    (ha : hcpEvalRun m W kind a = true) (hb : hcpEvalRun m W kind b = true) :
    hcpEvalRun m W kind (a ++ b) = true := by
  unfold hcpEvalRun at *
  rw [List.all_append, ha, hb, Bool.and_true]

/-! ## Their meaning -/

theorem hcpInCellS_spec {neg : Bool} {n : ℕ} {z : Binary64} (h : hcpInCellS neg n z = true) :
    Fin64 z ∧ val z ≠ 0 ∧ (val z < 0 ↔ neg = true) ∧ F32.g25 n < |val z| ∧
      |val z| < F32.g25 (n + 1) ∧ |val z| ≤ F32.maxR := by
  unfold hcpInCellS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, hs⟩, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have ha : |val z| = ((|q| : ℚ) : ℝ) := by rw [hv, Rat.cast_abs]
    refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv]; exact_mod_cast h0
    · rw [← hs, hv, decide_eq_true_iff]; exact Rat.cast_lt_zero
    · rw [ha, ← g25Q_eq]; exact_mod_cast h1
    · rw [ha, ← g25Q_eq]; exact_mod_cast h2
    · rw [ha, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [Rat.cast_abs]
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

/-- The meaning of `hcpExcOK`. -/
theorem hcpExcOK_spec {kind : HKind} {E near : List (ℕ × ℕ)} (h : hcpExcOK kind E near = true)
    {p : ℕ × ℕ} (hp : p ∈ E) : p.1 < 2 ^ 32 ∧ ∃ n, near.lookup (p.1 % 2 ^ 31) = some n ∧
      hcpInCellS (hcpNegW kind p.1) n (f64w p.2) = true := by
  unfold hcpExcOK at h
  have h1 := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hw, hc⟩ := h1
  refine ⟨hw, ?_⟩
  cases hl : near.lookup (p.1 % 2 ^ 31) with
  | none => rw [hl] at hc; exact absurd hc (by simp)
  | some n => rw [hl] at hc; exact ⟨n, rfl, hc⟩

/-- The meaning of `hcpEvalOK` and `hcpEvalRun`: at an evaluated input, the kernel's result in
the mode `m` rounds as a binary64 strictly inside the cell listed for `|x|`. -/
theorem hcpEval_spec {kind : HKind} {near : List (ℕ × ℕ)} {ev : List (ℕ × List (ℕ × ℕ))}
    (hok : hcpEvalOK kind near ev = true) {m : Mode} {W : HCPWords}
    (hrun : hcpEvalRun m W kind ev = true) {p : ℕ × List (ℕ × ℕ)} (hp : p ∈ ev) :
    p.1 < 2 ^ 32 ∧ ∃ n z', near.lookup (p.1 % 2 ^ 31) = some n ∧
      rndM m (hcpKerM m W kind (BitVec.ofNat 32 p.1)) = rndM m z' ∧
      hcpInCellS (hcpNegW kind p.1) n z' = true := by
  have hr := List.all_eq_true.1 hrun p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have ho := List.all_eq_true.1 hok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨hw, ho⟩ := ho
  refine ⟨hw, ?_⟩
  cases hl : near.lookup (p.1 % 2 ^ 31) with
  | none => rw [hl] at ho; exact absurd ho (by simp)
  | some n =>
    rw [hl] at ho
    refine ⟨n, _, rfl, by rw [hr.1]; exact hr.2, List.all_eq_true.1 ho m (mem_allModes m)⟩

/-- The meaning of `hcpCover`. -/
theorem hcpCover_spec {near : List (ℕ × ℕ)} {keys : List ℕ} (h : hcpCover near keys = true)
    {w n : ℕ} (hl : near.lookup w = some n) : w < 2 ^ 31 ∧ w ∈ keys ∧ w + 2 ^ 31 ∈ keys := by
  unfold hcpCover at h
  have h1 := List.all_eq_true.1 h _ (mem_of_lookup hl)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

end Mathri.Sinh
