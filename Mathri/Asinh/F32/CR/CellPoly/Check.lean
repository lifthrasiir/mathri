/-
The rational checks of a generated CellPoly instance of `asinhf`, `acoshf` or `atanhf`
(`Mathri.Asinh.F32.CR.CellPoly.Inst`), beside the axiom `Mathri.TMD.<f>f_cell`:

* `cpExcOKS`: every exception `(w, z)` is listed by the axiom, with a cell that holds `z`
  strictly (`Mathri.CellPoly.cpExcOK` without its test for integers, which `exp2f` needs);
* `cpEvalOK`: every listed input that is no exception (`(w, ys)`) has, in each mode, the kernel's
  binary64 result (the word of `ys` at `modeIx m`) strictly inside the listed cell, so that it
  rounds right at `x` and, mirrored, at `-x`;
* `cpEvalRun`: the kernel's result in the mode `m` is that word, by evaluation.

The tables of the instance are the generator's (`tools/cellpoly/src/funcs/asinh.rs`).
-/
module

public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- Every exception `(w, z)`: `w` is a binary32 word, listed in `near` with a cell `n` that holds
the binary64 `z`. -/
def cpExcOKS (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- Every evaluated input `(w, ys)` is listed in `near` with a cell `n` that holds the binary64
word of `ys` at `modeIx m`, for every mode `m`. -/
def cpEvalOK (near : List (ℕ × ℕ)) (ev : List (ℕ × List ℕ)) : Bool :=
  ev.all fun p => match near.lookup p.1 with
    | some n => allModes.all fun m => cpInCell n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- At every evaluated input `(w, ys)` the kernel `ker` gives the word of `ys` at `modeIx m`. -/
def cpEvalRun (m : Mode) (ker : BitVec 32 → Binary64) (ev : List (ℕ × List ℕ)) : Bool :=
  ev.all fun p => decide (ker (BitVec.ofNat 32 p.1) = f64w (p.2.getD (modeIx m) 0))

/-- The meaning of `cpExcOKS`. -/
theorem cpExcOKS_spec {E near : List (ℕ × ℕ)} (h : cpExcOKS E near = true) {p : ℕ × ℕ}
    (hp : p ∈ E) : p.1 < 2 ^ 32 ∧ ∃ n, near.lookup p.1 = some n ∧ Fin64 (f64w p.2) ∧
      F32.g25 n < val (f64w p.2) ∧ val (f64w p.2) < F32.g25 (n + 1) ∧
      val (f64w p.2) ≤ F32.maxR := by
  unfold cpExcOKS at h
  have h1 := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hw, hc⟩ := h1
  refine ⟨hw, ?_⟩
  cases hl : near.lookup p.1 with
  | none => rw [hl] at hc; exact absurd hc (by simp)
  | some n =>
    rw [hl] at hc
    exact ⟨n, rfl, cpInCell_spec hc⟩

/-- The meaning of `cpEvalOK` and `cpEvalRun`: at an evaluated input, the kernel's result in the
mode `m` lies strictly inside the listed cell. -/
theorem cpEval_spec {near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} (hok : cpEvalOK near ev = true)
    {m : Mode} {ker : BitVec 32 → Binary64} (hrun : cpEvalRun m ker ev = true) {p : ℕ × List ℕ}
    (hp : p ∈ ev) : ∃ n, near.lookup p.1 = some n ∧ Fin64 (ker (BitVec.ofNat 32 p.1)) ∧
      F32.g25 n < val (ker (BitVec.ofNat 32 p.1)) ∧
      val (ker (BitVec.ofNat 32 p.1)) < F32.g25 (n + 1) ∧
      val (ker (BitVec.ofNat 32 p.1)) ≤ F32.maxR := by
  have hr := List.all_eq_true.1 hrun p hp
  simp only [decide_eq_true_eq] at hr
  have ho := List.all_eq_true.1 hok p hp
  rw [hr]
  cases hl : near.lookup p.1 with
  | none => rw [hl] at ho; exact absurd ho (by simp)
  | some n =>
    rw [hl] at ho
    exact ⟨n, rfl, cpInCell_spec (List.all_eq_true.1 ho m (mem_allModes m))⟩

end Mathri.Asinh
