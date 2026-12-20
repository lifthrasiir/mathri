/-
The kernel path of the binary32 `acospif` (`Mathri.Atanpi.F32.CR.AcosSpec`): a positive function
`f` whose program runs a binary64 kernel `r` on the word `u` of `x`, within `c·f x` of `f x`, and
rounds once, with the exceptions `X` around it (`Mathri.CellPoly.cpExc`). Under a cell axiom with
the margin `b ≥ c` (the cell of `f x`, given for the listed `u`), the result is the rounding of
`f x` in every mode (`pos_main`), given the checks:

* `posExcOK`: every exception is a listed word whose binary64 rounds as the cell in every mode
  (`cpInCellMS`);
* `oddCover` (`Mathri.Atanpi.F32.CR.Odd`), `posHardOK`, `oddHardEval`: every listed word is a hard
  input, whose kernel results, evaluated in each mode, round as the cell, or the word is an exception.
-/
module

public import Mathri.Atanpi.F32.CR.Odd

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats
open Mathri.IR (Mode)

/-- Every exception `(u, z)`: a word listed in `near` with a cell `n` such that `z` rounds as the
cell does in every mode (`cpInCellMS`). -/
def posExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => allModes.all fun m => cpInCellMS m n false (f64w p.2)
    | none => false

/-- Every hard input `(u, ys)`: a word listed in `near` with a cell `n`, an exception, or the
binary64 words of `ys` at `modeIx m` round as the cell in each mode `m` (`cpInCellMS`). -/
def posHardOK (near X : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n =>
      (X.map Prod.fst).contains p.1 ||
        allModes.all fun m => cpInCellMS m n false (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- **The kernel path**: at an input word `u` where the exact value `V > 0`, a kernel result `r`
within `c·V` of `V`, rounded, with the exceptions `X` around it, rounds as `V` in `m`. -/
theorem pos_main (m : Mode) {X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {u : ℕ} (hu32 : u < 2 ^ 32)
    {V b c : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1)
    (hcb : c ≤ b) (hc : c ≤ 1 / 2) {r : Binary64} (fr : Fin64 r) (er : |val r - V| ≤ c * V)
    (hax : match near.lookup u with
      | some n => F32.g25 n < V ∧ V < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < V - b * V ∧ V + b * V < F32.g25 (n + 1))
    (hexc : posExcOK X near = true)
    (hcov : oddCover near hard = true) (hok : posHardOK near X hard = true)
    (hev : ∀ ys, (u, ys) ∈ hard → r = f64w (ys.getD (modeIx m) 0)) :
    F32.IsRound m V (cpExc m X (BitVec.ofNat 32 u) (rndM m r)) := by
  have er' := abs_le.1 er
  have hrmax : val r ≤ F32.maxR := by
    have hM : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have : c * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hc hV0.le
    linarith only [er'.2, this, hV1, hM]
  have hV' : V < 0 ↔ false = true := by
    simp only [Bool.false_eq_true, iff_false, not_lt]; exact hV0.le
  have habs : |V| = V := abs_of_pos hV0
  have hX : ∀ v, (X.map Prod.fst).contains v = true → ∃ b, (v, b) ∈ X := by
    intro v hv; simpa using hv
  rcases cpExc_cases m X (BitVec.ofNat 32 u) (rndM m r) with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hnot : (X.map Prod.fst).contains u = true → False := by
      intro hc
      obtain ⟨b, hb⟩ := hX u hc
      exact hnone _ hb rfl
    cases hl : near.lookup u with
    | none =>
      have hc := hax
      rw [hl] at hc
      obtain ⟨n, h1, h2⟩ := hc
      have hb : c * V ≤ b * V := mul_le_mul_of_nonneg_right hcb hV0.le
      have hcV : 0 ≤ c * V := (abs_nonneg _).trans er
      exact isRound_of_cell m fr hrmax (by linarith only [h1, er'.1, hb])
        (by linarith only [h2, er'.2, hb]) (by linarith only [h1, hb, hcV])
        (by linarith only [h2, hb, hcV])
    | some n =>
      have hc := hax
      rw [hl] at hc
      obtain ⟨hv1, hv2⟩ := hc
      have hcov := List.all_eq_true.1 hcov _ (mem_of_lookup hl)
      obtain ⟨ys, hp⟩ : ∃ ys, (u, ys) ∈ hard := by simpa using hcov
      have hys := List.all_eq_true.1 hok _ hp
      simp only [hl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hys
      rcases hys.2 with hc | hc
      · exact (hnot hc).elim
      · have hc := List.all_eq_true.1 hc m (mem_allModes m)
        rw [hev ys hp]
        exact cpInCellMS_spec hc hV' (by rw [habs]; exact hv1) (by rw [habs]; exact hv2)
  · rw [hres]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hl : near.lookup u with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      simp only at hpc
      have hc := List.all_eq_true.1 hpc m (mem_allModes m)
      have hc' := hax
      rw [hl] at hc'
      obtain ⟨hv1, hv2⟩ := hc'
      exact cpInCellMS_spec hc hV' (by rw [habs]; exact hv1) (by rw [habs]; exact hv2)

end Mathri.Atanpi
