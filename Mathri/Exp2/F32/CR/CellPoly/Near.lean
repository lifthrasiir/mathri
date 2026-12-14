/-
The inputs of `mathri_exp2f_cr_cp` whose `2^x` lies near a point of the 25-bit grid (the list of
`Mathri.TMD.exp2f_cell`): the kernel's real result `Q`, widened by its error `2^-51·Q`, lies in the
cell of `2^x`, for both reductions `k = ⌊64x⌋` and `k = ⌈64x⌉` that a mode may take. Decided in
rational arithmetic by `cpNearOK` (`cpNearOK_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellPoly.Err
public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `Mathri.F32.g25` in `ℚ`. -/
def g25Q (n : ℕ) : ℚ :=
  if n < 2 ^ 24 then (n : ℚ) * 2 ^ (-150 : ℤ)
  else ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℚ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151)

theorem g25Q_eq (n : ℕ) : ((g25Q n : ℚ) : ℝ) = F32.g25 n := by
  unfold g25Q F32.g25
  split_ifs <;> push_cast <;> rfl

/-- The real polynomial in `ℚ`. -/
def e2PolyQ (c1 c2 c3 c4 c5 r : ℚ) : ℚ := r * (c1 + r * (c2 + r * (c3 + r * (c4 + r * c5))))

/-- The table's entry `j` in `ℚ` (0 for a word that is not finite). -/
def e2TabQ (W : E2Words) (j : ℕ) : ℚ :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64)).getD 0

/-- `e2CPQ` in `ℚ`. -/
def e2CPQq (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) (k : ℤ) (r : ℚ) : ℚ :=
  e2TabQ W (k % 64).toNat * 2 ^ (k / 64) * (1 + e2PolyQ c1 c2 c3 c4 c5 r)

/-- `Q·(1 ± 2^-51)` strictly inside the cell `n`. -/
def cpCellOK (n : ℕ) (Q : ℚ) : Bool :=
  decide (g25Q n < Q * (1 - 1 / 2 ^ 51)) && decide (Q * (1 + 1 / 2 ^ 51) < g25Q (n + 1))

/-- The check of one listed input: the word `w` of `x`, the cell `n` of `2^x`. -/
def cpNearOK1 (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) (w n : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | none => false
  | some x =>
    cpCellOK n (e2CPQq W c1 c2 c3 c4 c5 ⌊64 * x⌋ (x - ⌊64 * x⌋ / 64)) &&
      cpCellOK n (e2CPQq W c1 c2 c3 c4 c5 ⌈64 * x⌉ (x - ⌈64 * x⌉ / 64))

/-- The table's words are finite, and every listed input not in `hard` passes. -/
def cpNearOK (W : E2Words) (c1 c2 c3 c4 c5 : ℚ) (near : List (ℕ × ℕ)) (hard : List ℕ) : Bool :=
  (List.range 64).all (fun j =>
      (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64)).isSome) &&
    near.all fun p => hard.contains p.1 || cpNearOK1 W c1 c2 c3 c4 c5 p.1 p.2

theorem e2TabQ_eq {W : E2Words} {j : ℕ}
    (h : (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64)).isSome) :
    ((e2TabQ W j : ℚ) : ℝ) = e2TabV W j := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  unfold e2TabQ e2TabV
  rw [hq, Option.getD_some]
  exact (ExecFloat.Binary.toReal_of_toRat?_eq_some hq).symm

theorem e2CPQq_eq {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {k : ℤ} {r : ℚ}
    (h : (ExecFloat.Binary.toRat?
      (ExecFloat.Binary.ofNatBits (W.T.getD (k % 64).toNat 0).toNat : Binary64)).isSome) :
    ((e2CPQq W c1 c2 c3 c4 c5 k r : ℚ) : ℝ) = e2CPQ W c1 c2 c3 c4 c5 k r := by
  unfold e2CPQq e2CPQ e2PolyQ e2PolyR
  rw [← e2TabQ_eq h]
  push_cast; ring

/-- **A listed input that passes**: for `k = ⌊64x⌋` or `⌈64x⌉`, a real within `2^-51·Q` of the
kernel's `Q` lies in the cell `n`. -/
theorem cpNearOK_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {near : List (ℕ × ℕ)} {hard : List ℕ}
    (hok : cpNearOK W c1 c2 c3 c4 c5 near hard = true) {x : Binary32} {n : ℕ}
    (hl : (ExecFloat.Binary.toNatBits x, n) ∈ near)
    (hh : hard.contains (ExecFloat.Binary.toNatBits x) = false)
    {k : ℤ} (hk : k = ⌊64 * F32.val x⌋ ∨ k = ⌈64 * F32.val x⌉) {y : ℝ}
    (hy : |y - e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64)| ≤
      1 / 2 ^ 51 * e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64)) :
    F32.g25 n < y ∧ y < F32.g25 (n + 1) := by
  simp only [cpNearOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨htab, hall⟩ := hok
  have h1 := hall _ hl
  simp only [hh, Bool.false_or] at h1
  unfold cpNearOK1 at h1
  have hx : ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) = x :=
    ExecFloat.Binary.ofNatBits_toNatBits x
  rw [hx] at h1
  split at h1
  · exact absurd h1 (by simp)
  rename_i q hq
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hfl : ⌊64 * F32.val x⌋ = ⌊64 * q⌋ := by rw [hxq]; exact_mod_cast Rat.floor_cast (64 * q)
  have hcl : ⌈64 * F32.val x⌉ = ⌈64 * q⌉ := by rw [hxq]; exact_mod_cast Rat.ceil_cast (64 * q)
  simp only [Bool.and_eq_true] at h1
  have hcell : cpCellOK n (e2CPQq W c1 c2 c3 c4 c5 k (q - k / 64)) = true := by
    rcases hk with rfl | rfl
    · rw [hfl]; exact h1.1
    · rw [hcl]; exact h1.2
  have htk := htab (k % 64).toNat (by omega)
  have hQ : ((e2CPQq W c1 c2 c3 c4 c5 k (q - k / 64) : ℚ) : ℝ) =
      e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64) := by
    rw [e2CPQq_eq htk, hxq]; push_cast; rfl
  simp only [cpCellOK, Bool.and_eq_true, decide_eq_true_eq] at hcell
  obtain ⟨c1', c2'⟩ := hcell
  have r1 := (Rat.cast_lt (K := ℝ)).2 c1'
  have r2 := (Rat.cast_lt (K := ℝ)).2 c2'
  push_cast at r1 r2
  rw [hQ, g25Q_eq] at r1 r2
  set Q := e2CPQ W c1 c2 c3 c4 c5 k (F32.val x - k / 64)
  obtain ⟨a, b⟩ := abs_le.1 hy
  constructor <;> nlinarith
