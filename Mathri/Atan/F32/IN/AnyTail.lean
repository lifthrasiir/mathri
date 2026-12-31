/-
The kernel and the true result have the same directed binary32 roundings.
On this normal range that determines the two adjacent words. Use the input
sign for asin and the positive order for acos.
-/
module

public import Mathri.F32.Cell
public import Mathri.F32.EndsNormal

@[expose] public section

namespace Mathri.Atan.F32.IN.AnyCr

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.IR Mathri.F64
open Mathri.F32 (normalEndsIR normalEndsIR_evalM normalEnds)

/-- A binary32 cell `(g25 n, g25 (n + 1))` holds no binary32 value. -/
theorem notGrid_of_cell {n : ℕ} {a : ℝ} (h1 : F32.g25 n < a) (h2 : a < F32.g25 (n + 1)) :
    ¬ F32.OnGrid a := by
  intro hg
  have dn := F32.roundAt_cell .down n h1 h2
  have up := F32.roundAt_cell .up n h1 h2
  have e : ∀ m, Model.roundAt F32.fmt a m = a := fun m =>
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
  rw [e] at dn up
  unfold F32.cellSel at dn up
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] at dn up
  · rw [Nat.sub_zero] at dn; exact h1.ne' dn
  · rw [show n - 1 + 2 = n + 1 by omega] at up; exact h2.ne up

/-- What the ends need of a kernel value `Y` for a result `A`: the same neighbours, `A` no binary32. -/
structure Near (Y A : ℝ) : Prop where
  dn : Model.roundAt F32.fmt Y .down = Model.roundAt F32.fmt A .down
  up : Model.roundAt F32.fmt Y .up = Model.roundAt F32.fmt A .up
  irr : ¬ F32.OnGrid A
  lo : 1 / 2 ^ 99 ≤ A
  hi : A ≤ 4
  pos : 0 < Y
  le : Y ≤ 4

theorem near_of_cell {n : ℕ} {Y A : ℝ} (y1 : F32.g25 n < Y) (y2 : Y < F32.g25 (n + 1))
    (a1 : F32.g25 n < A) (a2 : A < F32.g25 (n + 1)) (lo : 1 / 2 ^ 99 ≤ A) (hi : A ≤ 4)
    (pos : 0 < Y) (le : Y ≤ 4) : Near Y A :=
  ⟨(F32.roundAt_cell .down n y1 y2).trans (F32.roundAt_cell .down n a1 a2).symm,
    (F32.roundAt_cell .up n y1 y2).trans (F32.roundAt_cell .up n a1 a2).symm,
    notGrid_of_cell a1 a2, lo, hi, pos, le⟩

/-- Truncate the magnitude and attach the sign of the result. -/
def finishIR (asin : Bool) : Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "sign" (if asin then (v# 2) else .word 0#32) <|
  .let_ "q" (.trunc (.shr (.bits64 (v# 1)) 29)) normalEndsIR

/-- No binary32 separates Y from A or equals either of them. -/
theorem Near.gap {Y A : ℝ} (h : Near Y A) (z : Binary32) (hz : F32.Fin32 z) :
    (F32.val z < Y ∧ F32.val z < A) ∨ (Y < F32.val z ∧ A < F32.val z) := by
  have rep := (F32.onGrid_iff _).2 (F32.onGrid_val hz)
  have ne : F32.val z ≠ A := fun he => h.irr (he ▸ F32.onGrid_val hz)
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine .inl ⟨?_, lt⟩
    by_contra! le
    have u : RoundUpPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) Y
        (Model.roundAt F32.fmt Y .up) := round_ceil_point Y
    have a : RoundUpPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) A
        (Model.roundAt F32.fmt A .up) := round_ceil_point A
    exact lt.not_ge (a.2.1.trans (h.up ▸ u.2.2 _ rep le))
  · refine .inr ⟨?_, gt⟩
    by_contra! le
    have d : RoundDownPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) Y
        (Model.roundAt F32.fmt Y .down) := round_floor_point Y
    have a : RoundDownPoint (GenericRepresentable binaryRadix (Model.fexpOf F32.fmt)) A
        (Model.roundAt F32.fmt A .down) := round_floor_point A
    exact gt.not_ge ((d.2.2 _ rep le).trans (h.dn.trans_le a.2.1))

theorem finish_eval (m : Mode) (asin : Bool) (v : Binary64) (ax ux : BitVec 32) (x : Binary32) :
    (finishIR asin).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons v (.cons ax (.cons ux (.cons x .nil)))) = normalEnds (if asin then ux else 0#32) v := by
  cases asin <;> simp only [finishIR, Exp.evalM, Env.get, normalEndsIR_evalM, ite_true, ite_false,
    Bool.false_eq_true] <;> rfl

theorem finish_spec {v : Binary64} (hv : F64.Fin64 v) {A : ℝ} (h : Near (F64.val v) A)
    (u : BitVec 32) :
    F32.EnclX (normalEnds u v).1 (normalEnds u v).2.1
      (if 2 ^ 31 ≤ u.toNat then -A else A) := by
  have pos : 0 < A := lt_of_lt_of_le (by norm_num) h.lo
  have side : |if 2 ^ 31 ≤ u.toNat then -A else A| = A := by
    split <;> simp [abs_of_pos pos]
  refine F32.NormalEnds.enclose_of_gap ?_ hv ?_ ?_ ?_
  · split <;> simp_all [not_lt_of_ge pos.le]
  · rw [abs_of_pos h.pos]
    exact h.le.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num)
  · rw [side]
    exact le_trans (by norm_num) h.lo
  · rw [side, abs_of_pos h.pos]
    exact h.gap

end Mathri.Atan.F32.IN.AnyCr
