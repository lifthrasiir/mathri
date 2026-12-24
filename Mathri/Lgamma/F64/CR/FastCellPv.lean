/-
The nested form of a cell's polynomial (`Mathri.Lgamma.cellEx`, of `cell4_spec`) is the sum form of
its certificates (`Mathri.Lgamma.cellPv`): `cellPv_eq_cellEx`.
-/
module

public import Mathri.Lgamma.F64.CR.FastCell
public import Mathri.Lgamma.F64.CR.FastHorn

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64

private theorem sum_zipIdx_rv (z : ℝ) : ∀ (l : List ℝ) (n : ℕ),
    ((l.zipIdx n).map fun p => p.1 * z ^ p.2).sum = z ^ n * rv z l
  | [], n => by simp [rv]
  | c :: cs, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, rv, sum_zipIdx_rv z cs (n + 1)]
    ring

theorem cellPv_eq_cellEx (ws : List Nat) (z : ℝ) : cellPv ws z = cellEx ws z := by
  unfold cellPv
  rw [sum_zipIdx_rv, pow_zero, one_mul]
  simp only [cellR, cellEx, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, rv, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul,
    Nat.reduceAdd]

end Mathri.Lgamma
