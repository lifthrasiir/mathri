/-
The rows of `Mathri.Atanpi.F64.CR.RowData` a little past their ends: in the directed modes the index of
`Mathri.Atanpi.F64.AnyMode.RowFn` leaves `|t| ≤ 2^-8 + 2^-45`, and the check of a row stops at `2^-8`
(`Mathri.Atan.rowOK`). `rowEdge` bounds the difference of the polynomials next to each end (`Mathri.Atanpi.F64.AnyMode.RowWide` runs it).
-/
module

public import Mathri.Atan.F64.CR.RowInst
public import Mathri.Atanpi.F64.CR.RowData
import Mathri.Atan.F64.CR.SqApprox

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.F64 Mathri.Sinh Mathri.Atan Mathri.Atanpi Mathri.Atan.F64.CR.SqData FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The ends of row `j` in `u = 2^12·t`: `u ≥ 0` for the first row, `u ≤ 0` for the last. -/
def rowTips (j : ℕ) : List ℤ := (if j < 32 then [16] else []) ++ (if 0 < j then [-16] else [])

/-- The check at the ends `c` of row `j`: a bound for `|u - c| ≤ 2^-30`. -/
def rowEdge (k B : ℤ) (T : List (BitVec 64)) (j : ℕ) : Bool :=
  match rowVals T j with
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    match rowInt (c0 + c1), rowInt c2, rowInt c3, rowInt c4, rowInt c5, rowInt c6, rowInt c7 with
    | some a, some b2, some b3, some b4, some b5, some b6, some b7 =>
      let D := rowDiff k j [a, b2, b3, b4, b5, b6, b7]
      (rowTips j).all fun c => match zshift c D with
        | [] => true
        | a :: p => decide (|a| * 2 ^ 30 + zabs p ≤ B * 2 ^ 30)
    | _, _, _, _, _, _, _ => false
  | _ => false

theorem rowEdge_spec {k B : ℤ} {T : List (BitVec 64)} {j : ℕ} {c : ℤ} (hB : 0 ≤ B)
    (h : rowEdge k B T j = true) (hc : c ∈ rowTips j) {t : ℝ} (ht : |2 ^ 12 * t - c| ≤ 1 / 2 ^ 30) :
    let v := fun i => (((rowVals T j).getD i 0 : ℚ) : ℝ)
    |(k : ℝ) / 2 ^ 131 * (1 + ((j : ℝ) / 128 + t) * hb sqCrP ((j : ℝ) / 128 + t)) -
      (v 0 + v 1 + t * (v 2 + t * (v 3 + t * (v 4 + t * (v 5 + t * (v 6 + t * v 7))))))| ≤
        (B : ℝ) / 2 ^ 456 := by
  intro v
  unfold rowEdge at h
  split at h
  swap
  · exact absurd h (by simp)
  next c0 c1 c2 c3 c4 c5 c6 c7 hV =>
  have hv : v = fun i => ((([c0, c1, c2, c3, c4, c5, c6, c7].getD i 0 : ℚ)) : ℝ) := by
    funext i; simp only [v, hV]
  rw [hv]
  clear hv v
  dsimp only at h
  split at h
  swap
  · exact absurd h (by simp)
  next a b2 b3 b4 b5 b6 b7 i0 i2 i3 i4 i5 i6 i7 =>
  replace h := List.all_eq_true.1 h c hc
  have hbox : |zev (rowDiff k j [a, b2, b3, b4, b5, b6, b7]) (2 ^ 12 * t)| ≤ B := by
    have e := zev_shift c (rowDiff k j [a, b2, b3, b4, b5, b6, b7]) (2 ^ 12 * t - c)
    rw [add_sub_cancel] at e
    rw [← e]
    split at h
    · next hz => rw [hz]; simp only [zev, abs_zero]; exact_mod_cast hB
    · next x p hz =>
      rw [hz]
      simp only [decide_eq_true_eq] at h
      have h' : (|(x : ℝ)|) * 2 ^ 30 + zabs p ≤ B * 2 ^ 30 := by exact_mod_cast h
      have k1 := zabs_le p (ht.trans (by norm_num))
      simp only [zev]
      have k2 : |(2 ^ 12 * t - c) * zev p (2 ^ 12 * t - c)| ≤ 1 / 2 ^ 30 * (zabs p : ℝ) := by
        rw [abs_mul]; exact mul_le_mul ht k1 (abs_nonneg _) (by positivity)
      have k3 := abs_add_le (x : ℝ) ((2 ^ 12 * t - c) * zev p (2 ^ 12 * t - c))
      refine k3.trans ((add_le_add le_rfl k2).trans ?_)
      generalize |(x : ℝ)| = X at h' ⊢
      generalize ((zabs p : ℤ) : ℝ) = Z at h' ⊢
      generalize (B : ℝ) = Y at h' ⊢
      linarith only [h']
  rw [rowDiff_ev k j rfl] at hbox
  have e : (k : ℝ) / 2 ^ 131 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t)) -
      (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) =
      (2 ^ 216 * (k * (2 ^ 109 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t))) -
        zev [a, b2, b3, b4, b5, b6, b7] t)) / 2 ^ 456 := by
    have j0 := rowInt_spec i0
    push_cast at j0
    simp only [zev, j0, rowInt_spec i2, rowInt_spec i3, rowInt_spec i4, rowInt_spec i5,
      rowInt_spec i6, rowInt_spec i7]
    ring
  change |(k : ℝ) / 2 ^ 131 * (1 + (j / 128 + t) * hb sqCrP (j / 128 + t)) -
      ((c0 : ℝ) + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))| ≤ _
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 456)]
  exact div_le_div_of_nonneg_right hbox (by positivity)

end Mathri.Atanpi.F64.AnyMode
