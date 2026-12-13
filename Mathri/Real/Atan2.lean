/-
`atan2(y, x)` on reals (`atan2R`): the argument of `x + iy`, in `(-π, π]`, and how the programs
reduce it to `arctan` on `[0, 1]`: it is odd in `y`, and for `y > 0` it is `arctan(y/|x|)` for
`x > 0` and `π - arctan(y/|x|)` for `x < 0`; above `1`, `arctan Q = π/2 - arctan(1/Q)`.
-/
module

public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Real

/-- `atan2(y, x)` on reals: the argument of `x + iy`, in `(-π, π]` (`0` at the origin). -/
noncomputable def atan2R (y x : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then
    (if 0 ≤ y then Real.arctan (y / x) + Real.pi else Real.arctan (y / x) - Real.pi)
  else if 0 < y then Real.pi / 2 else if y < 0 then -(Real.pi / 2) else 0

/-- `atan2` is odd in `y`, off the negative real axis. -/
private theorem atan2R_neg {y : ℝ} (x : ℝ) (hy : y ≠ 0) : atan2R (-y) x = -atan2R y x := by
  unfold atan2R
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ 0 < x := by linarith
    simp only [h1, hx, ite_true, ite_false, neg_div, Real.arctan_neg]
    rcases lt_or_gt_of_ne hy with h | h
    · have : ¬ 0 ≤ y := by linarith
      have : 0 ≤ -y := by linarith
      simp only [*, ite_true, ite_false]; ring
    · have : ¬ 0 ≤ -y := by linarith
      simp only [*, ite_true, ite_false, h.le]; ring
  · simp only [lt_irrefl, ite_false]
    rcases lt_or_gt_of_ne hy with h | h
    · have : 0 < -y := by linarith
      have : ¬ 0 < y := by linarith
      simp only [*, ite_true, ite_false, neg_neg]
    · have : ¬ 0 < -y := by linarith
      have : -y < 0 := by linarith
      simp only [*, ite_true, ite_false]
  · simp only [hx, ite_true, neg_div, Real.arctan_neg]

/-- `atan2` for `y > 0`, `x ≠ 0`. -/
private theorem atan2R_pos {y x : ℝ} (hy : 0 < y) (hx : x ≠ 0) :
    atan2R y x = if 0 < x then Real.arctan (y / |x|) else Real.pi - Real.arctan (y / |x|) := by
  unfold atan2R
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ¬ 0 < x := by linarith
    rw [abs_of_neg h]
    simp only [h1, h, hy.le, ite_true, ite_false, div_neg, Real.arctan_neg]; ring
  · rw [abs_of_pos h]; simp only [h, ite_true]

/-- `|atan2 y x|` for `y ≠ 0`, `x ≠ 0`, and its sign is that of `y`. -/
theorem atan2R_abs {y x : ℝ} (hy : y ≠ 0) (hx : x ≠ 0) :
    atan2R y x = (if 0 < y then 1 else -1) *
      (if 0 < x then Real.arctan (|y| / |x|) else Real.pi - Real.arctan (|y| / |x|)) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have e : y = -(-y) := (neg_neg y).symm
    have hy' : 0 < -y := by linarith
    rw [e, atan2R_neg x hy'.ne', atan2R_pos hy' hx, abs_neg, abs_of_pos hy']
    have : ¬ 0 < -(-y) := by linarith
    simp only [this, ite_false]; ring
  · rw [atan2R_pos h hx, abs_of_pos h]; simp only [h, ite_true, one_mul]

/-- Above `1`: `arctan Q = π/2 - arctan(1/Q)`. -/
theorem arctan_eq_pi_div_two_sub_inv {Q : ℝ} (hQ : 0 < Q) :
    Real.arctan Q = Real.pi / 2 - Real.arctan (1 / Q) := by
  rw [one_div, Real.arctan_inv_of_pos hQ]; ring

end Mathri.Real
