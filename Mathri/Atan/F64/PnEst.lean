/-
Helpers of the generated polynomial evaluations of the binary64 `atan`, `asin` and `acos` pN
programs (`Mathri.Atan.F64.P<N>.*Poly`):

* `pn_shift`: `y = RN(w - 1/2)` within `2^-54 + 2^-200` of `w - 1/2`, for `0 ≤ w ≤ 1` (Estrin's
  scheme on `y` has smaller rounding errors than on `w` for the alternating coefficients of `atan`);
* `hb_abs_le'`: `|hb l x| ≤ hbAbs l b` for `|x| ≤ b`.
-/
module

public import Mathri.Atan.F64.P0.SqRed
public import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh

set_option exponentiation.threshold 2000

/-- `y = RN(w - 1/2)` for `0 ≤ w ≤ 1`. -/
theorem pn_shift {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1) :
    Fin64 (w - d64 wHalf64) ∧ |val (w - d64 wHalf64) - (val w - 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 ∧
      |val w - 1 / 2| ≤ 1 / 2 := by
  obtain ⟨fh, vh⟩ := sq_half
  have hw : |val w| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hh : |val (d64 wHalf64)| ≤ 1 := by rw [vh]; norm_num
  obtain ⟨f, e, -⟩ := rn_sub fw fh hw hh (by norm_num)
  rw [vh] at e
  have hb : |val w - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  refine ⟨f, ?_, hb⟩
  have := weaken_η e
  linarith only [this, hb]

/-- `|hb l x| ≤ hbAbs l b` for `|x| ≤ b`. -/
theorem hb_abs_le' (cs : List ℚ) {x : ℝ} {b : ℚ} (h : |x| ≤ b) : |hb cs x| ≤ hbAbs cs b := by
  have hb0 : (0 : ℝ) ≤ b := (abs_nonneg x).trans h
  induction cs with
  | nil => simp [hb, hbAbs]
  | cons c cs ih =>
    simp only [hb, hbAbs]; push_cast
    have h1 : |x * hb cs x| ≤ b * hbAbs cs b := by
      rw [abs_mul]; exact mul_le_mul h ih (abs_nonneg _) hb0
    exact (abs_add_le _ _).trans (by linarith only [h1])

end Mathri.Atan
