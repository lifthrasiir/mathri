/-
Helpers of the generated polynomial evaluations of the binary64 `atan`, `asin` and `acos` pN
programs (`Mathri.Atan.F64.P<N>.*Poly`):

* `pn_shift`: `y = RN(w - 1/2)` within `2^-54 + 2^-200` of `w - 1/2`, for `0 ≤ w ≤ 1` (Estrin's
  scheme on `y` has smaller rounding errors than on `w` for the alternating coefficients of `atan`);
* `hb_abs_le'`: `|hb l x| ≤ hbAbs l b` for `|x| ≤ b`;
* `sq_addB`: one rounded addition on inexact operands (the FMA-free evaluations add after a
  `sq_mulB`).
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

/-- One rounded addition on inexact operands. -/
theorem sq_addB {a b : Binary64} {A B EA EB MA MB M E : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (hA : |A| ≤ MA) (hB : |B| ≤ MB)
    (hM : MA + MB ≤ M) (hE : EA + EB + ((MA + EA) + (MB + EB)) / 2 ^ 53 + 1 / 2 ^ 200 ≤ E)
    (hbig : (MA + EA) + (MB + EB) ≤ 2 ^ 60) :
    Fin64 (a + b) ∧ |val (a + b) - (A + B)| ≤ E ∧ |A + B| ≤ M := by
  have hEA : 0 ≤ EA := (abs_nonneg _).trans ea
  have hEB : 0 ≤ EB := (abs_nonneg _).trans eb
  have ha : |val a| ≤ MA + EA := by have := abs_le_of_sub ea; linarith only [this, hA]
  have hb : |val b| ≤ MB + EB := by have := abs_le_of_sub eb; linarith only [this, hB]
  obtain ⟨f, e, -⟩ := rn_add fa fb ha hb (hbig.trans (by norm_num))
  have e' := weaken_η e
  have hp : |val a + val b| ≤ (MA + EA) + (MB + EB) := (abs_add_le _ _).trans (add_le_add ha hb)
  refine ⟨f, ?_, ((abs_add_le _ _).trans (add_le_add hA hB)).trans hM⟩
  have h1 := abs_sub_le (val (a + b)) (val a + val b) (A + B)
  have h2 : |val a + val b - (A + B)| ≤ EA + EB := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add ea eb)
  have h3 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [h1, h2, e', hp, hE, h3]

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
