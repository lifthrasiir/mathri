/-
Two facts of the binary64 fast-path tests of the interval versions (`Mathri.Sin.zStep` and its
kin): magnitude words order magnitudes (`abs_lt_of_mag`), and `RN(a - b)` is exact for `a`, `b` of
one sign within a factor of two (`sterbenz_of_mul_pos`, Sterbenz's lemma whatever the sign).
-/
module

public import Mathri.F64.Mode
import Mathri.F64.EndsZ
import Mathri.F64.Interval
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Of two finite binary64 numbers, the one whose word without its sign is smaller has the smaller
magnitude. -/
theorem abs_lt_of_mag {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < ExecFloat.Binary.toNatBits b % 2 ^ 63) :
    |val a| < |val b| := by
  rw [abs_val_word ha, abs_val_word hb]
  exact wordVal_lt h

/-- `RN` of a difference of two values of one sign within a factor of two is exact. -/
theorem sterbenz_of_mul_pos {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hab : 0 < a * b)
    (h1 : |a| ≤ 2 * |b|) (h2 : |b| ≤ 2 * |a|) : Model.roundAt fmt (a - b) = a - b := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hab) with hn | hp
  · have hbn : b < 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with h | h
      · exact absurd h.1 (not_lt.2 hn.le)
      · exact h.2
    rw [abs_of_neg hn, abs_of_neg hbn] at h1 h2
    have := sterbenz (onGrid_neg ha) (onGrid_neg hb) (u := -a) (v := -b) (by linarith only [h1])
      (by linarith only [h2])
    rw [show -a - -b = -(a - b) by ring, Model.roundAt_neg_nearest] at this
    linarith only [this]
  · have hbp : 0 < b := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with h | h
      · exact h.2
      · exact absurd h.1 (not_lt.2 hp.le)
    rw [abs_of_pos hp, abs_of_pos hbp] at h1 h2
    exact sterbenz ha hb h1 h2

end Mathri.F64
