/-
**`log_in` encloses `log x` strictly** (`Mathri.F64.EnclX`) on every finite `x > 0` but `1`, from
its promise (`LogSpec64In`, an enclosure): the axiom `Mathri.TMD.log_in_tmd` keeps every binary64
away from `log x`, and `|log x| ≥ 2^-54` (`abs_log_ge`), since the binary64 numbers next to `1` are
`1 + 2^-52` and `1 - 2^-53`.

The promise leaves out `x = 1`, where `log x = 0` and it does not state `[0, 0]`.
-/
module

public import Mathri.Log.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.Log.F64.IN.TMD

@[expose] public section

namespace Mathri.Log

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`|log x| ≥ 2^-54`** on a positive binary64 `x ≠ 1`. -/
theorem abs_log_ge {x : Binary64} (hx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≠ 1) :
    1 / 2 ^ 54 ≤ |Real.log (val x)| := by
  rcases grid_near_one (onGrid_val hx) h1 with hg | hg
  · have hl := Real.one_sub_inv_le_log_of_pos h0
    have hi : (val x)⁻¹ ≤ (1 + 2 ^ (-52 : ℤ))⁻¹ := inv_anti₀ (by positivity) hg
    rw [zpow_neg] at hi
    norm_num at hi
    refine le_trans ?_ (le_abs_self _)
    linarith only [hl, hi]
  · have hl := Real.log_le_sub_one_of_pos h0
    rw [zpow_neg] at hg
    norm_num at hg
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hl, hg]

/-- **`log_in` encloses `log x` strictly** on every finite `x > 0` but `1`. -/
theorem log_strict {f : Binary64 → Binary64 × Binary64} (h : LogSpec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : 0 < val x ∧ val x ≠ 1) :
    EnclX (f x).1 (f x).2 (Real.log (val x)) := by
  refine enclX_of_ne (h.1 x hx hd.1) (fun z hz e => ?_) ?_
  · have := Mathri.TMD.log_in_tmd x hx hd.1 hd.2 z hz
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by unfold Mathri.TMD.logB; positivity))
  · refine le_trans ?_ (abs_log_ge hx hd.1 hd.2)
    rw [zpow_neg]; norm_num

end Mathri.Log
