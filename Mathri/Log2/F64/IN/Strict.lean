/-
**`log2_in` encloses `log2 x` strictly** (`Mathri.F64.EnclX`) on every finite `x > 0` that is no
power of two, from its promise (`Log2SpecIn64`, an enclosure): the axiom `Mathri.TMD.log2_in_tmd`
keeps every binary64 away from `log2 x`, and `|log2 x| ≥ |log x| ≥ 2^-54`
(`Mathri.Log.abs_log_ge`).

The promise leaves out the powers of two, where `log2 x` is an integer and it does not state
`[log2 x, log2 x]`.
-/
module

public import Mathri.Log2.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.Log.F64.IN.Strict
import Mathri.Log2.F64.IN.TMD

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`log2_in` encloses `log2 x` strictly** on every finite `x > 0` that is no power of two. -/
theorem log2_strict {f : Binary64 → Binary64 × Binary64} (h : Log2Spec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : 0 < val x ∧ ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n) :
    EnclX (f x).1 (f x).2 (Real.logb 2 (val x)) := by
  refine enclX_of_ne (h.1 x hx hd.1) (fun z hz e => ?_) ?_
  · have := Mathri.TMD.log2_in_tmd x hx hd.1 hd.2 z hz
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by unfold Mathri.TMD.log2B; positivity))
  · have h1 : val x ≠ 1 := by simpa using hd.2 0
    have hg := Mathri.Log.abs_log_ge hx hd.1 h1
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.logb, abs_div, abs_of_pos hl, le_div_iff₀ hl, zpow_neg]
    norm_num at hg ⊢
    linarith only [hg, hl1]

end Mathri.Log2
