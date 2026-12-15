/-
**`exp2_in` encloses `2^x` strictly** (`Mathri.F64.EnclX`) on every finite `x ≥ -1074` that is not
an integer below `1024`, from its promise (`Exp2Spec64In`, an enclosure): there `2^x` is no binary64
and at least `2^-1074`. Below `2^-56` in magnitude `2^x = e^(x·log 2)` lies strictly between `1` and
a neighbor of it (`Mathri.Exp.exp_tiny_ne`), from `2^-56` up to `1024` the axiom
`Mathri.TMD.exp2_in_tmd` keeps every binary64 away, and from `1024` up `2^x` is beyond the largest
finite value.

The promise leaves out the integers from `-1074` to `1023` (`2^x` a binary64: `[2^x, 2^x]`, which it
does not state) and the inputs below `-1074`, where `2^x < 2^-1074` and the promise does not give
the sign of a zero lower end.
-/
module

public import Mathri.Exp2.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.Exp.F64.IN.Strict
import Mathri.Exp2.F64.IN.TMD

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`exp2_in` encloses `2^x` strictly** on every finite `x ≥ -1074` but the integers below
`1024`. -/
theorem exp2_strict {f : Binary64 → Binary64 × Binary64} (h : Exp2Spec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : -1074 ≤ val x ∧ (1024 ≤ val x ∨ ∀ n : ℤ, val x ≠ n)) :
    EnclX (f x).1 (f x).2 ((2 : ℝ) ^ val x) := by
  have hpos : (0 : ℝ) < 2 ^ val x := Real.rpow_pos_of_pos (by norm_num) _
  refine enclX_of_ne (h.1 x hx) ?_ ?_
  · by_cases hb : 1024 ≤ val x
    · apply ne_of_big
      rw [abs_of_pos hpos]
      refine max_lt_two_1024.trans_le ?_
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hb
      rwa [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hn : ∀ n : ℤ, val x ≠ n := hd.2.resolve_left hb
    have h0 : val x ≠ 0 := by simpa using hn 0
    by_cases ht : |val x| < 1 / 2 ^ 56
    · rw [Real.rpow_def_of_pos (by norm_num)]
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl1 := Real.log_two_lt_d9
      refine Exp.exp_tiny_ne (mul_ne_zero hl.ne' h0) ?_
      rw [abs_mul, abs_of_pos hl]
      have := abs_nonneg (val x)
      nlinarith only [ht, hl1, this, hl]
    · intro z hz e
      have := Mathri.TMD.exp2_in_tmd x hx (by linarith only [hd.1]) (not_le.1 hb) (not_lt.1 ht) hn
        z hz
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by unfold Mathri.TMD.exp2B; positivity))
  · rw [abs_of_pos hpos, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hd.1)

end Mathri.Exp2
