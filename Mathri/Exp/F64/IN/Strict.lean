/-
**`exp_in` encloses `e^x` strictly** (`Mathri.F64.EnclX`) on every finite `x ≠ 0` from
`-1074·log 2` up, from its promise (`ExpSpec64In`, an enclosure): there `e^x` is no binary64 and at
least `2^-1074`. Below `2^-53` in magnitude `e^x` lies strictly between `1` and a neighbor of it
(`exp_tiny_ne`), from `2^-53` up to `1024·log 2` the axiom `Mathri.TMD.exp_in_tmd` keeps every
binary64 away, and above it `e^x` is beyond the largest finite value.

The promise leaves out `x = 0` (`[1, 1]`, which it does not state) and the inputs below
`-1074·log 2`, where `e^x < 2^-1074` and the promise does not give the sign of a zero lower end.
-/
module

public import Mathri.Exp.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX
import Mathri.Exp.F64.IN.TMD

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **Off zero and below `2^-53` in magnitude, `e^t` is no binary64**: it lies strictly between `1`
and `1 + 2^-52`, or between `1 - 2^-53` and `1`. -/
theorem exp_tiny_ne {t : ℝ} (h0 : t ≠ 0) (h : |t| < 1 / 2 ^ 53) :
    ∀ z : Binary64, Fin64 z → val z ≠ Real.exp t := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h
    have h1 := Real.add_one_lt_exp h0
    have h2 : Real.exp t < 1 := by simpa using Real.exp_lt_exp.2 hn
    refine ne_of_gap onGrid_one_sub (E := -1) (by rw [zpow_neg]; norm_num) ?_ ?_
    · rw [zpow_neg]; norm_num; linarith only [h, h1]
    · norm_num; linarith only [h2, hn]
  · rw [abs_of_pos hp] at h
    have h1 := Real.exp_bound_div_one_sub_of_interval' hp (by linarith only [h])
    have h2 : 1 / (1 - t) < 1 + 2 ^ (0 - 52 : ℤ) := by
      rw [div_lt_iff₀ (by linarith only [h])]; norm_num; nlinarith only [h, hp]
    exact ne_of_gap (a := 1) (E := 0) (by simpa using onGrid_int 1 (by norm_num)) (by norm_num)
      (by simpa using Real.exp_lt_exp.2 hp) (h1.trans h2)

/-- `2^k = e^(k·log 2)`. -/
theorem two_zpow_eq_exp (k : ℤ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- **`exp_in` encloses `e^x` strictly** on every finite `x ≠ 0` from `-1074·log 2` up. -/
theorem exp_strict {f : Binary64 → Binary64 × Binary64} (h : ExpSpec64In f) (x : Binary64)
    (hx : Fin64 x) (hd : val x ≠ 0 ∧ -1074 * Real.log 2 ≤ val x) :
    EnclX (f x).1 (f x).2 (Real.exp (val x)) := by
  refine enclX_of_ne (h.1 x hx) ?_ ?_
  · by_cases hb : 1024 * Real.log 2 ≤ val x
    · apply ne_of_big
      rw [abs_of_pos (Real.exp_pos _)]
      refine max_lt_two_1024.trans_le ?_
      have := two_zpow_eq_exp 1024
      push_cast at this
      rw [show (2 : ℝ) ^ 1024 = 2 ^ (1024 : ℤ) by norm_num, this]
      exact Real.exp_le_exp.2 hb
    by_cases ht : |val x| < 1 / 2 ^ 53
    · exact exp_tiny_ne hd.1 ht
    · intro z hz e
      have := Mathri.TMD.exp_in_tmd x hx hd.2 (not_le.1 hb) (not_lt.1 ht) z hz
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by unfold Mathri.TMD.expInB; split_ifs <;> positivity))
  · rw [abs_of_pos (Real.exp_pos _), two_zpow_eq_exp]
    push_cast
    exact Real.exp_le_exp.2 hd.2

end Mathri.Exp
