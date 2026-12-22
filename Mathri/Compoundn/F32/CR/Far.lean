/-
`(1 + x)^n` far from every rounding boundary of binary32 (`CmFar`): from the axiom
`Mathri.TMD.compoundnf_tmd` where it applies, in closed form elsewhere.

* `|n·log(1 + x)| < 2^-26` (`cmFar_near`, every `|x| < 2^-89`, `x = 0` and `n = 0` included):
  `v = (1 + x)^n` lies strictly between the midpoints `1 - 2^-25` and `1 + 2^-24` around `1`, so
  everything within `2^-130·v` of it rounds to `1`. On which side of `1` `v` lies is the sign of
  `n·x` (`cmFar_near_side`), for the directed ends.
* `n = 1` is left to the program (the binary32 add), and `v` outside `[2^-151, 2^128]` to the
  overflow and underflow decisions, so `cmFar` asks for the range.
-/
module

public import Mathri.Compoundn.F32.CR.TMD
public import Mathri.F32.RoundNear
import Mathri.Pow.F32.CR.Far

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 Mathri.Pow FloatLib.Floats Formats.BinaryInterchange

/-- `v` rounds as everything within `2^-130·v` of it, or is the midpoint of the two roundings. -/
def CmFar (v : ℝ) : Prop :=
  Model.roundAt fmt (v - v / 2 ^ 130) = Model.roundAt fmt (v + v / 2 ^ 130) ∨
    2 * v = Model.roundAt fmt (v - v / 2 ^ 130) + Model.roundAt fmt (v + v / 2 ^ 130)

/-- `v` near `1`, away from the midpoints around it by `2^-120`: `CmFar`. -/
theorem cmFar_one {v : ℝ} (h1 : 1 - 1 / 2 ^ 25 + 1 / 2 ^ 120 ≤ v)
    (h2 : v ≤ 1 + 1 / 2 ^ 24 - 1 / 2 ^ 120) : CmFar v := by
  left
  have hv2 : v ≤ 2 := by linarith only [h2]
  have hb1 : v / 2 ^ 130 ≤ 2 / 2 ^ 130 := div_le_div_of_nonneg_right hv2 (by norm_num)
  have hb0 : 0 ≤ v / 2 ^ 130 := div_nonneg (by linarith only [h1]) (by norm_num)
  have c1 : (2 : ℝ) / 2 ^ 130 < 1 / 2 ^ 120 := by norm_num
  rw [roundAt_one (by linarith only [h1, hb1, c1]) (by linarith only [h2, hb0]),
    roundAt_one (by linarith only [h1, hb0]) (by linarith only [h2, hb1, c1])]

/-- **Near `1`**: `exp a` for `|a| < 2^-26` is far from every boundary. -/
theorem cmFar_exp {a : ℝ} (h1 : -(1 / 2 ^ 26) < a) (h2 : a < 1 / 2 ^ 26) : CmFar (Real.exp a) := by
  apply cmFar_one
  · have := Real.add_one_le_exp a
    have c : (1 : ℝ) - 1 / 2 ^ 25 + 1 / 2 ^ 120 ≤ 1 - 1 / 2 ^ 26 := by norm_num
    linarith only [this, h1, c]
  · have hB : Real.exp a ≤ Real.exp (1 / 2 ^ 26) := Real.exp_le_exp.2 h2.le
    have hB' := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2 ^ 26) (by norm_num)
      (by norm_num)
    have c : (1 : ℝ) / (1 - 1 / 2 ^ 26) ≤ 1 + 1 / 2 ^ 24 - 1 / 2 ^ 120 := by norm_num
    linarith only [hB, hB', c]

/-- The side of `1` on which `exp a` lies, for the directed ends: `1 < exp a < 1 + 2^-25` for
`0 < a < 2^-26`, `1 - 2^-26 < exp a < 1` for `-2^-26 < a < 0`. -/
theorem cmFar_near_side {a : ℝ} (h1 : -(1 / 2 ^ 26) < a) (h2 : a < 1 / 2 ^ 26) :
    (0 < a → 1 < Real.exp a ∧ Real.exp a < 1 + 1 / 2 ^ 25) ∧
    (a < 0 → 1 - 1 / 2 ^ 26 < Real.exp a ∧ Real.exp a < 1) := by
  refine ⟨fun h0 => ⟨Real.one_lt_exp_iff.2 h0, ?_⟩, fun h0 => ⟨?_, Real.exp_lt_one_iff.2 h0⟩⟩
  · have hB : Real.exp a ≤ Real.exp (1 / 2 ^ 26) := Real.exp_le_exp.2 h2.le
    have hB' := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2 ^ 26) (by norm_num)
      (by norm_num)
    have c : (1 : ℝ) / (1 - 1 / 2 ^ 26) < 1 + 1 / 2 ^ 25 := by norm_num
    linarith only [hB, hB', c]
  · have := Real.add_one_le_exp a
    linarith only [this, h1]

/-- `(1 + x)^n = exp (n·log (1 + x))`. -/
theorem onePlus_zpow_eq_exp {y : ℝ} (hy : 0 < y) (n : ℤ) : y ^ n = Real.exp (n * Real.log y) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hy, mul_comm]

/-- **`(1 + x)^n` is far from every rounding boundary**, for finite `x > -1`, `n ≠ 1` in the
range of `int64_t`, and `2^-151 ≤ v ≤ 2^128`: in closed form near `1`, by the axiom elsewhere. -/
theorem cmf_far {x : Binary32} {n : ℤ} (hx : Fin32 x) (hx1 : -1 < val x) (hn1 : n ≠ 1)
    (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) (hv1 : 1 / 2 ^ 151 ≤ (1 + val x) ^ n)
    (hv2 : (1 + val x) ^ n ≤ 2 ^ 128) : CmFar ((1 + val x) ^ n) := by
  have hpos : (0 : ℝ) < 1 + val x := by linarith only [hx1]
  by_cases hx0 : val x = 0
  · rw [hx0, add_zero, one_zpow]
    exact cmFar_one (by norm_num) (by norm_num)
  by_cases hs : |(n : ℝ) * Real.log (1 + val x)| < 1 / 2 ^ 26
  · rw [onePlus_zpow_eq_exp hpos]
    exact cmFar_exp (by linarith only [(abs_lt.1 hs).1]) (by linarith only [(abs_lt.1 hs).2])
  · exact Mathri.TMD.compoundnf_tmd x n hx hx1 hx0 hn0 hn2 hn1 (not_lt.1 hs) hv1 hv2

end Mathri.Compoundn
