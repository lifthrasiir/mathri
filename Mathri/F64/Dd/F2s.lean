/-
Fast2Sum at any magnitude, `ddl_f2s`: the pair `(RN(a + b), b - (s - a))` is exact, its low
part at most `2^-52` of its high part. Its first step is `ddl_first_exact` (`Mathri.F64.TwoSum`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- One rounding, with `η = 2^-1075` as a numeral. -/
theorem rn75 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075 := by
  have h := roundAt_err z
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  rwa [hu, hη] at h

/-- **Fast2Sum** `(s, b - (s - a))`, `s = RN(a + b)`, for `|b| ≤ |a|` or a sum below `2^-1021`:
exact, and the low part at most `2^-52` of the high part. -/
theorem ddl_f2s {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 60)
    (hab : |val b| ≤ |val a| ∨ |val a + val b| < 2 ^ (-1021 : ℤ)) :
    Fin64 (a + b) ∧ Fin64 (b - (a + b - a)) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧
      val (a + b) + val (b - (a + b - a)) = val a + val b ∧
      |val (b - (a + b - a))| ≤ |val (a + b)| / 2 ^ 52 := by
  have ga := onGrid_val fa
  have gb := onGrid_val fb
  have hb : |val b| ≤ 2 ^ 61 := by
    rcases hab with h | h
    · exact h.trans (ha.trans (by norm_num))
    · have h1 := abs_sub_abs_le_abs_sub (val b) (-val a)
      rw [sub_neg_eq_add, add_comm, abs_neg] at h1
      have h2 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ 60 + 1 ≤ 2 ^ 61 := by norm_num
      linarith only [h1, h, h2, ha, h3]
  have hs0 : |val a + val b| ≤ 2 ^ 62 := by
    have := abs_add_le (val a) (val b)
    have h3 : (2 : ℝ) ^ 60 + 2 ^ 61 ≤ 2 ^ 62 := by norm_num
    linarith only [this, ha, hb, h3]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fs : Fin64 (a + b) := add_fin fa fb (by linarith only [hs0, big])
  have vs := add_val fs
  set S := val (a + b) with hS
  have es := rn75 (val a + val b)
  rw [← vs] at es
  have hSb : |S| ≤ 2 ^ 63 := by
    have := abs_le_of_sub es
    have h1 : (1 : ℝ) / 2 ^ 53 * |val a + val b| ≤ 2 ^ 9 := by
      have := mul_le_mul_of_nonneg_left hs0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      linarith only [this]
    have h2 : (2 : ℝ) ^ 62 + 2 ^ 9 + 1 / 2 ^ 1075 ≤ 2 ^ 63 := by norm_num
    linarith only [this, hs0, h1, h2]
  -- the first step is exact
  have g1 : OnGrid (val a - S) := by
    rcases hab with h | h
    · rw [vs]; exact ddl_first_exact ga gb h
    · have g := onGrid_add_small ga gb h
      rw [vs, roundAt_of_onGrid g, show val a - (val a + val b) = -val b by ring]
      exact onGrid_neg gb
  have g1' : OnGrid (S - val a) := by
    have := onGrid_neg g1; rwa [neg_sub] at this
  have fd : Fin64 (a + b - a) := sub_fin fs fa (by
    have := abs_sub S (val a)
    have h3 : (2 : ℝ) ^ 63 + 2 ^ 60 ≤ 2 ^ 64 := by norm_num
    linarith only [this, hSb, ha, h3, big])
  have vd : val (a + b - a) = S - val a := sub_exact fd g1'
  have g2 : OnGrid (val b - val (a + b - a)) := by
    rw [vd, show val b - (S - val a) = val a + val b - S by ring, vs]
    exact add_err_onGrid ga gb
  have fl : Fin64 (b - (a + b - a)) := sub_fin fb fd (by
    rw [vd]
    have h1 := abs_sub (val b) (S - val a)
    have h2 := abs_sub S (val a)
    have h3 : (2 : ℝ) ^ 61 + 2 ^ 63 + 2 ^ 60 ≤ 2 ^ 64 := by norm_num
    linarith only [h1, h2, hb, hSb, ha, h3, big])
  have vl : val (b - (a + b - a)) = val a + val b - S := by
    rw [sub_exact fl g2, vd]; ring
  refine ⟨fs, fl, vs, by rw [vl]; ring, ?_⟩
  rw [vl]
  by_cases hsm : |val a + val b| < 2 ^ (-1021 : ℤ)
  · have g := onGrid_add_small ga gb hsm
    have e : S = val a + val b := by rw [vs, roundAt_of_onGrid g]
    rw [e, sub_self, abs_zero]
    positivity
  · rw [not_lt] at hsm
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 54 * 2 ^ (-1021 : ℤ) := by
      rw [show (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]; norm_num
    have hη' := mul_le_mul_of_nonneg_left hsm (show (0 : ℝ) ≤ 1 / 2 ^ 54 by norm_num)
    rw [abs_sub_comm] at es
    have h1 := abs_sub_abs_le_abs_sub (val a + val b) S
    rw [div_eq_mul_one_div, mul_comm]
    have h0 := abs_nonneg (val a + val b)
    linarith only [es, hη, hη', h1, h0]

end Mathri.F64
