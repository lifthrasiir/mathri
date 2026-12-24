/-
The final sum of `Mathri.Log2.ddLog2`: `t + ph` by 2Sum (exact), the low parts `tl + pl3` and the
2Sum's error added in two roundings, then Fast2Sum (exact, `ddl_f2s`). The pair is within
`2^-95 + 2^-107 + |t + ph|·2^-105` of `t + ph + tl + pl3`, its low part at most `2^-52` of its
high part (`ddl_sum`). Fast2Sum needs `|lo| ≤ |sh|`: from `|t + ph| ≥ 1/1000`, or, when `t = 0`,
from `pl3` small against `ph` (else the sum is subnormal, hence exact).
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.F64.Dd.F2s
import Mathri.F64.TwoSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem rn_zero_add {x : Binary64} (fx : Fin64 x) :
    Model.roundAt fmt (0 + val x) = val x := by
  rw [zero_add]; exact roundAt_of_onGrid (onGrid_val fx)

set_option maxHeartbeats 400000 in
/-- **The final sum.** -/
theorem ddl_sum {t tl ph pl3 : Binary64} (ft : Fin64 t) (ftl : Fin64 tl) (fph : Fin64 ph)
    (fpl3 : Fin64 pl3) (ht : |val t| ≤ 1075) (htl : |val tl| ≤ 1 / 2 ^ 43)
    (hph : |val ph| ≤ 1 / 150) (hpl3 : |val pl3| ≤ 1 / 2 ^ 56)
    (hcase : (val t = 0 ∧ val tl = 0 ∧ |val pl3| ≤ |val ph| / 2 ^ 49 + 1 / 2 ^ 1065) ∨
      1 / 1000 ≤ |val t + val ph|) :
    let sh := t + ph
    let bb := sh - t
    let err := (t - (sh - bb)) + (ph - bb)
    let lo := err + (tl + pl3)
    let H := sh + lo
    Fin64 H ∧ Fin64 (lo - (H - sh)) ∧ |val (lo - (H - sh))| ≤ |val H| / 2 ^ 52 ∧
      |val H + val (lo - (H - sh)) - (val t + val ph + val tl + val pl3)| ≤
        1 / 2 ^ 95 + 1 / 2 ^ 107 + |val t + val ph| / 2 ^ 105 := by
  intro sh bb err lo H
  obtain ⟨fsh, ferr, vsh, vse⟩ := Mathri.F64.t2s_spec ft fph (ht.trans (by norm_num))
    (hph.trans (by norm_num))
  have fsh' : Fin64 sh := fsh
  have ferr' : Fin64 err := ferr
  have vsh' : val sh = Model.roundAt fmt (val t + val ph) := vsh
  have vse' : val sh + val err = val t + val ph := vse
  clear fsh ferr vsh vse
  set S := val t + val ph with hS
  have hS0 : |S| ≤ 1076 := by
    have := abs_add_le (val t) (val ph); linarith only [this, ht, hph]
  have esh := rn75 S
  rw [← vsh'] at esh
  have aerr : |val err| ≤ 1 / 2 ^ 53 * |S| + 1 / 2 ^ 1075 := by
    rw [show val err = -(val sh - S) by linarith only [vse'], abs_neg]; exact esh
  -- `v = RN(tl + pl3)`
  have xv : |val tl + val pl3| ≤ 1 / 2 ^ 43 + 1 / 2 ^ 56 :=
    (abs_add_le _ _).trans (by linarith only [htl, hpl3])
  have fv : Fin64 (tl + pl3) := add_fin ftl fpl3 (xv.trans (by norm_num))
  have vv : val (tl + pl3) = Model.roundAt fmt (val tl + val pl3) := add_val fv
  have ev := rn75 (val tl + val pl3)
  rw [← vv] at ev
  have av : |val (tl + pl3)| ≤ 1 / 2 ^ 43 + 1 / 2 ^ 55 := by
    have := abs_le_of_sub ev
    have h := mul_le_mul_of_nonneg_left xv (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 56 + 1 / 2 ^ 53 * (1 / 2 ^ 43 + 1 / 2 ^ 56) +
      1 / 2 ^ 1075 ≤ 1 / 2 ^ 43 + 1 / 2 ^ 55 := by norm_num
    linarith only [this, h, xv, h2]
  -- `lo = RN(err + v)`
  have hS1 : 1 / 2 ^ 53 * |S| ≤ 1 / 2 ^ 42 := by
    have := mul_le_mul_of_nonneg_left hS0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this]
  have xlo : |val err + val (tl + pl3)| ≤
      1 / 2 ^ 53 * |S| + 1 / 2 ^ 1075 + (1 / 2 ^ 43 + 1 / 2 ^ 55) :=
    (abs_add_le _ _).trans (by linarith only [aerr, av])
  have flo : Fin64 lo := add_fin ferr' fv (by
    linarith only [xlo, hS1, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vlo : val lo = Model.roundAt fmt (val err + val (tl + pl3)) := add_val flo
  have elo := rn75 (val err + val (tl + pl3))
  rw [← vlo] at elo
  have alo : |val lo| ≤ 1 / 2 ^ 40 := by
    have := abs_le_of_sub elo
    have h := mul_le_mul_of_nonneg_left xlo (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 1075 + (1 / 2 ^ 43 + 1 / 2 ^ 55) + 1 / 2 ^ 53 * (1 / 2 ^ 42 +
      1 / 2 ^ 1075 + (1 / 2 ^ 43 + 1 / 2 ^ 55)) + 1 / 2 ^ 1075 + 1 / 2 ^ 42 ≤ 1 / 2 ^ 40 := by
      norm_num
    have h3 := mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h, hS1, h2, h3]
  have ash : |val sh| ≤ 2 ^ 60 := by
    have := abs_le_of_sub esh
    linarith only [this, hS0, hS1]
  -- Fast2Sum
  have hcond : |val lo| ≤ |val sh| ∨ |val sh + val lo| < 2 ^ (-1021 : ℤ) := by
    rcases hcase with ⟨t0, tl0, hsm⟩ | hbig
    · have e1 : val sh = val ph := by rw [vsh', hS, t0]; exact rn_zero_add fph
      have e2 : val err = 0 := by linarith only [vse', e1, t0]
      have e3 : val (tl + pl3) = val pl3 := by rw [vv, tl0]; exact rn_zero_add fpl3
      have e4 : val lo = val pl3 := by rw [vlo, e2, e3]; exact rn_zero_add fpl3
      rw [e1, e4]
      by_cases hp : 1 / 2 ^ 1064 ≤ |val ph|
      · left
        have : |val ph| / 2 ^ 49 + 1 / 2 ^ 1065 ≤ |val ph| := by linarith only [hp]
        exact hsm.trans this
      · right
        rw [not_le] at hp
        have := abs_add_le (val ph) (val pl3)
        have h2 : (1 : ℝ) / 2 ^ 1064 + (1 / 2 ^ 1064 / 2 ^ 49 + 1 / 2 ^ 1065) <
            1 / 2 ^ 1021 := by norm_num
        rw [show (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]
        have h3 : |val ph| / 2 ^ 49 ≤ 1 / 2 ^ 1064 / 2 ^ 49 :=
          div_le_div_of_nonneg_right hp.le (by norm_num)
        linarith only [this, hsm, hp, h2, h3]
    · left
      have h1 := abs_sub_abs_le_abs_sub S (val sh)
      rw [abs_sub_comm] at esh
      linarith only [h1, esh, hbig, alo, hS1]
  obtain ⟨fH, fL, -, vHL, hL⟩ := ddl_f2s fsh' flo ash hcond
  refine ⟨fH, fL, hL, ?_⟩
  have e : val H + val (lo - (H - sh)) - (val t + val ph + val tl + val pl3) =
      (val lo - (val err + val (tl + pl3))) + (val (tl + pl3) - (val tl + val pl3)) := by
    have : val H + val (lo - (H - sh)) = val sh + val lo := vHL
    rw [this]; linarith only [vse']
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left xlo (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left xv (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1075 + (1 / 2 ^ 43 + 1 / 2 ^ 55)) + 1 / 2 ^ 1075 +
      (1 / 2 ^ 53 * (1 / 2 ^ 43 + 1 / 2 ^ 56) + 1 / 2 ^ 1075) ≤ 1 / 2 ^ 95 + 1 / 2 ^ 107 := by
    norm_num
  have h4 : 1 / 2 ^ 53 * (1 / 2 ^ 53 * |S|) = |S| / 2 ^ 106 := by ring
  have h5 : |S| / 2 ^ 106 ≤ |S| / 2 ^ 105 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
  linarith only [elo, ev, h, h2, h3, h4, h5]

end Mathri.Log2
