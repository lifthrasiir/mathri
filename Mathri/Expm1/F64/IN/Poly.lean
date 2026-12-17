/-
The polynomial path of the binary64 `expm1_in` on `2^-54 ≤ |x| < 1/16`: past the test, the step
toward zero truncates `e^x - 1` strictly (`emPolyStep_trunc`).

`Mathri.Expm1.emPolyP_spec` gives the error `B = emPolyD |x|` of `s + l` and the width `w`; the
test (`Mathri.Expm1.emW_near`) also needs `|l| ≤ |e^x - 1|/8`, which follows from `|l|·2^-53 ≤ w`
and an upper bound on `w ≈ 2·2^-53·|x|³ + 4·2^-106·|x|` (`emPoly_wUp`).
-/
module

public import Mathri.Expm1.F64.PolyPath
public import Mathri.F64.EndsZ
import Mathri.Expm1.F64.IN.Near
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The width from above**: `w ≤ 2^-50·|x|³ + 2^-100·|x|`. -/
theorem emPoly_wUp {x x2h : Binary64} (hx : Fin64 x) (f2 : Fin64 x2h) {a : ℝ} (ha : |val x| = a)
    (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a ≤ 1 / 16)
    (hP : |val x2h - val x ^ 2 / 2| ≤ a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200) :
    val (emAbs x * (x2h * d64 wKp + d64 wCw)) ≤ a ^ 3 / 2 ^ 50 + a / 2 ^ 100 := by
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hX2 : val x ^ 2 = a ^ 2 := by rw [← ha, sq_abs]
  rw [hX2] at hP
  have h2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [hpos, ha1]
  have h2' : 1 / 2 ^ 108 ≤ a ^ 2 := by nlinarith only [hpos, ha0]
  have bP := abs_le.1 hP
  have hP0 : 1 / 2 ^ 110 ≤ val x2h := by linarith only [bP.1, h2']
  have hP1 : val x2h ≤ 1 / 256 := by linarith only [bP.2, h2]
  obtain ⟨fK, vK⟩ := wKp_spec
  obtain ⟨fC, vC⟩ := wCw_spec
  have e51 : (2 : ℝ) ^ (-51 : ℤ) = 1 / 2 ^ 51 := by norm_num
  have aP : |val x2h| = val x2h := abs_of_pos (by linarith only [hP0])
  obtain ⟨fm, vm⟩ := mul_pow2 f2 fK vK (m1022 (by rw [aP]; linarith only [hP0]))
    (m1022 (by rw [e51, abs_mul, aP]; norm_num; linarith only [hP0]))
    (le1023 (by rw [e51, abs_mul, aP]; norm_num; linarith only [hP1]))
  rw [e51] at vm
  have am : |val (x2h * d64 wKp)| ≤ 1 := by rw [vm, abs_mul, aP]; norm_num; linarith only [hP1]
  have aC : |val (d64 wCw)| ≤ 1 := by rw [vC]; norm_num
  obtain ⟨fz, ez, -⟩ := rn_add fm fC am aC (by norm_num)
  set Z := val x2h * (1 / 2 ^ 51) + 1 / 2 ^ 104 with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [vm, vC, ← hZ] at ez
  have ez' := rnb ez (show |Z| ≤ Z from (abs_of_nonneg hZ0).le)
  have bz := abs_le.1 ez'
  have fA := abs_fin hx
  have vA := val_abs hx
  rw [ha] at vA
  rw [emAbs_eq]
  have azz : |val (x2h * d64 wKp + d64 wCw)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [bz.1, bz.2, hZ0, hP1, hZ]
  have aA : |val (ExecFloat.Binary.abs x)| ≤ 1 := by rw [vA, abs_of_pos hpos]; linarith only [ha1]
  obtain ⟨fw, ew, -⟩ := rn_mul fA fz aA azz (by norm_num)
  set Z' := val (x2h * d64 wKp + d64 wCw)
  rw [vA] at ew
  have hZ'0 : 0 ≤ Z' := by linarith only [bz.1, hZ, hP0]
  have ew' := rnb ew (show |a * Z'| ≤ a * Z' from (abs_of_nonneg (mul_nonneg hpos.le hZ'0)).le)
  have bw := abs_le.1 ew'
  -- `Z' ≤ (a²/2^52 + 2^-104)·(1 + 2^-52)`
  have hZ1 : Z ≤ a ^ 2 * 3 / 2 ^ 53 + 1 / 2 ^ 104 := by
    have : val x2h * (1 / 2 ^ 51) ≤ (a ^ 2 / 2 + a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200) * (1 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right (by linarith only [bP.2]) (by positivity)
    rw [hZ]; nlinarith only [this, h2']
  have hZ'1 : Z' ≤ a ^ 2 / 2 ^ 51 + 1 / 2 ^ 103 := by
    have : Z / 2 ^ 53 ≤ a ^ 2 * 3 / 2 ^ 106 + 1 / 2 ^ 157 := by
      have := div_le_div_of_nonneg_right hZ1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
      rw [show (a ^ 2 * 3 / 2 ^ 53 + 1 / 2 ^ 104) / 2 ^ 53 = a ^ 2 * 3 / 2 ^ 106 + 1 / 2 ^ 157 by ring] at this
      exact this
    linarith only [bz.2, hZ1, this, h2']
  have k : a * Z' ≤ a ^ 3 / 2 ^ 51 + a / 2 ^ 103 := by
    have := mul_le_mul_of_nonneg_left hZ'1 hpos.le
    nlinarith only [this]
  have k2 : a * Z' / 2 ^ 53 ≤ a / 2 ^ 104 := by
    have : a ^ 3 ≤ a / 256 := by nlinarith only [h2, hpos]
    have k' : a * Z' / 2 ^ 53 ≤ (a ^ 3 / 2 ^ 51 + a / 2 ^ 103) / 2 ^ 53 :=
      div_le_div_of_nonneg_right k (by positivity)
    rw [show (a ^ 3 / 2 ^ 51 + a / 2 ^ 103) / 2 ^ 53 = a ^ 3 / 2 ^ 104 + a / 2 ^ 156 by ring] at k'
    linarith only [k', this, hpos]
  have k3 : (1 : ℝ) / 2 ^ 200 ≤ a / 2 ^ 104 := by linarith only [ha0]
  have k4 : a ^ 3 / 2 ^ 51 ≤ a ^ 3 / 2 ^ 50 := by
    have : 0 ≤ a ^ 3 := by positivity
    linarith only [this]
  linarith only [bw.2, k, k2, k3, k4]

/-- **The width of the polynomial path from above.** -/
theorem emPolyP_wUp {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|) (ha1 : |val x| < 1 / 16) :
    val (emPolyP hor lo x).2.2 ≤ |val x| ^ 3 / 2 ^ 50 + |val x| / 2 ^ 100 := by
  set a := |val x| with had
  set X := val x with hXd
  clear_value a
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fH, vH⟩ := wHalfE_spec
  have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  obtain ⟨fh, vh⟩ := mul_pow2 hx fH vH (m1022 (by rw [← had]; linarith only [ha0]))
    (m1022 (by rw [e1, abs_mul, ← had]; norm_num; linarith only [ha0]))
    (le1023 (by rw [e1, abs_mul, ← had]; norm_num; linarith only [ha1]))
  rw [e1] at vh
  set hx' := x * d64 wHalfE
  have ah : |val hx'| = a / 2 := by rw [vh, abs_mul, ← had]; norm_num; ring
  obtain ⟨f2, e2, -⟩ := rn_mul hx fh (le_of_eq had.symm) (le_of_eq ah) (by nlinarith only [ha1, hpos])
  have hz2 : X * val hx' = X ^ 2 / 2 := by rw [vh]; ring
  rw [hz2] at e2
  have e2' := rnb e2 (show |X ^ 2 / 2| ≤ a ^ 2 / 2 by rw [abs_div, abs_two, abs_pow, ← had])
  rw [show a ^ 2 / 2 / 2 ^ 53 = a ^ 2 / 2 ^ 54 by ring] at e2'
  exact emPoly_wUp hx f2 had.symm ha0 ha1.le e2'

/-- `|e^x - 1|` against `|x|` on `|x| ≤ 1/16`. -/
theorem em_abs_near {X : ℝ} (h : |X| ≤ 1 / 16) :
    |X| * (15 / 16) ≤ |Real.exp X - 1| ∧ |Real.exp X - 1| ≤ |X| * (17 / 16) := by
  have hb := Real.abs_exp_sub_one_sub_id_le (x := X) (by linarith only [h])
  have hsq : X ^ 2 ≤ |X| / 16 := by
    rw [← sq_abs]; nlinarith only [h, abs_nonneg X]
  have r1 := abs_sub_abs_le_abs_sub (Real.exp X - 1) X
  have r2 := abs_sub_abs_le_abs_sub X (Real.exp X - 1)
  rw [abs_sub_comm X] at r2
  constructor <;> linarith only [hb, hsq, r1, r2]

set_option maxRecDepth 10000 in
/-- **The polynomial path's step**: past the test, `stepZ y d` truncates `e^x - 1` strictly. -/
theorem emPolyStep_trunc {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16)
    (ht : ExecFloat.Binary.toNatBits (emPolyP hor lo x).2.2 % 2 ^ 63 <
      ExecFloat.Binary.toNatBits ((emPolyP hor lo x).1 - ((emPolyP hor lo x).1 + (emPolyP hor lo x).2.1) +
        (emPolyP hor lo x).2.1) % 2 ^ 63) :
    TruncOK (stepZ ((emPolyP hor lo x).1 + (emPolyP hor lo x).2.1)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((emPolyP hor lo x).1 -
        ((emPolyP hor lo x).1 + (emPolyP hor lo x).2.1) + (emPolyP hor lo x).2.1))))
      (Real.exp (val x) - 1) := by
  obtain ⟨fs, fl, fw, hB, hW, hw0, -, -, -⟩ := emPolyP_spec hH hL hx ha0 ha1
  have hwU := emPolyP_wUp (hor := hor) (lo := lo) hx ha0 ha1
  set a := |val x| with had
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨hv1, hv2⟩ := em_abs_near (X := val x) ha1.le
  rw [← had] at hv1 hv2
  have hsq : a ^ 2 ≤ 1 / 256 := by nlinarith only [hpos, ha1]
  have h3 : a ^ 3 ≤ a / 256 := by nlinarith only [hsq, hpos]
  set l := (emPolyP hor lo x).2.1
  set W := (emPolyP hor lo x).2.2
  have hWa : |val W| = val W := abs_of_nonneg hw0
  refine emStep_trunc fs fl fw (B := emPolyD a) ?_ (by rw [hWa]; exact hW) hB ?_ ?_ ?_ ht
  · unfold emPolyD
    have : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 130 := by linarith only [ha0]
    nlinarith only [h3, this, hv1, hpos]
  · have : |val l| / 2 ^ 53 ≤ val W := by
      have : 0 ≤ emPolyD a := by unfold emPolyD; positivity
      have : 0 ≤ val W / 2 ^ 53 := by positivity
      linarith only [hW, this, ‹0 ≤ emPolyD a›]
    have h' : |val l| ≤ 2 ^ 53 * (a ^ 3 / 2 ^ 50 + a / 2 ^ 100) := by linarith only [this, hwU]
    nlinarith only [h', h3, hv1, hpos]
  · linarith only [hv1, ha0]
  · linarith only [hv2, ha1]

end Mathri.Expm1
