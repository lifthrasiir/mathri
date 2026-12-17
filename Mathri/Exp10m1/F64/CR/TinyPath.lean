/-
**The tiny path of the correctly rounded binary64 `exp10m1`** on `2^-480 ≤ |x| < 2^-55`
(`crTinyF_spec`): with `z = x·log 10`, `|z| < 2^-53`, `e^z - 1 = z + z²/2` within `|z|³/4`, and
`s = zh`, `l = RN(zl + RN(zh·(zh/2)))` lie within `4·2^-103·|x|` of it, far inside the width
`w = |zh|·2^-100 ≥ 2.3·2^-100·|x|`. Every operand stays normal, so the roundings are relative and
Ziv's test with the slack `2^-1000` (`smZiv_spec`) applies.
-/
module

public import Mathri.Exp10m1.F64.CR.Small
import Mathri.Expm1.F64.Poly
import Mathri.F64.Abs
import Mathri.Exp10.Real
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (emZiv wordOf emAbs emAbs_eq wHalfE_spec mul_pow2)

set_option exponentiation.threshold 2000

/-- `e^Z - 1 - Z - Z²/2` on `|Z| ≤ 1`. -/
theorem exp_taylor2 {Z : ℝ} (h : |Z| ≤ 1) : |Real.exp Z - 1 - Z - Z ^ 2 / 2| ≤ |Z| ^ 3 * (2 / 9) := by
  have e := Real.exp_bound (x := Z) h (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, Z ^ m / (m.factorial : ℝ) = 1 + Z + Z ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [hs] at e
  rw [show Real.exp Z - 1 - Z - Z ^ 2 / 2 = Real.exp Z - (1 + Z + Z ^ 2 / 2) by ring]
  refine e.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

/-- `10^x - 1 = e^(x·log 10) - 1`. -/
theorem e10m1_exp (v : ℝ) : e10m1 v = Real.exp (v * Real.log 10) - 1 := by
  unfold e10m1; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

theorem p1022 {v : ℝ} (h : 1 / 2 ^ 900 ≤ v) : (2 : ℝ) ^ (-1022 : ℤ) ≤ v := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The tiny path's triple** against `10^x - 1`. -/
theorem tinyP_ok {zlo : Binary64 → Binary64 → Binary64} (hZ : ZloGood zlo) {x : Binary64} (hx : Fin64 x)
    (ha0 : 1 / 2 ^ 480 ≤ |val x|) (ha1 : |val x| < 1 / 2 ^ 55) :
    SmOK (tinyP zlo x).1 (tinyP zlo x).2.1 (tinyP zlo x).2.2 (e10m1 (val x)) := by
  set a := |val x| with had
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hη : η ≤ a / 2 ^ 500 := η_le1000.trans (by linarith only [ha0])
  have hu := u_val
  obtain ⟨fz, fl, hb1, hb2, herr, hzl⟩ := zPair_spec hZ hx had.symm ha0 (by linarith only [ha1])
  set zh := (zPair zlo x).1
  set zl := (zPair zlo x).2
  set b := |val zh| with hbd
  have hb0 : 0 ≤ b := abs_nonneg _
  -- `hh = zh/2`
  obtain ⟨fH, vH⟩ := wHalfE_spec
  have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  obtain ⟨fh, vh⟩ := mul_pow2 fz fH vH (p1022 (by linarith only [hb1, ha0]))
    (p1022 (by rw [e1, abs_mul]; norm_num; linarith only [hb1, ha0]))
    (le_trans (by rw [e1, abs_mul]; norm_num; linarith only [hb2, ha1])
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [e1] at vh
  have ah : |val (zh * d64 Mathri.Expm1.wHalfE)| = b / 2 := by rw [vh, abs_mul]; norm_num; ring
  -- `p = zh·(zh/2)`
  have hb55 : b ≤ 1 / 2 ^ 53 := by linarith only [hb2, ha1]
  obtain ⟨fp, ep, -⟩ := rn_mul fz fh (le_of_eq rfl) (le_of_eq ah) (by nlinarith only [hb55, hpos, hb1])
  set p := zh * (zh * d64 Mathri.Expm1.wHalfE)
  have hz2 : val zh * val (zh * d64 Mathri.Expm1.wHalfE) = val zh ^ 2 / 2 := by rw [vh]; ring
  have hsq : val zh ^ 2 = b ^ 2 := by rw [hbd, sq_abs]
  have hbb : b ^ 2 ≤ a / 2 ^ 51 := by
    have : b * b ≤ (a * 2.31) * (1 / 2 ^ 53) :=
      mul_le_mul hb2 hb55 (abs_nonneg _) (by positivity)
    nlinarith only [this, hpos]
  rw [hz2, hu] at ep
  have hz2a : |val zh ^ 2 / 2| = b ^ 2 / 2 := by rw [abs_div, abs_two, abs_pow, ← hbd]
  rw [hz2a] at ep
  have ep' : |val p - val zh ^ 2 / 2| ≤ a / 2 ^ 104 := by
    linarith only [ep, hbb, hη, hpos]
  have ap : |val p| ≤ a / 2 ^ 51 := by
    have := abs_le_of_sub ep'
    rw [hz2a] at this
    linarith only [this, hbb, hpos]
  -- `l = zl + p`
  obtain ⟨fL, eL, -⟩ := rn_add fl fp hzl ap (by linarith only [hpos, ha1])
  rw [hu] at eL
  have hzp : |val zl + val p| ≤ a * 1.5 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [hzl, ap])
  have eL' : |val (zl + p) - (val zl + val p)| ≤ a * 1.5 / 2 ^ 103 + η := by
    have := mul_le_mul_of_nonneg_left hzp (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [eL, this]
  have aL : |val (zl + p)| ≤ a / 2 ^ 49 := by
    have := abs_le_of_sub eL'; linarith only [this, hzp, hη, hpos]
  -- `w = |zh|·2^-100`
  obtain ⟨fK, vK⟩ := wK100_spec
  have fA : Fin64 (emAbs zh) := by rw [emAbs_eq]; exact abs_fin fz
  have vA : val (emAbs zh) = b := by rw [emAbs_eq]; exact val_abs fz
  have e100 : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  have h100 : |b * (1 / 2 ^ 100)| = b / 2 ^ 100 := by
    rw [abs_mul, abs_of_nonneg hb0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 100)]; ring
  obtain ⟨fw, vw⟩ := mul_pow2 fA fK vK (by rw [vA, abs_of_nonneg hb0]; exact p1022 (by linarith only [hb1, ha0]))
    (by rw [vA, e100, h100]; exact p1022 (by linarith only [hb1, ha0]))
    (le_trans (by rw [vA, e100, h100]; linarith only [hb2, ha1]) (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [vA, e100] at vw
  -- the target
  set Z := val x * Real.log 10 with hZd
  have hl10 := Exp10.ln10_mem
  have k10 : ((Exp10.ln10Hi : ℚ) : ℝ) ≤ 2.303 := by unfold Exp10.ln10Hi; push_cast; norm_num
  have hZa : |Z| ≤ a * 2.303 := by
    rw [hZd, abs_mul, ← had, abs_of_pos (Exp10.log10_pos)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl10.2, k10]) hpos.le
  have hZ1 : |Z| ≤ 1 / 2 ^ 53 := by linarith only [hZa, ha1]
  have hT := exp_taylor2 (Z := Z) (hZ1.trans (by norm_num))
  have hZ3 : |Z| ^ 3 * (2 / 9) ≤ a / 2 ^ 105 := by
    have h2 : |Z| ^ 2 ≤ 1 / 2 ^ 106 := by
      have := mul_le_mul hZ1 hZ1 (abs_nonneg _) (by norm_num)
      nlinarith only [this]
    have : |Z| ^ 3 ≤ (a * 2.303) * (1 / 2 ^ 106) := by
      rw [show |Z| ^ 3 = |Z| * |Z| ^ 2 by ring]
      exact mul_le_mul hZa h2 (by positivity) (by positivity)
    linarith only [this, hpos]
  -- `zh² - Z²`
  have hdz : |val zh - Z| ≤ a / 2 ^ 49 := by
    have : val zh - Z = (val zh + val zl - Z) - val zl := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; linarith only [herr, hzl, hpos]
  have hsz : |val zh + Z| ≤ a * 4.62 := by
    have k := abs_add_le (val zh) Z
    rw [← hbd] at k
    refine k.trans ((add_le_add hb2 hZa).trans ?_)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) hpos.le
  have hq : |val zh ^ 2 - Z ^ 2| ≤ a / 2 ^ 101 := by
    rw [show val zh ^ 2 - Z ^ 2 = (val zh - Z) * (val zh + Z) by ring, abs_mul]
    have := mul_le_mul hdz hsz (abs_nonneg _) (by positivity)
    have k : a * a ≤ a * (1 / 2 ^ 55) := mul_le_mul_of_nonneg_left ha1.le hpos.le
    nlinarith only [this, k, hpos]
  have hd : |val zh + val (zl + p) - (Real.exp Z - 1)| ≤ a * 6 / 2 ^ 103 := by
    have e : val zh + val (zl + p) - (Real.exp Z - 1) = (val zh + val zl - Z) +
        (val (zl + p) - (val zl + val p)) + (val p - val zh ^ 2 / 2) + (val zh ^ 2 - Z ^ 2) / 2 -
        (Real.exp Z - 1 - Z - Z ^ 2 / 2) := by ring
    rw [e]
    have k1 := abs_add4 (val zh + val zl - Z) (val (zl + p) - (val zl + val p))
      (val p - val zh ^ 2 / 2) ((val zh ^ 2 - Z ^ 2) / 2)
    have k2 := abs_sub (val zh + val zl - Z + (val (zl + p) - (val zl + val p)) +
      (val p - val zh ^ 2 / 2) + (val zh ^ 2 - Z ^ 2) / 2) (Real.exp Z - 1 - Z - Z ^ 2 / 2)
    rw [abs_div, abs_two] at k1
    linarith only [k1, k2, herr, eL', ep', hq, hT, hZ3, hη, hpos]
  -- the facts
  have hcr : tinyP zlo x = (zh, zl + p, emAbs zh * d64 wK100) := rfl
  rw [hcr, e10m1_exp]
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 500 := by linarith only [ha0]
  obtain ⟨hy1, hy2⟩ := abs_near hd
  rw [← hbd] at hy1 hy2
  have hal := abs_nonneg (val (zl + p))
  refine ⟨fz, fL, fw, by rw [vw]; positivity, by rw [vw]; linarith only [hb2, ha1],
    aL.trans (by linarith only [ha1, hpos]), by linarith only [hb2, ha1],
    ⟨_, hd, by rw [vw]; linarith only [aL, hb1, hb2, h1000, hpos]⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [hy1, aL, hb1, hpos]
  · rw [vw]; linarith only [hy1, aL, hb1, hb2, hpos]
  · linarith only [hy1, aL, hb1, hpos, ha0]
  · linarith only [hy2, aL, hb2, hpos, ha1]

/-- **The tiny path**: the accurate path, or `RN(10^x - 1)`. -/
theorem crTinyF_spec {zlo : Binary64 → Binary64 → Binary64} (hZ : ZloGood zlo)
    {acc : BitVec 64 → Binary64} {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 480 ≤ |val x|)
    (ha1 : |val x| < 1 / 2 ^ 55) :
    crTinyF zlo acc x = acc (wordOf x) ∨
      (Fin64 (crTinyF zlo acc x) ∧ val (crTinyF zlo acc x) = Model.roundAt fmt (e10m1 (val x))) :=
  smZiv_of_ok (tinyP_ok hZ hx ha0 ha1)

end Mathri.Exp10m1
