/-
**The polynomial path of the correctly rounded binary64 `exp10m1`** on `2^-55 ≤ |x| < 27/1024`
(`crPolyF_spec`): `expm1`'s polynomial pair on `zh` (`Mathri.Expm1.emPolyP_spec`: `s + l0` within
`δ0` of `e^zh - 1`, inside its width `w0`), then `l = l0 + (zl + zl·s)` for
`e^z - 1 = (e^zh - 1) + e^zh·(e^d - 1)`, `d = z - zh`. The new errors are `|d|·|s - (e^zh - 1)|`
(below `δ0/20`, since `s` is `zh + zh²/2` within `1.1·2^-53·|zh| + |zh|³/4`, `s_err`), and terms
below `0.5·2^-100·|x|`; the width `w = 2·w0 + |zh|·2^-100` covers them.
-/
module

public import Mathri.Exp10m1.F64.CR.Small
public import Mathri.Expm1.F64.PolyPath
import Mathri.Exp10m1.F64.CR.TinyPath
import Mathri.Expm1.F64.Poly
import Mathri.Expm1.F64.IN.Poly
import Mathri.Exp10.Real
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (emZiv wordOf emAbs emAbs_eq wHalfE_spec mul_pow2 m1022 le1023 emPolyP emPolyD
  HorGood LoGood)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- `s = RN(zh + RN(zh·(zh/2)))` against `e^zh - 1`. -/
theorem s_err {z : Binary64} (fz : Fin64 z) {b : ℝ} (hb : |val z| = b) (hb0 : 1 / 2 ^ 54 ≤ b)
    (hb1 : b ≤ 1 / 16) :
    Fin64 (z + z * (z * d64 Mathri.Expm1.wHalfE)) ∧
      |val (z + z * (z * d64 Mathri.Expm1.wHalfE)) - (Real.exp (val z) - 1)| ≤
        b * 1.1 / 2 ^ 53 + b ^ 3 / 4 ∧
      |val (z + z * (z * d64 Mathri.Expm1.wHalfE))| ≤ b * 1.1 := by
  have hpos : 0 < b := lt_of_lt_of_le (by norm_num) hb0
  have hu := u_val
  have hη : η ≤ b / 2 ^ 146 := η_le.trans (by linarith only [hb0])
  obtain ⟨fH, vH⟩ := wHalfE_spec
  have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  obtain ⟨fh, vh⟩ := mul_pow2 fz fH vH (m1022 (by rw [hb]; linarith only [hb0]))
    (m1022 (by rw [e1, abs_mul, hb]; norm_num; linarith only [hb0]))
    (le1023 (by rw [e1, abs_mul, hb]; norm_num; linarith only [hb1]))
  rw [e1] at vh
  have ah : |val (z * d64 Mathri.Expm1.wHalfE)| = b / 2 := by rw [vh, abs_mul, hb]; norm_num; ring
  obtain ⟨f2, e2, -⟩ := rn_mul fz fh (le_of_eq hb) (le_of_eq ah) (by nlinarith only [hb1, hpos])
  have hz2 : val z * val (z * d64 Mathri.Expm1.wHalfE) = val z ^ 2 / 2 := by rw [vh]; ring
  have hsq : val z ^ 2 = b ^ 2 := by rw [← hb, sq_abs]
  have hb2 : b ^ 2 ≤ b / 16 := by nlinarith only [hb1, hpos]
  rw [hz2, hu, abs_div, abs_two, abs_pow, hb] at e2
  set x2h := z * (z * d64 Mathri.Expm1.wHalfE)
  have e2' : |val x2h - val z ^ 2 / 2| ≤ b / 2 ^ 58 + η := by linarith only [e2, hb2]
  have a2 : |val x2h| ≤ b / 30 := by
    have := abs_le_of_sub e2'
    rw [abs_div, abs_two, abs_pow, hb] at this
    linarith only [this, hb2, hη, hpos]
  obtain ⟨fs, es, -⟩ := rn_add fz f2 (le_of_eq hb) a2 (by linarith only [hb1, hpos])
  rw [hu] at es
  have hzx : |val z + val x2h| ≤ b * 1.04 := (abs_add_le _ _).trans (by linarith only [hb, a2, hpos])
  have es' : |val (z + x2h) - (val z + val x2h)| ≤ b * 1.04 / 2 ^ 53 + η := by
    have := mul_le_mul_of_nonneg_left hzx (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [es, this]
  have hT := exp_taylor2 (Z := val z) (by rw [hb]; linarith only [hb1])
  rw [hb] at hT
  refine ⟨fs, ?_, ?_⟩
  · have e : val (z + x2h) - (Real.exp (val z) - 1) = (val (z + x2h) - (val z + val x2h)) +
        (val x2h - val z ^ 2 / 2) - (Real.exp (val z) - 1 - val z - val z ^ 2 / 2) := by ring
    rw [e]
    have k1 := abs_add_le (val (z + x2h) - (val z + val x2h)) (val x2h - val z ^ 2 / 2)
    have k2 := abs_sub ((val (z + x2h) - (val z + val x2h)) + (val x2h - val z ^ 2 / 2))
      (Real.exp (val z) - 1 - val z - val z ^ 2 / 2)
    have hB0 : 0 ≤ b ^ 3 := pow_nonneg hpos.le 3
    linarith only [k1, k2, es', e2', hT, hη, hpos, hB0]
  · have := abs_le_of_sub es'; linarith only [this, hzx, hη, hpos]

/-- Seven terms. -/
theorem abs_add7 (p q r s t v w : ℝ) :
    |p + q + r + s + t + v - w| ≤ |p| + |q| + |r| + |s| + |t| + |v| + |w| := by
  have h1 := abs_add_le (p + q + r + s + t) v
  have h2 := abs_add_le (p + q + r + s) t
  have h3 := abs_add4 p q r s
  have h4 := abs_sub (p + q + r + s + t + v) w
  linarith only [h1, h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- The width `w = RN(RN(w0 + w0) + |zh|·2^-100)`. -/
theorem poly_w {w0 zh : Binary64} (fw0 : Fin64 w0) (fz : Fin64 zh) (hw0 : 0 ≤ val w0)
    (hw1 : val w0 ≤ 1) {b : ℝ} (hbd : |val zh| = b) (hb54 : 1 / 2 ^ 54 ≤ b) (hb61 : b ≤ 0.061) :
    Fin64 (w0 + w0 + emAbs zh * d64 wK100) ∧
      2 * val w0 * (1 - 1 / 2 ^ 52) + b / 2 ^ 100 * (1 - 1 / 2 ^ 53) - 3 * η ≤
        val (w0 + w0 + emAbs zh * d64 wK100) ∧
      val (w0 + w0 + emAbs zh * d64 wK100) ≤
        2 * val w0 * (1 + 1 / 2 ^ 51) + b / 2 ^ 100 * (1 + 1 / 2 ^ 53) + 3 * η := by
  have hb0 : 0 ≤ b := hbd ▸ abs_nonneg _
  have hu := u_val
  have hη : η ≤ b / 2 ^ 140 := η_le.trans (by linarith only [hb54])
  have aw0 : |val w0| = val w0 := abs_of_nonneg hw0
  obtain ⟨f2, e2, -⟩ := rn_add fw0 fw0 (le_of_eq aw0) (le_of_eq aw0) (by linarith only [hw1])
  rw [hu] at e2
  have e2' : |val (w0 + w0) - 2 * val w0| ≤ 2 * val w0 / 2 ^ 53 + η := by
    rw [show val w0 + val w0 = 2 * val w0 by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * val w0 by linarith only [hw0])] at e2
    linarith only [e2]
  obtain ⟨fK, vK⟩ := wK100_spec
  have fA : Fin64 (emAbs zh) := by rw [emAbs_eq]; exact abs_fin fz
  have vA : val (emAbs zh) = b := by rw [emAbs_eq, ← hbd]; exact val_abs fz
  have e100 : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  have h100 : |b * (1 / 2 ^ 100)| = b / 2 ^ 100 := by
    rw [abs_mul, abs_of_nonneg hb0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 100)]; ring
  obtain ⟨fwz, vwz⟩ := mul_pow2 fA fK vK (by rw [vA, abs_of_nonneg hb0]; exact p1022 (by linarith only [hb54]))
    (by rw [vA, e100, h100]; exact p1022 (by linarith only [hb54]))
    (le1023 (by rw [vA, e100, h100]; linarith only [hb61]))
  rw [vA, e100] at vwz
  have a2 : |val (w0 + w0)| ≤ 3 * val w0 + η := by
    have := abs_le_of_sub e2'
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * val w0 by linarith only [hw0])] at this
    have h3 : 2 * val w0 / 2 ^ 53 ≤ val w0 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith only [hw0]
    refine this.trans ?_
    linarith only [h3]
  have awz : |val (emAbs zh * d64 wK100)| ≤ b / 2 ^ 100 := by rw [vwz, h100]
  obtain ⟨fw, ew, -⟩ := rn_add f2 fwz a2 awz (by linarith only [hw1, hη, hb61])
  rw [hu, vwz] at ew
  have ew2 := abs_le.1 ew
  have e2b := abs_le.1 e2'
  have hW0 : 0 ≤ val (w0 + w0) + b * (1 / 2 ^ 100) := by
    linarith only [e2b.1, hw0, hη, hb54]
  rw [abs_of_nonneg hW0] at ew2
  refine ⟨fw, ?_, ?_⟩
  · linarith only [ew2.1, e2b.1, hw0, hη, hb0]
  · linarith only [ew2.2, e2b.2, hw0, hη, hb0, hw1]

set_option maxHeartbeats 1000000 in
/-- `c = RN(zl·s)`, `m = RN(zl + c)` and `l = RN(l0 + m)`. -/
theorem poly_ml {zl s l0 : Binary64} (fl : Fin64 zl) (fs : Fin64 s) (fl0 : Fin64 l0) {a b : ℝ}
    (hpos : 0 < a) (ha1 : a ≤ 27 / 1024) (hη : η ≤ a / 2 ^ 140) (aza : |val zl| ≤ a / 2 ^ 50)
    (hsb : |val s| ≤ b * 1.1) (hb61 : b ≤ 0.061) (hl0s : |val l0| ≤ 1) :
    Fin64 (l0 + (zl + zl * s)) ∧
      |val (zl * s) - val zl * val s| ≤ a * 0.0671 / 2 ^ 103 + η ∧
      |val (zl + zl * s) - (val zl + val (zl * s))| ≤ a * 1.068 / 2 ^ 103 + η ∧
      |val (zl + zl * s)| ≤ a * 1.07 / 2 ^ 50 ∧
      |val (l0 + (zl + zl * s)) - (val l0 + val (zl + zl * s))| ≤
        (|val l0| + |val (zl + zl * s)|) / 2 ^ 53 + η ∧
      |val (l0 + (zl + zl * s))| ≤
        |val l0| + |val (zl + zl * s)| + (|val l0| + |val (zl + zl * s)|) / 2 ^ 53 + η := by
  have hu := u_val
  -- `c = zl·s`
  obtain ⟨fc, ec, -⟩ := rn_mul fl fs aza (hsb.trans (show b * 1.1 ≤ 0.0671 by linarith only [hb61]))
    (by linarith only [ha1, hpos])
  rw [hu] at ec
  have hzs : |val zl * val s| ≤ a * 0.0671 / 2 ^ 50 := by
    rw [abs_mul]
    have := mul_le_mul aza (hsb.trans (show b * 1.1 ≤ 0.0671 by linarith only [hb61])) (abs_nonneg _)
      (by positivity)
    linarith only [this]
  have ec' : |val (zl * s) - val zl * val s| ≤ a * 0.0671 / 2 ^ 103 + η := by
    have := mul_le_mul_of_nonneg_left hzs (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [ec, this]
  have ac : |val (zl * s)| ≤ a * 0.068 / 2 ^ 50 := by
    have := abs_le_of_sub ec'; linarith only [this, hzs, hη, hpos]
  -- `m = zl + c`
  obtain ⟨fm, em, -⟩ := rn_add fl fc aza ac (by linarith only [ha1, hpos])
  rw [hu] at em
  have hzc : |val zl + val (zl * s)| ≤ a * 1.068 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [aza, ac])
  have em' : |val (zl + zl * s) - (val zl + val (zl * s))| ≤ a * 1.068 / 2 ^ 103 + η := by
    have := mul_le_mul_of_nonneg_left hzc (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [em, this]
  have am : |val (zl + zl * s)| ≤ a * 1.07 / 2 ^ 50 := by
    have := abs_le_of_sub em'; linarith only [this, hzc, hη, hpos]
  -- `l = l0 + m`
  obtain ⟨fL, eL, -⟩ := rn_add fl0 fm hl0s am (by linarith only [ha1, hpos])
  rw [hu] at eL
  have hlm : |val l0 + val (zl + zl * s)| ≤ |val l0| + |val (zl + zl * s)| := abs_add_le _ _
  have eL' : |val (l0 + (zl + zl * s)) - (val l0 + val (zl + zl * s))| ≤ (|val l0| + |val (zl + zl * s)|) / 2 ^ 53 + η := by
    have := mul_le_mul_of_nonneg_left hlm (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [eL, this]
  have aL : |val (l0 + (zl + zl * s))| ≤ |val l0| + |val (zl + zl * s)| + (|val l0| + |val (zl + zl * s)|) / 2 ^ 53 + η := by
    have := abs_le_of_sub eL'; linarith only [this, hlm]
  exact ⟨fL, ec', em', am, eL', aL⟩

set_option maxHeartbeats 2000000 in
/-- `|10^x - 1|` against `|x|` on `|x| < 27/1024`. -/
theorem e10m1_abs_near {X : ℝ} (h : |X| < 27 / 1024) :
    |X| * 2.158 ≤ |Real.exp (X * Real.log 10) - 1| ∧ |Real.exp (X * Real.log 10) - 1| ≤ 0.065 := by
  obtain ⟨l1, l2⟩ := Exp10.ln10_mem
  have k1 : (2.302 : ℝ) ≤ ((Exp10.ln10Lo : ℚ) : ℝ) := by unfold Exp10.ln10Lo; push_cast; norm_num
  have k2 : ((Exp10.ln10Hi : ℚ) : ℝ) ≤ 2.303 := by unfold Exp10.ln10Hi; push_cast; norm_num
  have hZ : |X * Real.log 10| = |X| * Real.log 10 := by
    rw [abs_mul, abs_of_pos Exp10.log10_pos]
  have hX := abs_nonneg X
  have z1 : |X| * 2.302 ≤ |X * Real.log 10| := by
    rw [hZ]; exact mul_le_mul_of_nonneg_left (by linarith only [l1, k1]) hX
  have z2 : |X * Real.log 10| ≤ |X| * 2.303 := by
    rw [hZ]; exact mul_le_mul_of_nonneg_left (by linarith only [l2, k2]) hX
  obtain ⟨e1, e2⟩ := Mathri.Expm1.em_abs_near (X := X * Real.log 10) (by linarith only [z2, h])
  constructor <;> linarith only [e1, e2, z1, z2, h, hX]

set_option maxHeartbeats 2000000 in
/-- **The polynomial path's triple** against `10^x - 1`. -/
theorem polyP_ok {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    {zlo : Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo) (hZ : ZloGood zlo)
    {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 55 ≤ |val x|) (ha1 : |val x| < 27 / 1024) :
    SmOK (polyP hor lo zlo x).1 (polyP hor lo zlo x).2.1 (polyP hor lo zlo x).2.2 (e10m1 (val x)) := by
  set a := |val x| with had
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hη : η ≤ a / 2 ^ 140 := η_le.trans (by linarith only [ha0])
  have hu := u_val
  obtain ⟨fz, fl, hb1, hb2, herr, hzl⟩ :=
    zPair_spec hZ hx had.symm (by linarith only [ha0]) (by linarith only [ha1])
  set zh := (zPair zlo x).1
  set zl := (zPair zlo x).2
  set b := |val zh| with hbd
  have hb0 : 0 ≤ b := abs_nonneg _
  have hb54 : 1 / 2 ^ 54 ≤ b := by linarith only [hb1, ha0]
  have hb61 : b ≤ 0.061 := by linarith only [hb2, ha1]
  obtain ⟨fs, fl0, fw0, k1, k2, hw0, hw1, -, -⟩ :=
    Mathri.Expm1.emPolyP_spec hH hL fz hb54 (by linarith only [hb61])
  obtain ⟨-, hsE, hsb⟩ := s_err fz rfl hb54 (by linarith only [hb61])
  set q := emPolyP hor lo zh with hqd
  have hqs : q.1 = zh + zh * (zh * d64 Mathri.Expm1.wHalfE) := rfl
  rw [← hqs, ← hbd] at hsE hsb
  rw [← hbd] at k1 k2
  set s := q.1
  set l0 := q.2.1
  set w0 := q.2.2
  set D := emPolyD b with hDd
  have hD : D = b ^ 3 * (3 / 2) / 2 ^ 53 + b * (3 / 2) / 2 ^ 106 + 1 / 2 ^ 190 := rfl
  have hB0 : 0 ≤ b ^ 3 := by positivity
  have hBb : b ^ 3 ≤ b * 0.0038 := by
    have : b ^ 2 ≤ 0.0038 := by nlinarith only [hb61, hb0]
    nlinarith only [this, hb0]
  -- `|l0|`
  have hl0 : |val l0| ≤ D + b * 1.1 / 2 ^ 53 + b ^ 3 / 4 := by
    have : val l0 = (val s + val l0 - (Real.exp (val zh) - 1)) - (val s - (Real.exp (val zh) - 1)) := by
      ring
    rw [this]; refine (abs_sub _ _).trans ?_; linarith only [k1, hsE]
  -- `c = zl·s`, `m = zl + c`, `l = l0 + m`
  have hl0s : |val l0| ≤ 1 := by linarith only [hl0, hD, hb61, hBb, hb0]
  obtain ⟨fL, ec', em', am, eL', aL⟩ := poly_ml fl fs fl0 hpos ha1.le hη hzl hsb hb61 hl0s
  set m := zl + zl * s
  -- the width
  obtain ⟨fw, hwlo, hwhi⟩ := poly_w fw0 fz hw0 hw1 hbd.symm hb54 hb61
  set w := w0 + w0 + emAbs zh * d64 wK100
  -- the target
  set Z := val x * Real.log 10 with hZd
  set d := Z - val zh with hdd
  have hd : |d| ≤ a * 1.01 / 2 ^ 50 := by
    have : d = val zl - (val zh + val zl - Z) := by rw [hdd]; ring
    rw [this]; refine (abs_sub _ _).trans ?_; linarith only [hzl, herr, hpos]
  have hzd : |val zl - d| ≤ a / 2 ^ 103 := by
    rw [show val zl - d = val zh + val zl - Z by rw [hdd]; ring]; exact herr
  set Y1 := Real.exp (val zh) - 1
  set Y2 := Real.exp d - 1
  have hy : Real.exp Z - 1 = Y1 + (1 + Y1) * Y2 := by
    rw [show Z = val zh + d by rw [hdd]; ring, Real.exp_add]; ring
  have hY1 : |Y1| ≤ 0.068 := by
    have := abs_le_of_sub (show |Y1 - val s| ≤ b * 1.1 / 2 ^ 53 + b ^ 3 / 4 by rw [abs_sub_comm]; exact hsE)
    linarith only [this, hsb, hb61, hBb, hb0]
  have h1s : |1 + val s| ≤ 1.068 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hsb, hb61])
  have h1Y : |1 + Y1| ≤ 1.068 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hY1])
  have hd1 : |d| ≤ 1 := by linarith only [hd, ha1]
  have hY2 := Real.abs_exp_sub_one_sub_id_le hd1
  -- the products
  have T1 : |(val zl - d) * (1 + val s)| ≤ a * 1.068 / 2 ^ 103 := by
    rw [abs_mul]
    have := mul_le_mul hzd h1s (abs_nonneg _) (by positivity)
    linarith only [this]
  have T2 : |d * (val s - Y1)| ≤ a * 0.07 / 2 ^ 103 + b ^ 3 * 0.054 / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul hd hsE (abs_nonneg _) (by positivity)
    have k : a * (b * 1.1 / 2 ^ 53) ≤ a * (0.0671 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb61]) hpos.le
    have k' : a * (b ^ 3 / 4) ≤ (27 / 1024) * (b ^ 3 / 4) :=
      mul_le_mul_of_nonneg_right ha1.le (by positivity)
    have e : a * 1.01 / 2 ^ 50 * (b * 1.1 / 2 ^ 53 + b ^ 3 / 4) =
        1.01 / 2 ^ 50 * (a * (b * 1.1 / 2 ^ 53)) + 1.01 / 2 ^ 50 * (a * (b ^ 3 / 4)) := by ring
    rw [e] at this
    linarith only [this, k, k', hB0, hpos]
  have T3 : |(1 + Y1) * (Y2 - d)| ≤ a * 0.03 / 2 ^ 100 := by
    rw [abs_mul]
    have hdd2 : d ^ 2 ≤ a * 0.027 / 2 ^ 100 := by
      have : |d| * |d| ≤ (a * 1.01 / 2 ^ 50) * (27 / 1024 * 1.01 / 2 ^ 50) :=
        mul_le_mul hd (by linarith only [hd, ha1]) (abs_nonneg _) (by positivity)
      rw [← sq_abs d]; nlinarith only [this, hpos]
    have := mul_le_mul h1Y (show |Y2 - d| ≤ d ^ 2 by
      rw [show Y2 - d = Real.exp d - 1 - d by ring]; exact hY2) (abs_nonneg _) (by norm_num)
    linarith only [this, hdd2, hpos]
  -- the error of `s + l`
  have hdel : |val s + val (l0 + m) - (Real.exp Z - 1)| ≤
      D + ((|val l0| + |val m|) / 2 ^ 53 + η) + (a * 1.068 / 2 ^ 103 + η) +
        (a * 0.0671 / 2 ^ 103 + η) + a * 1.068 / 2 ^ 103 +
        (a * 0.07 / 2 ^ 103 + b ^ 3 * 0.054 / 2 ^ 53) + a * 0.03 / 2 ^ 100 := by
    have e : val s + val (l0 + m) - (Real.exp Z - 1) = (val s + val l0 - Y1) +
        (val (l0 + m) - (val l0 + val m)) + (val m - (val zl + val (zl * s))) +
        (val (zl * s) - val zl * val s) + (val zl - d) * (1 + val s) + d * (val s - Y1) -
        (1 + Y1) * (Y2 - d) := by rw [hy]; ring
    rw [e]
    refine (abs_add7 _ _ _ _ _ _ _).trans ?_
    linarith only [k1, eL', em', ec', T1, T2, T3]
  -- the facts
  have hcr : polyP hor lo zlo x = (s, l0 + m, w) := rfl
  rw [hcr, e10m1_exp]
  have hw : 0 ≤ val w := by linarith only [hwlo, hw0, hη, hpos, hb1]
  have hw4 : val w ≤ 4 := by linarith only [hwhi, hw0, hw1, hη, hpos, hb61, ha1]
  have hl50 : |val (l0 + m)| ≤ 2 ^ 50 := by linarith only [aL, hl0s, am, hη, hpos, ha1]
  have hs60 : |val s| ≤ 2 ^ 60 := by linarith only [hsb, hb61]
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 500 := by linarith only [ha0]
  have hl0' := abs_nonneg (val l0)
  have hB0 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hm : D + ((|val l0| + |val m|) / 2 ^ 53 + η) + (a * 1.068 / 2 ^ 103 + η) +
      (a * 0.0671 / 2 ^ 103 + η) + a * 1.068 / 2 ^ 103 +
      (a * 0.07 / 2 ^ 103 + b ^ 3 * 0.054 / 2 ^ 53) + a * 0.03 / 2 ^ 100 +
      (|val (l0 + m)| + val w) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ val w := by
    linarith only [hwlo, hwhi, k2, hl0, hD, hBb, hB0, hb0, hb1, aL, am, hη, hpos,
      h1000, hw0, hl0']
  -- `|10^x - 1|`, and `w`, `|l|` far below it
  obtain ⟨hy1, hy2⟩ := e10m1_abs_near (X := val x) ha1
  have hwU := Mathri.Expm1.emPolyP_wUp (hor := hor) (lo := lo) fz (by rw [← hbd]; exact hb54)
    (by rw [← hbd]; linarith only [hb61])
  rw [← hbd] at hwU
  have hd0 : 0 ≤ D + ((|val l0| + |val m|) / 2 ^ 53 + η) + (a * 1.068 / 2 ^ 103 + η) +
      (a * 0.0671 / 2 ^ 103 + η) + a * 1.068 / 2 ^ 103 +
      (a * 0.07 / 2 ^ 103 + b ^ 3 * 0.054 / 2 ^ 53) + a * 0.03 / 2 ^ 100 :=
    le_trans (abs_nonneg _) hdel
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hBb' : b ^ 3 ≤ b * 0.003722 := by
    have : b ^ 2 ≤ 0.003722 := by nlinarith only [hb61, hb0]
    nlinarith only [this, hb0]
  have hwb : val w ≤ b * 0.0076 / 2 ^ 50 + b * 3.1 / 2 ^ 100 + 3 * η := by
    have : 2 * val w0 * (1 + 1 / 2 ^ 51) ≤ 2 * (b ^ 3 / 2 ^ 50 + b / 2 ^ 100) * (1 + 1 / 2 ^ 51) := by
      have := mul_le_mul_of_nonneg_right hwU (show (0 : ℝ) ≤ 2 * (1 + 1 / 2 ^ 51) by norm_num)
      linarith only [this]
    nlinarith only [hwhi, this, hBb', hb0]
  have hlw : |val (l0 + m)| ≤ 2 ^ 53 * val w := by
    have := abs_nonneg (val (l0 + m)); linarith only [hm, hd0, hw]
  refine ⟨fs, fL, fw, hw, hw4, hl50, hs60, ⟨_, hdel, hm⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [hlw, hwb, hy1, hb2, hη, hpos, h1000, η_le1000]
  · linarith only [hwb, hy1, hb2, hη, hpos, h1000, η_le1000]
  · linarith only [hy1, ha0]
  · linarith only [hy2]

/-- **The polynomial path**: the accurate path, or `RN(10^x - 1)`. -/
theorem crPolyF_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    {zlo : Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo) (hZ : ZloGood zlo)
    {acc : BitVec 64 → Binary64} {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 55 ≤ |val x|)
    (ha1 : |val x| < 27 / 1024) :
    crPolyF hor lo zlo acc x = acc (wordOf x) ∨
      (Fin64 (crPolyF hor lo zlo acc x) ∧
        val (crPolyF hor lo zlo acc x) = Model.roundAt fmt (e10m1 (val x))) :=
  smZiv_of_ok (polyP_ok hH hL hZ hx ha0 ha1)

end Mathri.Exp10m1
