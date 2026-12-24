/-
The last products of `Mathri.Log2.ddLog2`'s series: `ph + pl3` with `ph = RN(zh·s.1)` is within
`2^-104` of `zh·(s.1 + s.2) + zt/((1 + zh) ln 2)` (`ddl_prod`), and `pl3` is at most `2^-49` of
`ph` up to a subnormal term. `ddl_low`: the low part `zt` adds `zt/((1 + zh) ln 2)` to
`log2(1 + zh)` to `2^-110`.
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.F64.Dd.F2s
import Mathri.Real.Log2
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|zt/d - zt/e|` for `d` close to `e`. -/
private theorem div_close {zt d e : ℝ} (hd : 98 / 100 ≤ d) (he : 98 / 100 ≤ e)
    (hzt : |zt| ≤ 1 / 2 ^ 59) (hde : |e - d| ≤ 1 / 2 ^ 52) : |zt / d - zt / e| ≤ 1 / 2 ^ 110 := by
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have he0 : e ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hde0 : 0 < d * e := mul_pos (by linarith only [hd]) (by linarith only [he])
  rw [div_sub_div _ _ hd0 he0, show zt * e - d * zt = zt * (e - d) by ring, abs_div, abs_mul,
    abs_of_pos hde0, div_le_iff₀ hde0]
  have h1 := mul_le_mul hzt hde (abs_nonneg _) (by norm_num)
  have h2 : (98 / 100 : ℝ) * (98 / 100) ≤ d * e := mul_le_mul hd he (by norm_num) (by linarith)
  have h3 : (1 : ℝ) / 2 ^ 59 * (1 / 2 ^ 52) ≤ 1 / 2 ^ 110 * (98 / 100 * (98 / 100)) := by
    norm_num
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 110 by norm_num)
  linarith only [h1, h3, h4]

/-- The error of the products, on real numbers. -/
private theorem prod_err {zh zt s1 s2 q P ph pl pl2 pl3 qt D Z : ℝ} (hP : P = zh * s1)
    (Pb : |P| ≤ 1 / 170) (x0 : |P - ph| ≤ 1 / 2 ^ 53 * |P| + 1 / 2 ^ 1075)
    (epl : |pl - (P - ph)| ≤ 1 / 2 ^ 53 * |P - ph| + 1 / 2 ^ 1075)
    (x2 : |zh * s2 + pl| ≤ Z / 2 ^ 50 + (1 / 2 ^ 52 * Z + 1 / 2 ^ 1073)) (hz : Z ≤ 1 / 255)
    (epl2 : |pl2 - (zh * s2 + pl)| ≤ 1 / 2 ^ 53 * |zh * s2 + pl| + 1 / 2 ^ 1075)
    (x3 : |qt * q + pl2| ≤ |qt| * (145 / 100) + |pl2|)
    (aqt : |qt| ≤ |zt| * (100 / 98) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075)
    (apl2 : |pl2| ≤ (Z / 2 ^ 50 + (1 / 2 ^ 52 * Z + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 53) +
      1 / 2 ^ 1075)
    (hzt60 : |zt| ≤ 1 / 2 ^ 59)
    (epl3 : |pl3 - (qt * q + pl2)| ≤ 1 / 2 ^ 53 * |qt * q + pl2| + 1 / 2 ^ 1075)
    (aq0 : |zt / D| ≤ |zt| * (100 / 98))
    (eqt : |qt - zt / D| ≤ 1 / 2 ^ 53 * |zt / D| + 1 / 2 ^ 1075)
    (hq1 : |q| ≤ 145 / 100) (hD1 : 98 / 100 ≤ D) (hz' : -(1 / 255) ≤ zh ∧ zh ≤ 1 / 255)
    (eden' : |D - (1 + zh)| ≤ 1 / 2 ^ 52) (hq : |q * Real.log 2 - 1| ≤ 1 / 2 ^ 51) :
    |ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))| ≤ 1 / 2 ^ 104 := by
  have L1 := Real.log_two_gt_d9
  have e1 : ph + pl3 - (zh * (s1 + s2) +
      zt / ((1 + zh) * Real.log 2)) =
      (pl - (P - ph)) + (pl2 - (zh * s2 + pl)) +
      (pl3 - (qt * q + pl2)) + (qt - zt / D) * q +
      (zt / D - zt / (1 + zh)) * q +
      zt / (1 + zh) * (q - 1 / Real.log 2) := by
    have : (1 + zh) * Real.log 2 ≠ 0 := mul_ne_zero (by linarith only [hz'.1])
      (by linarith only [L1])
    rw [hP]; field_simp; ring
  rw [e1]
  have t1 := abs_add_le (pl - (P - ph) + (pl2 - (zh * s2 + pl)) +
      (pl3 - (qt * q + pl2)) + (qt - zt / D) * q +
      (zt / D - zt / (1 + zh)) * q)
    (zt / (1 + zh) * (q - 1 / Real.log 2))
  have t2 := abs_add_le (pl - (P - ph) + (pl2 - (zh * s2 + pl)) +
      (pl3 - (qt * q + pl2)) + (qt - zt / D) * q)
    ((zt / D - zt / (1 + zh)) * q)
  have t3 := abs_add_le (pl - (P - ph) + (pl2 - (zh * s2 + pl)) +
      (pl3 - (qt * q + pl2))) ((qt - zt / D) * q)
  have t4 := abs_add_le (pl - (P - ph) + (pl2 - (zh * s2 + pl)))
    (pl3 - (qt * q + pl2))
  have t5 := abs_add_le (pl - (P - ph)) (pl2 - (zh * s2 + pl))
  -- the pieces
  have b1 : |pl - (P - ph)| ≤ 1 / 2 ^ 112 := by
    have h := mul_le_mul_of_nonneg_left x0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53 * (1 / 170) + 1 / 2 ^ 1075) + 1 / 2 ^ 1075 ≤
        1 / 2 ^ 112 := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53 * |P| + 1 / 2 ^ 1075) ≤
        1 / 2 ^ 53 * (1 / 2 ^ 53 * (1 / 170) + 1 / 2 ^ 1075) :=
      mul_le_mul_of_nonneg_left (by linarith only [Pb]) (by norm_num)
    linarith only [epl, h, h3, h2]
  have b2 : |pl2 - (zh * s2 + pl)| ≤ 1 / 2 ^ 109 := by
    have h := mul_le_mul_of_nonneg_left x2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 255 / 2 ^ 50 + (1 / 2 ^ 52 * (1 / 255) + 1 / 2 ^ 1073)) +
        1 / 2 ^ 1075 ≤ 1 / 2 ^ 109 := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 53 * (Z / 2 ^ 50 + (1 / 2 ^ 52 * Z + 1 / 2 ^ 1073)) ≤
        1 / 2 ^ 53 * (1 / 255 / 2 ^ 50 + (1 / 2 ^ 52 * (1 / 255) + 1 / 2 ^ 1073)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := div_le_div_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 50 by norm_num)
      linarith only [this, hz]
    linarith only [epl2, h, h2, h3]
  have b3 : |pl3 - (qt * q + pl2)| ≤ 1 / 2 ^ 108 := by
    have h := mul_le_mul_of_nonneg_left x3 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : |qt| * (145 / 100) + |pl2| ≤ 1 / 2 ^ 56 := by
      linarith only [aqt, apl2, hzt60, hz]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h4 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 56) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 108 := by norm_num
    linarith only [epl3, h, h3, h4]
  have b4 : |(qt - zt / D) * q| ≤ 1 / 2 ^ 110 := by
    rw [abs_mul]
    have h : |qt - zt / D| ≤ 1 / 2 ^ 111 := by
      have h1 := mul_le_mul_of_nonneg_left aq0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 59 * (100 / 98)) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 111 := by
        norm_num
      have h3 : (1 : ℝ) / 2 ^ 53 * (|zt| * (100 / 98)) ≤
          1 / 2 ^ 53 * (1 / 2 ^ 59 * (100 / 98)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hzt60]) (by norm_num)
      linarith only [eqt, h1, h2, h3]
    have := mul_le_mul h hq1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have b5 : |(zt / D - zt / (1 + zh)) * q| ≤ 1 / 2 ^ 109 := by
    rw [abs_mul]
    have h := div_close (e := 1 + zh) hD1 (by linarith only [hz'.1]) hzt60
      (by rw [abs_sub_comm]; exact eden')
    have := mul_le_mul h hq1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have b6 : |zt / (1 + zh) * (q - 1 / Real.log 2)| ≤ 1 / 2 ^ 109 := by
    have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [L1]
    have e : q - 1 / Real.log 2 = (q * Real.log 2 - 1) / Real.log 2 := by
      field_simp
    rw [e, abs_mul, abs_div, abs_div, abs_of_pos hL0,
      abs_of_pos (by linarith only [hz'.1] : (0 : ℝ) < 1 + zh)]
    have h1 : |zt| / (1 + zh) ≤ 1 / 2 ^ 59 / (98 / 100) :=
      div_le_div₀ (by norm_num) hzt60 (by norm_num) (by linarith only [hz'.1])
    have h2 : |q * Real.log 2 - 1| / Real.log 2 ≤ 1 / 2 ^ 51 / 0.6931471803 :=
      div_le_div₀ (by norm_num) hq (by norm_num) L1.le
    have := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 59 / (98 / 100) * (1 / 2 ^ 51 / 0.6931471803) ≤ 1 / 2 ^ 109 := by
      norm_num
    linarith only [this, h3]
  linarith only [t1, t2, t3, t4, t5, b1, b2, b3, b4, b5, b6]

set_option maxHeartbeats 400000 in
/-- **The products** `ph + pl3`. -/
theorem ddl_prod {zh zt s1 s2 q1h : Binary64} (fzh : Fin64 zh) (fzt : Fin64 zt) (fs1 : Fin64 s1)
    (fs2 : Fin64 s2) (fq : Fin64 q1h) (hz : |val zh| ≤ 1 / 255)
    (hW : val zh = Model.roundAt fmt (val zh + val zt)) (hs1 : 7 / 5 ≤ val s1)
    (hs1' : val s1 ≤ 3 / 2) (hs2 : |val s2| ≤ 1 / 2 ^ 50)
    (hq : |val q1h * Real.log 2 - 1| ≤ 1 / 2 ^ 51) :
    let ph := zh * s1
    let pl := ExecFloat.Binary.fma zh s1 (-ph)
    let pl2 := ExecFloat.Binary.fma zh s2 pl
    let pl3 := ExecFloat.Binary.fma (zt / (d64 wOne64 + zh)) q1h pl2
    Fin64 ph ∧ Fin64 pl3 ∧ |val ph| ≤ 1 / 150 ∧ |val pl3| ≤ 1 / 2 ^ 56 ∧
      |val pl3| ≤ |val ph| / 2 ^ 49 + 1 / 2 ^ 1065 ∧
      |val ph + val pl3 -
        (val zh * (val s1 + val s2) + val zt / ((1 + val zh) * Real.log 2))| ≤ 1 / 2 ^ 104 := by
  intro ph pl pl2 pl3
  obtain ⟨fone, vone⟩ := wOne64_spec
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  set Z := |val zh| with hZ
  have Z0 : 0 ≤ Z := abs_nonneg _
  -- `zt`
  have hzt : |val zt| ≤ Z / 2 ^ 52 + 1 / 2 ^ 1074 := by
    have e := rn75 (val zh + val zt)
    rw [← hW, show val zh - (val zh + val zt) = -val zt by ring, abs_neg] at e
    have := abs_add_le (val zh) (val zt)
    have h := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    rw [← hZ] at h
    linarith only [e, h, Z0]
  have hzt60 : |val zt| ≤ 1 / 2 ^ 59 := by
    have : Z / 2 ^ 52 ≤ 1 / 255 / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
    have h2 : (1 : ℝ) / 255 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [hzt, this, h2]
  -- `P = zh·s1`
  set P := val zh * val s1 with hP
  have aP : |P| = Z * val s1 := by
    rw [hP, abs_mul, abs_of_pos (a := val s1) (by linarith only [hs1])]
  have P1 : |P| ≤ 3 / 2 * Z := by
    rw [aP, mul_comm Z]; exact mul_le_mul_of_nonneg_right hs1' Z0
  have P2 : 7 / 5 * Z ≤ |P| := by
    rw [aP, mul_comm Z]; exact mul_le_mul_of_nonneg_right hs1 Z0
  have Pb : |P| ≤ 1 / 170 := by linarith only [P1, hz]
  have fph : Fin64 ph := mul_fin fzh fs1 (Pb.trans (by norm_num))
  have vph : val ph = Model.roundAt fmt P := mul_val fph
  have eph := rn75 P
  rw [← vph] at eph
  -- `pl`
  have fnph : Fin64 (-ph) := neg_fin fph
  have vnph : val (-ph) = -val ph := val_neg fph
  have x0 : |P - val ph| ≤ 1 / 2 ^ 53 * |P| + 1 / 2 ^ 1075 := by rwa [abs_sub_comm]
  have fpl : Fin64 pl := fma_fin fzh fs1 fnph (by
    rw [vnph, ← sub_eq_add_neg]
    linarith only [x0, Pb, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vpl : val pl = Model.roundAt fmt (P - val ph) := by
    have := fma_val fpl
    rw [vnph, ← sub_eq_add_neg] at this; exact this
  have epl := rn75 (P - val ph)
  rw [← vpl] at epl
  have apl : |val pl| ≤ 1 / 2 ^ 52 * Z + 1 / 2 ^ 1073 := by
    have := abs_le_of_sub epl
    have h := mul_le_mul_of_nonneg_left x0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left Pb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53 * |P| + 1 / 2 ^ 1075) ≤
        1 / 2 ^ 53 * (1 / 2 ^ 53 * (1 / 170) + 1 / 2 ^ 1075) :=
      mul_le_mul_of_nonneg_left (by linarith only [Pb]) (by norm_num)
    linarith only [this, x0, h3, P1, Z0]
  -- `pl2`
  have azs : |val zh * val s2| ≤ Z / 2 ^ 50 := by
    rw [abs_mul, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs2 Z0
  have x2 : |val zh * val s2 + val pl| ≤ Z / 2 ^ 50 + (1 / 2 ^ 52 * Z + 1 / 2 ^ 1073) :=
    (abs_add_le _ _).trans (by linarith only [azs, apl])
  have fpl2 : Fin64 pl2 := fma_fin fzh fs2 fpl (by
    linarith only [x2, hz, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vpl2 : val pl2 = Model.roundAt fmt (val zh * val s2 + val pl) := fma_val fpl2
  have epl2 := rn75 (val zh * val s2 + val pl)
  rw [← vpl2] at epl2
  have apl2 : |val pl2| ≤ (Z / 2 ^ 50 + (1 / 2 ^ 52 * Z + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 53) +
      1 / 2 ^ 1075 := by
    have := abs_le_of_sub epl2
    have h := mul_le_mul_of_nonneg_left x2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h, x2]
  -- `den = RN(1 + zh)`, `qt = RN(zt/den)`
  have fden : Fin64 (d64 wOne64 + zh) := add_fin fone fzh (by
    rw [vone]; have := abs_add_le 1 (val zh); rw [abs_one] at this
    linarith only [this, hz, show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vden : val (d64 wOne64 + zh) = Model.roundAt fmt (1 + val zh) := by
    rw [add_val fden, vone]
  have eden := rn75 (1 + val zh)
  rw [← vden] at eden
  set D := val (d64 wOne64 + zh) with hD
  have hz' := abs_le.1 hz
  have h1z : |1 + val zh| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith only [hz'.1, hz'.2]
  have eden' : |D - (1 + val zh)| ≤ 1 / 2 ^ 52 := by
    have h := mul_le_mul_of_nonneg_left h1z (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * (3 / 2) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [eden, h, h2]
  have hD1 : 98 / 100 ≤ D := by linarith only [(abs_le.1 eden').1, hz'.1]
  have hD2 : D ≤ 102 / 100 := by linarith only [(abs_le.1 eden').2, hz'.2]
  have aq0 : |val zt / D| ≤ |val zt| * (100 / 98) := by
    rw [abs_div, abs_of_pos (a := D) (by linarith only [hD1]),
      div_le_iff₀ (by linarith only [hD1])]
    have := mul_le_mul_of_nonneg_left hD1 (abs_nonneg (val zt))
    linarith only [this]
  have fqt : Fin64 (zt / (d64 wOne64 + zh)) := div_fin fzt fden (by linarith only [hD1])
    (by linarith only [aq0, hzt60, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vqt : val (zt / (d64 wOne64 + zh)) = Model.roundAt fmt (val zt / D) := div_val fden fqt
  have eqt := rn75 (val zt / D)
  rw [← vqt] at eqt
  set qt := val (zt / (d64 wOne64 + zh)) with hqt
  have aqt : |qt| ≤ |val zt| * (100 / 98) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 := by
    have := abs_le_of_sub eqt
    have h := mul_le_mul_of_nonneg_left aq0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h, aq0]
  -- `q1h`
  have hq1 : |val q1h| ≤ 145 / 100 := by
    have := abs_le_of_sub hq
    rw [abs_mul, abs_of_pos (by linarith only [L1] : (0 : ℝ) < Real.log 2)] at this
    by_contra hc; rw [not_le] at hc
    have m := mul_lt_mul_of_pos_right hc (by linarith only [L1] : (0 : ℝ) < Real.log 2)
    have m2 : (145 / 100 : ℝ) * 0.6931471803 ≤ 145 / 100 * Real.log 2 :=
      mul_le_mul_of_nonneg_left L1.le (by norm_num)
    linarith only [this, m, m2]
  have aqq : |qt * val q1h| ≤ |qt| * (145 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
  -- `pl3`
  have x3 : |qt * val q1h + val pl2| ≤ |qt| * (145 / 100) + |val pl2| :=
    (abs_add_le _ _).trans (by linarith only [aqq])
  have fpl3 : Fin64 pl3 := fma_fin fqt fq fpl2 (by
    linarith only [x3, aqt, apl2, hzt60, hz, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vpl3 : val pl3 = Model.roundAt fmt (qt * val q1h + val pl2) := fma_val fpl3
  have epl3 := rn75 (qt * val q1h + val pl2)
  rw [← vpl3] at epl3
  have apl3 : |val pl3| ≤ (|qt| * (145 / 100) + |val pl2|) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 := by
    have := abs_le_of_sub epl3
    have h := mul_le_mul_of_nonneg_left x3 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h' := abs_nonneg (qt * val q1h + val pl2)
    linarith only [this, h, x3]
  have aph : |val ph| ≤ 1 / 150 := by
    have := abs_le_of_sub eph
    linarith only [this, Pb]
  have aph2 : 7 / 5 * Z * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 1075 ≤ |val ph| := by
    have := abs_sub_abs_le_abs_sub P (val ph)
    rw [abs_sub_comm] at eph
    linarith only [P2, eph, this]
  refine ⟨fph, fpl3, aph, ?_, ?_, ?_⟩
  · linarith only [apl3, aqt, apl2, hzt60, hz, Z0, abs_nonneg qt, abs_nonneg (val pl2)]
  · linarith only [apl3, aqt, apl2, hzt, aph2, Z0, abs_nonneg qt, abs_nonneg (val pl2)]
  · exact prod_err hP Pb x0 epl x2 hz epl2 x3 aqt apl2 hzt60 epl3 aq0 eqt hq1 hD1 hz' eden' hq

/-- **The low part**: `log2(1 + zh + zt) = log2(1 + zh) + zt/((1 + zh) ln 2)` to `2^-110`. -/
theorem ddl_low {zh zt : ℝ} (hz : |zh| ≤ 1 / 255) (hzt : |zt| ≤ 1 / 2 ^ 59) :
    |Real.logb 2 (1 + (zh + zt)) - (Real.logb 2 (1 + zh) + zt / ((1 + zh) * Real.log 2))| ≤
      1 / 2 ^ 110 := by
  have hz' := abs_le.1 hz
  have h1 : 0 < 1 + zh := by linarith only [hz'.1]
  set x := zt / (1 + zh) with hx
  have ax : |x| ≤ 1 / 2 ^ 58 := by
    rw [hx, abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 + zh by linarith only [hz'.1])
      (show (0 : ℝ) ≤ 1 / 2 ^ 58 by norm_num)
    linarith only [this, hzt]
  have e : 1 + (zh + zt) = (1 + zh) * (1 + x) := by rw [hx]; field_simp; ring
  have hx1 : 0 < 1 + x := by
    have := (abs_le.1 ax).1; linarith only [this]
  have L1 := Real.log_two_gt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [L1]
  rw [e, Real.logb_mul h1.ne' hx1.ne', Real.logb, Real.logb,
    show zt / ((1 + zh) * Real.log 2) = x / Real.log 2 by rw [hx, div_div]]
  rw [show Real.log (1 + zh) / Real.log 2 + Real.log (1 + x) / Real.log 2 -
      (Real.log (1 + zh) / Real.log 2 + x / Real.log 2) =
      (Real.log (1 + x) - x) / Real.log 2 by ring, abs_div, abs_of_pos hL0,
    div_le_iff₀ hL0]
  have t := Mathri.Real.log_one_add_taylor (w := x) (by linarith only [ax]) 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero,
    div_one] at t
  have h2 : |x| ^ 2 ≤ (1 / 2 ^ 58) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ax 2
  have h3 : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith only [ax]
  have h4 : |x| ^ 2 / (1 - |x|) ≤ (1 / 2 ^ 58) ^ 2 / (1 / 2) :=
    div_le_div₀ (by positivity) h2 (by norm_num) h3
  have h5 : ((1 : ℝ) / 2 ^ 58) ^ 2 / (1 / 2) ≤ 1 / 2 ^ 110 * 0.6931471803 := by norm_num
  have h6 := mul_le_mul_of_nonneg_left L1.le (show (0 : ℝ) ≤ 1 / 2 ^ 110 by norm_num)
  linarith only [t, h4, h5, h6]

end Mathri.Log2
