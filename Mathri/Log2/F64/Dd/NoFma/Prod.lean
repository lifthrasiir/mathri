/-
The FMA-free twin of `Mathri.Log2.ddl_prod` (`Mathri.Log2.F64.Dd.Prod`), `ddl_prodN`. `pl = dkP(zh,
s1, ph)` is exact for `|zh| ≥ 2^-484` (`dkP_spec`) and zero at `zh = 0` (`dkP_zero`); below,
`dkP_tiny` keeps it within `2^-1072`, so that `|pl3| ≤ |ph|/2^49 + 2^-1065` still holds. `pl2` and
`pl3` take two roundings each.
-/
module

public import Mathri.Log2.F64.Dd.NoFma
import Mathri.Log2.F64.Dd.NoFma.ProdErr
import Mathri.F64.TwoProdTiny
import Mathri.F64.Dd.F2s
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `pl = dkP(zh, s1, ph)` within `2^-1072` of the product's error. -/
private theorem ddl_pl_N {zh s1 : Binary64} (fzh : Fin64 zh) (fs1 : Fin64 s1)
    (hz : |val zh| ≤ 1 / 255) (hs1 : 7 / 5 ≤ val s1) (hs1' : val s1 ≤ 3 / 2) :
    Fin64 (dkP zh s1 (zh * s1)) ∧
      |val (dkP zh s1 (zh * s1)) - (val zh * val s1 - val (zh * s1))| ≤ 1 / 2 ^ 1072 := by
  have hs1a : |val s1| ≤ 3 / 2 := by
    rw [abs_of_pos (by linarith only [hs1])]; exact hs1'
  set P := val zh * val s1 with hP
  set ph := zh * s1 with hph
  set pl := dkP zh s1 ph with hpld
  have lo : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hi : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rwa [zpow_one] at this
  have h65 : (2 : ℝ) < 2 ^ (65 : ℤ) := by
    have : (2 : ℝ) ^ (1 : ℤ) < 2 ^ (65 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    rwa [zpow_one] at this
  have h16 : (0 : ℝ) ≤ 1 / 2 ^ 1072 := by positivity
  by_cases h0 : val zh = 0
  · obtain ⟨-, f, v, v'⟩ := dkP_zero fzh fs1 (by rw [h0, abs_zero]; positivity)
      (by linarith only [hs1a, h65]) (Or.inl h0)
    refine ⟨f, ?_⟩
    have e : val pl - (P - val ph) = 0 := by
      show val (dkP zh s1 (zh * s1)) - (P - val (zh * s1)) = 0
      rw [v, v', hP, h0]; ring
    rw [e, abs_zero]; exact h16
  by_cases h1 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val zh|
  · have hzh1 : |val zh| ≤ 1 := hz.trans (by norm_num)
    have hab : |val zh * val s1| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_mul]
      have := mul_le_mul hzh1 hs1a (abs_nonneg _) zero_le_one
      have h2 : (1 : ℝ) * (3 / 2) ≤ 2 ^ (1000 : ℤ) := by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1000 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        rw [zpow_one] at this; linarith only [this]
      exact this.trans h2
    have h15 : (1 : ℝ) ≤ |val s1| := by
      rw [abs_of_pos (by linarith only [hs1])]; linarith only [hs1]
    obtain ⟨-, f, v⟩ := dkP_spec fzh fs1 h1 (hzh1.trans (by linarith only [hi]))
      (lo.trans h15) (hs1a.trans (by linarith only [hi])) hab
    refine ⟨f, ?_⟩
    have e : val pl - (P - val ph) = 0 := by
      show val (dkP zh s1 (zh * s1)) - (P - val (zh * s1)) = 0
      rw [v, hP]; ring
    rw [e, abs_zero]; exact h16
  · obtain ⟨-, f, v⟩ := dkP_tiny fzh fs1 (not_le.1 h1).le (hs1a.trans (by norm_num))
    refine ⟨f, ?_⟩
    have e : (8 : ℝ) * 2 ^ (-1075 : ℤ) = 1 / 2 ^ 1072 := by norm_num
    exact v.trans_eq e

/-- `pl2 = RN(RN(zh·s2) + pl)` in two roundings. -/
private theorem ddl_pl2_N {zh s2 pl : Binary64} (fzh : Fin64 zh) (fs2 : Fin64 s2)
    (fpl : Fin64 pl) (hz : |val zh| ≤ 1 / 255) (hs2 : |val s2| ≤ 1 / 2 ^ 50)
    (apl : |val pl| ≤ 1 / 2 ^ 52 * |val zh| + 1 / 2 ^ 1071) :
    Fin64 (zh * s2 + pl) ∧ |val (zh * s2 + pl)| ≤ |val zh| / 2 ^ 49 + 1 / 2 ^ 1069 ∧
      |val (zh * s2 + pl) - (val zh * val s2 + val pl)| ≤ 1 / 2 ^ 108 := by
  set Z := |val zh| with hZ
  have Z0 : 0 ≤ Z := abs_nonneg _
  set pl2 := zh * s2 + pl with hpl2
  have azs : |val zh * val s2| ≤ Z / 2 ^ 50 := by
    rw [abs_mul, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hs2 Z0
  have hZ1 : Z / 2 ^ 50 ≤ 1 / 255 / 2 ^ 50 := div_le_div_of_nonneg_right hz (by norm_num)
  have fzs : Fin64 (zh * s2) := mul_fin fzh fs2 (by
    have n : (1 : ℝ) / 255 / 2 ^ 50 ≤ 2 ^ (1023 : ℤ) := by norm_num
    exact azs.trans (hZ1.trans n))
  have ezs := rn75 (val zh * val s2)
  rw [← mul_val fzs] at ezs
  have azs2 : |val (zh * s2)| ≤ Z / 2 ^ 50 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 := by
    have := abs_le_of_sub ezs
    have h := mul_le_mul_of_nonneg_left azs (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h, azs]
  have x2 : |val (zh * s2) + val pl| ≤
      Z / 2 ^ 50 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 52 * Z + 1 / 2 ^ 1070 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 1075 + 1 / 2 ^ 1071 ≤ 1 / 2 ^ 1070 := by norm_num
    linarith only [azs2, apl, n]
  have x2' : |val (zh * s2) + val pl| ≤ 1 / 2 ^ 57 := by
    have n : (1 : ℝ) / 255 / 2 ^ 50 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 52 * (1 / 255) + 1 / 2 ^ 1070 ≤
        1 / 2 ^ 57 := by norm_num
    linarith only [x2, hZ1, hz, n]
  have fpl2 : Fin64 pl2 := add_fin fzs fpl (by
    have n : (1 : ℝ) / 2 ^ 57 ≤ 2 ^ (1023 : ℤ) := by norm_num
    exact x2'.trans n)
  have vpl2 : val pl2 = Model.roundAt fmt (val (zh * s2) + val pl) := add_val fpl2
  have epl2 := rn75 (val (zh * s2) + val pl)
  rw [← vpl2] at epl2
  have apl2 : |val pl2| ≤ Z / 2 ^ 49 + 1 / 2 ^ 1069 := by
    have := abs_le_of_sub epl2
    have h := mul_le_mul_of_nonneg_left x2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 1070 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1069 := by norm_num
    linarith only [this, h, x2, n, Z0]
  have c2 : |val pl2 - (val zh * val s2 + val pl)| ≤ 1 / 2 ^ 108 := by
    have h := abs_sub_le (val pl2) (val (zh * s2) + val pl) (val zh * val s2 + val pl)
    rw [show val (zh * s2) + val pl - (val zh * val s2 + val pl) =
      val (zh * s2) - val zh * val s2 by ring] at h
    have h1 := mul_le_mul_of_nonneg_left x2' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (azs.trans hZ1) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 57) + 1 / 2 ^ 1075 +
        (1 / 2 ^ 53 * (1 / 255 / 2 ^ 50) + 1 / 2 ^ 1075) ≤ 1 / 2 ^ 108 := by norm_num
    linarith only [h, epl2, ezs, h1, h2, n]
  exact ⟨fpl2, apl2, c2⟩

/-- `pl3 = RN(RN(qt·q1h) + pl2)` in two roundings. -/
private theorem ddl_pl3_N {d q1h pl2 : Binary64} (fqt : Fin64 d) (fq : Fin64 q1h)
    (fpl2 : Fin64 pl2) (aqq : |val d * val q1h| ≤ |val d| * (145 / 100))
    (aqq2 : |val d| * (145 / 100) ≤ 1 / 2 ^ 58) (apl2b : |val pl2| ≤ 101 / 100 / 2 ^ 57) :
    Fin64 (d * q1h + pl2) ∧
      |val (d * q1h + pl2)| ≤ (|val d| * (145 / 100) + |val pl2|) * (1 + 1 / 2 ^ 51) +
        1 / 2 ^ 1073 ∧
      |val (d * q1h + pl2) - (val d * val q1h + val pl2)| ≤ 1 / 2 ^ 108 := by
  set qt := val d with hqt
  set pl3 := d * q1h + pl2 with hpl3
  have fqq : Fin64 (d * q1h) := mul_fin fqt fq (by
    have n : (1 : ℝ) / 2 ^ 58 ≤ 2 ^ (1023 : ℤ) := by norm_num
    exact aqq.trans (aqq2.trans n))
  have eqq := rn75 (qt * val q1h)
  rw [← mul_val fqq] at eqq
  set qq := val (d * q1h) with hqq
  have aqq3 : |qq| ≤ |qt| * (145 / 100) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 := by
    have := abs_le_of_sub eqq
    have h := mul_le_mul_of_nonneg_left aqq (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h, aqq]
  have x3 : |qq + val pl2| ≤ |qt| * (145 / 100) * (1 + 1 / 2 ^ 53) + |val pl2| + 1 / 2 ^ 1075 :=
    (abs_add_le _ _).trans (by linarith only [aqq3])
  have x3' : |qq + val pl2| ≤ 152 / 100 / 2 ^ 57 := by
    have n : (1 : ℝ) / 2 ^ 58 * (1 + 1 / 2 ^ 53) + 101 / 100 / 2 ^ 57 + 1 / 2 ^ 1075 ≤
        152 / 100 / 2 ^ 57 := by norm_num
    linarith only [x3, aqq2, apl2b, n]
  have fpl3 : Fin64 pl3 := add_fin fqq fpl2 (by
    have n : (152 : ℝ) / 100 / 2 ^ 57 ≤ 2 ^ (1023 : ℤ) := by norm_num
    exact x3'.trans n)
  have vpl3 : val pl3 = Model.roundAt fmt (qq + val pl2) := add_val fpl3
  have epl3 := rn75 (qq + val pl2)
  rw [← vpl3] at epl3
  have apl3 : |val pl3| ≤ (|qt| * (145 / 100) + |val pl2|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
    have := abs_le_of_sub epl3
    have h := mul_le_mul_of_nonneg_left x3 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 1075 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1073 := by norm_num
    linarith only [this, h, x3, n, abs_nonneg qt, abs_nonneg (val pl2)]
  have c3 : |val pl3 - (qt * val q1h + val pl2)| ≤ 1 / 2 ^ 108 := by
    have h := abs_sub_le (val pl3) (qq + val pl2) (qt * val q1h + val pl2)
    rw [show qq + val pl2 - (qt * val q1h + val pl2) = qq - qt * val q1h by ring] at h
    have h1 := mul_le_mul_of_nonneg_left x3' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (aqq.trans aqq2) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (152 / 100 / 2 ^ 57) + 1 / 2 ^ 1075 +
        (1 / 2 ^ 53 * (1 / 2 ^ 58) + 1 / 2 ^ 1075) ≤ 1 / 2 ^ 108 := by norm_num
    linarith only [h, epl3, eqq, h1, h2, n]
  exact ⟨fpl3, apl3, c3⟩

set_option maxHeartbeats 400000 in
/-- **The last product without FMA**: `ddl_prod`'s conclusion. -/
theorem ddl_prodN {zh zt s1 s2 q1h : Binary64} (fzh : Fin64 zh) (fzt : Fin64 zt)
    (fs1 : Fin64 s1) (fs2 : Fin64 s2) (fq : Fin64 q1h) (hz : |val zh| ≤ 1 / 255)
    (hW : val zh = Model.roundAt fmt (val zh + val zt)) (hs1 : 7 / 5 ≤ val s1)
    (hs1' : val s1 ≤ 3 / 2) (hs2 : |val s2| ≤ 1 / 2 ^ 50)
    (hq : |val q1h * Real.log 2 - 1| ≤ 1 / 2 ^ 51) :
    let ph := zh * s1
    let pl := dkP zh s1 ph
    let pl2 := zh * s2 + pl
    let pl3 := zt / (d64 wOne64 + zh) * q1h + pl2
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
  have x0 : |P - val ph| ≤ 1 / 2 ^ 53 * |P| + 1 / 2 ^ 1075 := by rwa [abs_sub_comm]
  have hs1a : |val s1| ≤ 3 / 2 := by
    rw [abs_of_pos (by linarith only [hs1])]; exact hs1'
  obtain ⟨fpl, epl⟩ : Fin64 pl ∧ |val pl - (P - val ph)| ≤ 1 / 2 ^ 1072 :=
    ddl_pl_N fzh fs1 hz hs1 hs1'
  have apl : |val pl| ≤ 1 / 2 ^ 52 * Z + 1 / 2 ^ 1071 := by
    have := abs_le_of_sub epl
    have h3 : |P - val ph| ≤ 1 / 2 ^ 53 * (3 / 2 * Z) + 1 / 2 ^ 1075 :=
      x0.trans (add_le_add (mul_le_mul_of_nonneg_left P1 (by norm_num)) le_rfl)
    have n : (1 : ℝ) / 2 ^ 1075 + 1 / 2 ^ 1072 ≤ 1 / 2 ^ 1071 := by norm_num
    linarith only [this, h3, n, Z0]
  -- `zh·s2` and `pl2`
  obtain ⟨fpl2, apl2, c2⟩ : Fin64 pl2 ∧ |val pl2| ≤ Z / 2 ^ 49 + 1 / 2 ^ 1069 ∧
      |val pl2 - (val zh * val s2 + val pl)| ≤ 1 / 2 ^ 108 := ddl_pl2_N fzh fs2 fpl hz hs2 apl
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
  -- `qt·q1h` and `pl3`
  have aqq2 : |qt| * (145 / 100) ≤ 1 / 2 ^ 58 := by
    have n : (1 / 2 ^ 59 * (100 / 98) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 : ℝ) * (145 / 100) ≤
        1 / 2 ^ 58 := by norm_num
    have h : |val zt| * (100 / 98) * (1 + 1 / 2 ^ 53) ≤
        1 / 2 ^ 59 * (100 / 98) * (1 + 1 / 2 ^ 53) := by
      linarith only [hzt60]
    linarith only [aqt, h, n]
  obtain ⟨fpl3, apl3, c3⟩ : Fin64 pl3 ∧
      |val pl3| ≤ (|qt| * (145 / 100) + |val pl2|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 ∧
      |val pl3 - (qt * val q1h + val pl2)| ≤ 1 / 2 ^ 108 :=
    ddl_pl3_N fqt fq fpl2 aqq aqq2 (by
      have h : Z / 2 ^ 49 ≤ 1 / 255 / 2 ^ 49 := div_le_div_of_nonneg_right hz (by norm_num)
      have n : (1 : ℝ) / 255 / 2 ^ 49 + 1 / 2 ^ 1069 ≤ 101 / 100 / 2 ^ 57 := by norm_num
      linarith only [apl2, h, n])
  have apl2b : |val pl2| ≤ 101 / 100 / 2 ^ 57 := by
    have h : Z / 2 ^ 49 ≤ 1 / 255 / 2 ^ 49 := div_le_div_of_nonneg_right hz (by norm_num)
    have n : (1 : ℝ) / 255 / 2 ^ 49 + 1 / 2 ^ 1069 ≤ 101 / 100 / 2 ^ 57 := by norm_num
    linarith only [apl2, h, n]
  have c1 : |val pl - (P - val ph)| ≤ 1 / 2 ^ 112 := by
    have n : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 112 := by norm_num
    exact epl.trans n
  have aph : |val ph| ≤ 1 / 150 := by
    have := abs_le_of_sub eph
    linarith only [this, Pb]
  have aph2 : 7 / 5 * Z * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 1075 ≤ |val ph| := by
    have := abs_sub_abs_le_abs_sub P (val ph)
    rw [abs_sub_comm] at eph
    linarith only [P2, eph, this]
  refine ⟨fph, fpl3, aph, ?_, ?_, ?_⟩
  · have n : (1 : ℝ) / 2 ^ 58 * (1 + 1 / 2 ^ 51) + 101 / 100 / 2 ^ 57 * (1 + 1 / 2 ^ 51) +
        1 / 2 ^ 1073 ≤ 1 / 2 ^ 56 := by norm_num
    linarith only [apl3, aqq2, apl2b, n]
  · have h1 : |qt| ≤ (Z / 2 ^ 52 + 1 / 2 ^ 1074) * (100 / 98) * (1 + 1 / 2 ^ 53) +
        1 / 2 ^ 1075 := by
      refine aqt.trans ?_
      linarith only [hzt]
    have n : ((1 : ℝ) / 2 ^ 1074 * (100 / 98) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075) * (145 / 100) *
        (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1069 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 + 1 / 2 ^ 1124 ≤
        1 / 2 ^ 1065 := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 1075 / 2 ^ 49 ≤ 1 / 2 ^ 1124 := by norm_num
    linarith only [apl3, h1, apl2, aph2, n, n2, Z0]
  · exact ddl_prod_errN hP c1 c2 c3 hzt60 aq0 eqt hq1 hD1 hz' eden' hq

end Mathri.Log2
