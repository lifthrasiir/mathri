/-
The real-valued error bound of `Mathri.Log2.ddl_prodN` (`Mathri.Log2.F64.Dd.NoFma.Prod`):
`Mathri.Log2.F64.Dd.Prod`'s `prod_err` with the three roundings given as absolute bounds.
-/
module

public import Mathri.Log2.F64.Dd.Fn
import all Mathri.Log2.F64.Dd.Prod
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2


open Mathri.F64

set_option exponentiation.threshold 2000

/-- The error of the FMA-free products, on real numbers. -/
theorem ddl_prod_errN {zh zt s1 s2 q P ph pl pl2 pl3 qt D : ℝ} (hP : P = zh * s1)
    (b1 : |pl - (P - ph)| ≤ 1 / 2 ^ 112)
    (b2 : |pl2 - (zh * s2 + pl)| ≤ 1 / 2 ^ 108)
    (b3 : |pl3 - (qt * q + pl2)| ≤ 1 / 2 ^ 108)
    (hzt60 : |zt| ≤ 1 / 2 ^ 59)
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

end Mathri.Log2
