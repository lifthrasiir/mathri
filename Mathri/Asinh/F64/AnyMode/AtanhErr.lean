/-
The double-double quotient `q + ql ≈ (1 + a)/(1 - a)` of the binary64 `atanh` program of every
mode (`Mathri.Asinh.atmT`), on real numbers, every operation within `2^-52·|v| + E` of its exact
result `v` (`Mathri.Exp2.weakM`), `1 - dh` and `nh - 1` exact: `atm_div_real`, as
`Mathri.Asinh.atanh_div_real` in round-to-nearest, with `nl` rounded too.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `Q` within `2^-52` of `X/Y`, multiplied out. -/
theorem atm_rel_mul {Q X Y E : ℝ} (hY : 0 < Y) (h : |Q - X / Y| ≤ 1 / 2 ^ 52 * |X / Y| + E) :
    |Q * Y - X| ≤ 1 / 2 ^ 52 * |X| + E * Y := by
  have hY' := hY.ne'
  have e : Q * Y - X = (Q - X / Y) * Y := by field_simp
  rw [e, abs_mul, abs_of_pos hY]
  rw [abs_div, abs_of_pos hY] at h
  have k := mul_le_mul_of_nonneg_right h hY.le
  have e2 : (1 / 2 ^ 52 * (|X| / Y) + E) * Y = 1 / 2 ^ 52 * |X| + E * Y := by field_simp
  linarith only [k, e2]

/-- The numerator and the denominator. -/
theorem atm_nd {A NH NL DH DL E : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1 - 1 / 2 ^ 53)
    (hNH : |NH - (1 + A)| ≤ 1 / 2 ^ 52 * |1 + A| + E)
    (hNL : |NL - (A - (NH - 1))| ≤ 1 / 2 ^ 52 * |A - (NH - 1)| + E)
    (hDH : |DH - (1 - A)| ≤ 1 / 2 ^ 52 * |1 - A| + E)
    (hDL : |DL - (1 - DH - A)| ≤ 1 / 2 ^ 52 * |1 - DH - A| + E)
    (hE : E ≤ 1 / 2 ^ 199) :
    1 - 1 / 2 ^ 51 ≤ NH ∧ NH ≤ 2 + 3 / 2 ^ 52 ∧ |NL| ≤ 21 / 10 / 2 ^ 52 ∧
      |NH + NL - (1 + A)| ≤ 22 / 10 / 2 ^ 104 ∧
      |DH - (1 - A)| ≤ 101 / 100 * (1 - A) / 2 ^ 52 ∧ 1 / 2 ^ 54 ≤ DH ∧ DH ≤ 1 + 1 / 2 ^ 51 ∧
      |DL| ≤ 102 / 100 * (1 - A) / 2 ^ 52 ∧
      |DL + (DH - (1 - A))| ≤ 102 / 100 * (1 - A) / 2 ^ 104 := by
  rw [abs_of_nonneg (by linarith only [hA0] : (0 : ℝ) ≤ 1 + A)] at hNH
  rw [abs_of_nonneg (by linarith only [hA1] : (0 : ℝ) ≤ 1 - A)] at hDH
  obtain ⟨n1, n2⟩ := abs_le.1 hNH
  obtain ⟨d1, d2⟩ := abs_le.1 hDH
  have hDA : (1 : ℝ) / 2 ^ 53 ≤ 1 - A := by linarith only [hA1]
  have hED : E ≤ (1 - A) / 2 ^ 140 := by linarith only [hE, hDA]
  have bX : |A - (NH - 1)| ≤ 2 / 2 ^ 52 + 1 / 2 ^ 198 := by
    rw [show A - (NH - 1) = -(NH - (1 + A)) by ring, abs_neg, abs_le]
    constructor <;> linarith only [n1, n2, hA0, hA1, hE]
  obtain ⟨l1, l2⟩ := abs_le.1 hNL
  obtain ⟨x1, x2⟩ := abs_le.1 bX
  have eNL : |NH + NL - (1 + A)| ≤ 22 / 10 / 2 ^ 104 := by
    rw [show NH + NL - (1 + A) = NL - (A - (NH - 1)) by ring]
    have := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hNL, this, hE]
  have bDD : |DH - (1 - A)| ≤ 101 / 100 * (1 - A) / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, hED]
  rw [show 1 - DH - A = -(DH - (1 - A)) by ring, abs_neg] at hDL
  have eDL : |DL + (DH - (1 - A))| ≤ 102 / 100 * (1 - A) / 2 ^ 104 := by
    rw [show DL + (DH - (1 - A)) = DL - -(DH - (1 - A)) by ring]
    have := mul_le_mul_of_nonneg_left bDD (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hDL, this, hED, hDA]
  have bDL : |DL| ≤ 102 / 100 * (1 - A) / 2 ^ 52 := by
    have k := abs_add_le (DL + (DH - (1 - A))) (-(DH - (1 - A)))
    rw [show DL + (DH - (1 - A)) + -(DH - (1 - A)) = DL by ring, abs_neg] at k
    linarith only [k, eDL, bDD, hDA]
  refine ⟨by linarith only [n1, hA0, hA1, hE], by linarith only [n2, hA1, hE], ?_, eNL, bDD,
    by linarith only [d1, hA1, hED], by linarith only [d2, hA0, hE], bDL, eDL⟩
  have := abs_sub_abs_le_abs_sub NL (A - (NH - 1))
  have := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  rw [abs_le]; constructor <;> linarith only [l1, l2, x1, x2, this, hE]

/-- `Q = RM(NH/DH)`, multiplied out. -/
theorem atm_q {NH DH Q E : ℝ} (hn1 : 1 - 1 / 2 ^ 51 ≤ NH) (hn2 : NH ≤ 2 + 3 / 2 ^ 52)
    (hd0 : 1 / 2 ^ 54 ≤ DH) (hd1 : DH ≤ 1 + 1 / 2 ^ 51)
    (hQ : |Q - NH / DH| ≤ 1 / 2 ^ 52 * |NH / DH| + E) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 199) :
    |NH - Q * DH| ≤ 21 / 10 / 2 ^ 52 ∧ 99 / 100 ≤ Q * DH ∧ Q * DH ≤ 201 / 100 ∧ 0 < Q ∧
      Q ≤ 2 ^ 57 := by
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) hd0
  have k := atm_rel_mul hD hQ
  rw [abs_of_nonneg (by linarith only [hn1] : (0 : ℝ) ≤ NH)] at k
  have kE := mul_le_mul_of_nonneg_left hd1 hE0
  have k1 : |NH - Q * DH| ≤ 21 / 10 / 2 ^ 52 := by
    rw [abs_sub_comm]; linarith only [k, kE, hn2, hE]
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  have hq1 : 99 / 100 ≤ Q * DH := by linarith only [a2, hn1]
  have hQ0 : 0 < Q := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hD.le
    linarith only [this, hq1]
  refine ⟨k1, hq1, by linarith only [a1, hn2], hQ0, ?_⟩
  have := mul_le_mul_of_nonneg_left hd0 hQ0.le
  linarith only [this, a1, hn2]

set_option maxRecDepth 8000 in
/-- **The double-double quotient** `Q + QL` against `(1 + a)/(1 - a)`, in a directed mode. -/
theorem atm_div_real {A NH NL DH DL Q R S P QL E : ℝ} (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1 - 1 / 2 ^ 53)
    (hNH : |NH - (1 + A)| ≤ 1 / 2 ^ 52 * |1 + A| + E)
    (hNL : |NL - (A - (NH - 1))| ≤ 1 / 2 ^ 52 * |A - (NH - 1)| + E)
    (hDH : |DH - (1 - A)| ≤ 1 / 2 ^ 52 * |1 - A| + E)
    (hDL : |DL - (1 - DH - A)| ≤ 1 / 2 ^ 52 * |1 - DH - A| + E)
    (hQ : |Q - NH / DH| ≤ 1 / 2 ^ 52 * |NH / DH| + E)
    (hR : |R - (-Q * DH + NH)| ≤ 1 / 2 ^ 52 * |-Q * DH + NH| + E)
    (hS : |S - (R + NL)| ≤ 1 / 2 ^ 52 * |R + NL| + E)
    (hP : |P - (-Q * DL + S)| ≤ 1 / 2 ^ 52 * |-Q * DL + S| + E)
    (hQL : |QL - P / DH| ≤ 1 / 2 ^ 52 * |P / DH| + E)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 199) :
    |Q + QL - (1 + A) / (1 - A)| ≤ (1 + A) / (1 - A) / 2 ^ 96 ∧ |QL| ≤ Q / 2 ^ 47 ∧ 0 < Q := by
  obtain ⟨n1, n2, bNL, eN, bDD, d0, d1, bDL, eDL⟩ := atm_nd hA0 hA1 hNH hNL hDH hDL hE
  obtain ⟨bX1, q1, q2, hQ0, -⟩ := atm_q n1 n2 d0 d1 hQ hE0 hE
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) d0
  have hDA : (1 : ℝ) / 2 ^ 53 ≤ 1 - A := by linarith only [hA1]
  obtain ⟨dd1, dd2⟩ := abs_le.1 bDD
  -- `R`, `S`
  rw [show -Q * DH + NH = NH - Q * DH by ring] at hR
  have eR : |R - (NH - Q * DH)| ≤ 22 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bX1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hR, this, hE]
  have bR : |R| ≤ 22 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub R (NH - Q * DH); linarith only [this, eR, bX1]
  have bRN : |R + NL| ≤ 43 / 10 / 2 ^ 52 := by
    have := abs_add_le R NL; linarith only [this, bR, bNL]
  have eS : |S - (R + NL)| ≤ 44 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bRN (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hS, this, hE]
  have bS : |S| ≤ 44 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub S (R + NL); linarith only [this, eS, bRN]
  -- `Q·DL`
  have hQD : Q * (1 - A) ≤ 205 / 100 := by
    have := mul_le_mul_of_nonneg_left dd1 hQ0.le
    have k : Q * (101 / 100 * (1 - A) / 2 ^ 52) ≤ 1 / 2 ^ 40 * (Q * (1 - A)) := by
      have : 0 ≤ Q * (1 - A) := mul_nonneg hQ0.le (by linarith only [hDA])
      nlinarith only [this]
    nlinarith only [this, q2, k]
  have bQDL : |Q * DL| ≤ 210 / 100 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left bDL hQ0.le
    have e : Q * (102 / 100 * (1 - A) / 2 ^ 52) = 102 / 100 / 2 ^ 52 * (Q * (1 - A)) := by ring
    linarith only [this, hQD, e]
  have eQDL : |Q * (DL + (DH - (1 - A)))| ≤ 22 / 10 / 2 ^ 104 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left eDL hQ0.le
    have e : Q * (102 / 100 * (1 - A) / 2 ^ 104) = 102 / 100 / 2 ^ 104 * (Q * (1 - A)) := by ring
    linarith only [this, hQD, e]
  -- `P`
  rw [show -Q * DL + S = S - Q * DL by ring] at hP
  have bX3 : |S - Q * DL| ≤ 655 / 100 / 2 ^ 52 := by
    have := abs_sub S (Q * DL); linarith only [this, bS, bQDL]
  have eP : |P - (S - Q * DL)| ≤ 66 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bX3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hP, this, hE]
  have bP : |P| ≤ 66 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub P (S - Q * DL); linarith only [this, eP, bX3]
  -- `QL`
  have kQL := atm_rel_mul hD hQL
  have eQL : |QL * DH - P| ≤ 67 / 10 / 2 ^ 104 := by
    have k1 := mul_le_mul_of_nonneg_left bP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have k2 := mul_le_mul_of_nonneg_left d1 hE0
    linarith only [kQL, k1, k2, hE]
  have bQL : |QL| * DH ≤ 67 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (QL * DH) P
    rw [abs_mul, abs_of_pos hD] at this
    linarith only [this, eQL, bP]
  have hQL0 := abs_nonneg QL
  refine ⟨?_, ?_, hQ0⟩
  · have bQLD : |QL| * (1 - A) ≤ 68 / 10 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left dd1 hQL0
      have k : |QL| * (101 / 100 * (1 - A) / 2 ^ 52) ≤ 1 / 2 ^ 40 * (|QL| * (1 - A)) := by
        have : 0 ≤ |QL| * (1 - A) := mul_nonneg hQL0 (by linarith only [hDA])
        nlinarith only [this]
      nlinarith only [this, bQL, k]
    have eQLD : |QL * ((1 - A) - DH)| ≤ 7 / 2 ^ 104 := by
      rw [abs_mul, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left bDD hQL0
      have e : |QL| * (101 / 100 * (1 - A) / 2 ^ 52) = 101 / 100 / 2 ^ 52 * (|QL| * (1 - A)) := by
        ring
      linarith only [this, bQLD, e]
    have e : (Q + QL) * (1 - A) - (1 + A) = (QL * DH - P) + (P - (S - Q * DL)) +
        (S - (R + NL)) + (R - (NH - Q * DH)) + (NH + NL - (1 + A)) -
        Q * (DL + (DH - (1 - A))) + QL * ((1 - A) - DH) := by ring
    have k : |(Q + QL) * (1 - A) - (1 + A)| ≤ (1 + A) / 2 ^ 96 * 1 := by
      rw [e]
      have a1 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH)) + (NH + NL - (1 + A)) - Q * (DL + (DH - (1 - A))))
        (QL * ((1 - A) - DH))
      have a2 := abs_sub ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH)) + (NH + NL - (1 + A))) (Q * (DL + (DH - (1 - A))))
      have a3 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH))) (NH + NL - (1 + A))
      have a4 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)))
        (R - (NH - Q * DH))
      have a5 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL))) (S - (R + NL))
      have a6 := abs_add_le (QL * DH - P) (P - (S - Q * DL))
      linarith only [a1, a2, a3, a4, a5, a6, eQL, eP, eS, eR, eN, eQDL, eQLD, hA0]
    have hD0 : 0 < 1 - A := by linarith only [hDA]
    have hD0' := hD0.ne'
    have e2 : (1 + A) / (1 - A) / 2 ^ 96 * (1 - A) = (1 + A) / 2 ^ 96 * 1 := by field_simp
    rw [show Q + QL - (1 + A) / (1 - A) = ((Q + QL) * (1 - A) - (1 + A)) / (1 - A) by
      rw [eq_div_iff hD0', sub_mul, div_mul_cancel₀ _ hD0'], abs_div, abs_of_pos hD0,
      div_le_iff₀ hD0, e2]
    exact k
  · have k : |QL| * DH ≤ Q / 2 ^ 47 * DH := by
      have : Q / 2 ^ 47 * DH = (Q * DH) / 2 ^ 47 := by ring
      rw [this]; linarith only [bQL, q1]
    exact le_of_mul_le_mul_right k hD

end Mathri.Asinh
