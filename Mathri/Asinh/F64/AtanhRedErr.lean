/-
The errors of `(1 + a)/(1 - a)` as a double-double (`Mathri.Asinh.F64.AtanhRed`), on real numbers,
for `0 ≤ a ≤ 1 - 2^-53`. With `N = 1 + a = NH + NL` (exact) and `D = 1 - a`, `DH = RN(D)`,
`DL = RN(D - DH)` and `Q = RN(NH/DH)`:

* `atr_nd`: `NH`, `NL` and `DH` against `N` and `D`;
* `atr_q`: `|NH - Q·DH| ≤ 2.1·2^-53` and `Q·DH ≈ NH`;
* `atanh_div_real`: with `R = RN(NH - Q·DH)`, `S = RN(R + NL)`, `S2 = RN(S - Q·DL)` and
  `QL = RN(S2/DH)`, `Q + QL` is within `t/2^98` of `t = N/D`, and `|QL| ≤ Q/2^48`.

The remainder `N - Q·D = (NH - Q·DH) + NL - Q·(D - DH)` is about `2^-52`, so each of its roundings
costs about `2^-105`, against `t ≥ 1/D`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- A rounded quotient, multiplied out. -/
private theorem atr_rel_mul {Q X Y E : ℝ} (hY : 0 < Y) (h : |Q - X / Y| ≤ 1 / 2 ^ 53 * |X / Y| + E) :
    |Q * Y - X| ≤ 1 / 2 ^ 53 * |X| + E * Y := by
  have hY' := hY.ne'
  have e : Q * Y - X = (Q - X / Y) * Y := by field_simp
  rw [e, abs_mul, abs_of_pos hY]
  rw [abs_div, abs_of_pos hY] at h
  have k := mul_le_mul_of_nonneg_right h hY.le
  have e2 : (1 / 2 ^ 53 * (|X| / Y) + E) * Y = 1 / 2 ^ 53 * |X| + E * Y := by field_simp
  linarith only [k, e2]

/-- `NH`, `NL`, `DH` against `1 + a` and `1 - a`. -/
theorem atr_nd {A NH NL DH E : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1 - 1 / 2 ^ 53)
    (hNH : |NH - (1 + A)| ≤ 1 / 2 ^ 53 * |1 + A| + E) (hN : NH + NL = 1 + A)
    (hDH : |DH - (1 - A)| ≤ 1 / 2 ^ 53 * |1 - A| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    1 - 1 / 2 ^ 52 ≤ NH ∧ NH ≤ 2 + 3 / 2 ^ 53 ∧ |NL| ≤ 21 / 10 / 2 ^ 53 ∧
      |DH - (1 - A)| ≤ 101 / 100 * (1 - A) / 2 ^ 53 ∧ 1 / 2 ^ 54 ≤ DH ∧ DH ≤ 1 + 1 / 2 ^ 52 := by
  rw [abs_of_nonneg (by linarith only [hA0] : (0 : ℝ) ≤ 1 + A)] at hNH
  rw [abs_of_nonneg (by linarith only [hA1] : (0 : ℝ) ≤ 1 - A)] at hDH
  obtain ⟨n1, n2⟩ := abs_le.1 hNH
  obtain ⟨d1, d2⟩ := abs_le.1 hDH
  have hED : E ≤ (1 - A) / 2 ^ 900 := by linarith only [hE, hA1]
  refine ⟨by linarith only [n1, hA0, hA1, hE], by linarith only [n2, hA1, hE], ?_, ?_,
    by linarith only [d1, hA1, hED], by linarith only [d2, hA0, hE]⟩
  · rw [show NL = -(NH - (1 + A)) by linarith only [hN], abs_neg, abs_le]
    constructor <;> linarith only [n1, n2, hA0, hA1, hE]
  · rw [abs_le]; constructor <;> linarith only [d1, d2, hED]

/-- `Q = RN(NH/DH)`, multiplied out. -/
theorem atr_q {NH DH Q E : ℝ} (hn1 : 1 - 1 / 2 ^ 52 ≤ NH) (hn2 : NH ≤ 2 + 3 / 2 ^ 53)
    (hd0 : 1 / 2 ^ 54 ≤ DH) (hd1 : DH ≤ 1 + 1 / 2 ^ 52)
    (hQ : |Q - NH / DH| ≤ 1 / 2 ^ 53 * |NH / DH| + E) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 1000) :
    |NH - Q * DH| ≤ 21 / 10 / 2 ^ 53 ∧ 99 / 100 ≤ Q * DH ∧ Q * DH ≤ 201 / 100 ∧ 0 < Q ∧
      Q ≤ 2 ^ 57 := by
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) hd0
  have k := atr_rel_mul hD hQ
  rw [abs_of_nonneg (by linarith only [hn1] : (0 : ℝ) ≤ NH)] at k
  have kE := mul_le_mul_of_nonneg_left hd1 hE0
  have k1 : |NH - Q * DH| ≤ 21 / 10 / 2 ^ 53 := by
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
/-- **The double-double quotient** `Q + QL` against `(1 + a)/(1 - a)`. -/
theorem atanh_div_real {A NH NL DH DL Q R S P S2 QL E : ℝ} (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1 - 1 / 2 ^ 53)
    (hNH : |NH - (1 + A)| ≤ 1 / 2 ^ 53 * |1 + A| + E) (hN : NH + NL = 1 + A)
    (hDH : |DH - (1 - A)| ≤ 1 / 2 ^ 53 * |1 - A| + E)
    (hDL : |DL - (1 - DH - A)| ≤ 1 / 2 ^ 53 * |1 - DH - A| + E)
    (hQ : |Q - NH / DH| ≤ 1 / 2 ^ 53 * |NH / DH| + E)
    (hR : |R - (-Q * DH + NH)| ≤ 1 / 2 ^ 53 * |-Q * DH + NH| + E)
    (hS : |S - (R + NL)| ≤ 1 / 2 ^ 53 * |R + NL| + E)
    (hP : |P - Q * DL| ≤ 1 / 2 ^ 53 * |Q * DL| + E)
    (hS2 : |S2 - (S - P)| ≤ 1 / 2 ^ 53 * |S - P| + E)
    (hQL : |QL - S2 / DH| ≤ 1 / 2 ^ 53 * |S2 / DH| + E)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 1000) :
    |Q + QL - (1 + A) / (1 - A)| ≤ (1 + A) / (1 - A) / 2 ^ 98 ∧ |QL| ≤ Q / 2 ^ 48 := by
  obtain ⟨n1, n2, bNL, bDD, d0, d1⟩ := atr_nd hA0 hA1 hNH hN hDH hE
  obtain ⟨bX1, q1, q2, hQ0, hQ57⟩ := atr_q n1 n2 d0 d1 hQ hE0 hE
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) d0
  have hDA : (1 : ℝ) / 2 ^ 53 ≤ 1 - A := by linarith only [hA1]
  obtain ⟨dd1, dd2⟩ := abs_le.1 bDD
  -- `R`, `S`
  rw [show -Q * DH + NH = NH - Q * DH by ring] at hR
  have eR : |R - (NH - Q * DH)| ≤ 22 / 10 / 2 ^ 106 + E := by
    have := mul_le_mul_of_nonneg_left bX1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hR, this]
  have bR : |R| ≤ 22 / 10 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub R (NH - Q * DH); linarith only [this, eR, bX1, hE]
  have bRN : |R + NL| ≤ 43 / 10 / 2 ^ 53 := by
    have := abs_add_le R NL; linarith only [this, bR, bNL]
  have eS : |S - (R + NL)| ≤ 5 / 2 ^ 106 := by
    have := mul_le_mul_of_nonneg_left bRN (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hS, this, hE]
  have bS : |S| ≤ 44 / 10 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub S (R + NL); linarith only [this, eS, bRN]
  -- `Q·D`, `DL`
  have hQD : Q * (1 - A) ≤ 202 / 100 := by
    have := mul_le_mul_of_nonneg_left dd1 hQ0.le
    linarith only [this, q2]
  have hQD0 : 0 ≤ Q * (1 - A) := mul_nonneg hQ0.le (by linarith only [hDA])
  rw [show 1 - DH - A = -(DH - (1 - A)) by ring, abs_neg] at hDL
  have eDL : |DL - -(DH - (1 - A))| ≤ 102 / 100 * (1 - A) / 2 ^ 106 := by
    have := mul_le_mul_of_nonneg_left bDD (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hDL, this, hE, hDA]
  have bDL : |DL| ≤ 102 / 100 * (1 - A) / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub DL (-(DH - (1 - A)))
    rw [abs_neg] at this; linarith only [this, eDL, bDD, hDA]
  have bQDL : |Q * DL| ≤ 207 / 100 / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left bDL hQ0.le
    linarith only [this, hQD]
  have eQDL : |Q * (DL - -(DH - (1 - A)))| ≤ 3 / 2 ^ 106 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left eDL hQ0.le
    linarith only [this, hQD]
  -- `S2`
  have bX3 : |S - Q * DL| ≤ 652 / 100 / 2 ^ 53 := by
    have := abs_sub S (Q * DL); linarith only [this, bS, bQDL]
  have eP : |P - Q * DL| ≤ 3 / 2 ^ 106 := by
    have := mul_le_mul_of_nonneg_left bQDL (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hP, this, hE]
  have bX4 : |S - P| ≤ 653 / 100 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (S - P) (S - Q * DL)
    rw [show S - P - (S - Q * DL) = -(P - Q * DL) by ring, abs_neg] at this
    linarith only [this, bX3, eP]
  have eS2 : |S2 - (S - Q * DL)| ≤ 10 / 2 ^ 106 := by
    have := mul_le_mul_of_nonneg_left bX4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k := abs_add_le (S2 - (S - P)) (Q * DL - P)
    rw [show S2 - (S - P) + (Q * DL - P) = S2 - (S - Q * DL) by ring, abs_sub_comm (Q * DL)] at k
    linarith only [hS2, this, hE, k, eP]
  have bS2 : |S2| ≤ 66 / 10 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub S2 (S - Q * DL); linarith only [this, eS2, bX3]
  -- `QL`
  have kQL := atr_rel_mul hD hQL
  have eQL : |QL * DH - S2| ≤ 7 / 2 ^ 106 := by
    have k1 := mul_le_mul_of_nonneg_left bS2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_left d1 hE0
    linarith only [kQL, k1, k2, hE]
  have bQL : |QL| * DH ≤ 67 / 10 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (QL * DH) S2
    rw [abs_mul, abs_of_pos hD] at this
    linarith only [this, eQL, bS2]
  have hQL0 := abs_nonneg QL
  refine ⟨?_, ?_⟩
  · -- `(Q + QL)·D - N = (QL·DH - S2) + (S2 - ρ) + QL·(D - DH)`
    have bQLD : |QL| * (1 - A) ≤ 68 / 10 / 2 ^ 53 := by
      have := mul_le_mul_of_nonneg_left dd1 hQL0
      linarith only [this, bQL]
    have eQLD : |QL * ((1 - A) - DH)| ≤ 7 / 2 ^ 106 := by
      rw [abs_mul, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left bDD hQL0
      linarith only [this, bQLD]
    have e : (Q + QL) * (1 - A) - (1 + A) = (QL * DH - S2) + (S2 - (S - Q * DL)) +
        (S - (R + NL)) + (R - (NH - Q * DH)) - Q * (DL - -(DH - (1 - A))) +
        QL * ((1 - A) - DH) := by linear_combination hN
    have k : |(Q + QL) * (1 - A) - (1 + A)| ≤ (1 + A) / 2 ^ 98 * 1 := by
      rw [e]
      have a1 := abs_add_le ((QL * DH - S2) + (S2 - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH)) - Q * (DL - -(DH - (1 - A)))) (QL * ((1 - A) - DH))
      have a2 := abs_sub ((QL * DH - S2) + (S2 - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH))) (Q * (DL - -(DH - (1 - A))))
      have a3 := abs_add_le ((QL * DH - S2) + (S2 - (S - Q * DL)) + (S - (R + NL)))
        (R - (NH - Q * DH))
      have a4 := abs_add_le ((QL * DH - S2) + (S2 - (S - Q * DL))) (S - (R + NL))
      have a5 := abs_add_le (QL * DH - S2) (S2 - (S - Q * DL))
      linarith only [a1, a2, a3, a4, a5, eQL, eS2, eS, eR, eQDL, eQLD, hE, hA0]
    have hD0 : 0 < 1 - A := by linarith only [hDA]
    have hD0' := hD0.ne'
    have e2 : (1 + A) / (1 - A) / 2 ^ 98 * (1 - A) = (1 + A) / 2 ^ 98 * 1 := by field_simp
    rw [show Q + QL - (1 + A) / (1 - A) = ((Q + QL) * (1 - A) - (1 + A)) / (1 - A) by
      rw [eq_div_iff hD0', sub_mul, div_mul_cancel₀ _ hD0'], abs_div, abs_of_pos hD0,
      div_le_iff₀ hD0, e2]
    exact k
  · have k : |QL| * DH ≤ Q / 2 ^ 48 * DH := by
      have : Q / 2 ^ 48 * DH = (Q * DH) / 2 ^ 48 := by ring
      rw [this]; linarith only [bQL, q1]
    exact le_of_mul_le_mul_right k hD

end Mathri.Asinh
