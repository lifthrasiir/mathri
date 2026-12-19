/-
The double-double `th + tl ≈ a + √(1 + a²)` of the binary64 `asinh` program of every mode
(`Mathri.Asinh.asmT`), on real numbers, every operation within `2^-52·|v| + E` of its exact result
`v` (`Mathri.Exp2.weakM`): `Mathri.Asinh.red_s`, `red_r`, `red_newton`, `red_rl` and `red_t` of
round-to-nearest, with the second steps of the Fast2Sums (`sl`, `tl0`) rounded, not exact.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `sh = RM(1 + P)` against `1 + a²`. -/
theorem asm_s {a P S1 E : ℝ} (ha1 : a ^ 2 ≤ 2 ^ 50) (hP : |P - a ^ 2| ≤ 1 / 2 ^ 52 * |a ^ 2| + E)
    (hS1 : |S1 - (1 + P)| ≤ 1 / 2 ^ 52 * |1 + P| + E) (hE : E ≤ 1 / 2 ^ 199) :
    |S1 - (1 + a ^ 2)| ≤ (1 + a ^ 2) / 2 ^ 50 ∧ a ^ 2 + 1 / 4 ≤ S1 := by
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  rw [abs_of_nonneg ha0] at hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have h1P : 0 ≤ 1 + P := by linarith only [p1, ha0, hE]
  rw [abs_of_nonneg h1P] at hS1
  obtain ⟨s1, s2⟩ := abs_le.1 hS1
  refine ⟨?_, by linarith only [s1, p1, ha1, hE, ha0]⟩
  rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, ha0, hE]

/-- `R = RM(√S1)` against `q = √S`. -/
theorem asm_r {S S1 q q1 R E : ℝ} (hq : 1 / 2 ^ 26 ≤ q) (hS : q ^ 2 = S) (hq1 : 0 ≤ q1) (hS1 : q1 ^ 2 = S1)
    (hs : |S1 - S| ≤ S / 2 ^ 50) (hR : |R - q1| ≤ 1 / 2 ^ 52 * |q1| + E)
    (hE : E ≤ 1 / 2 ^ 199) :
    |R - q| ≤ q / 2 ^ 49 ∧ |S1 - R ^ 2| ≤ 3 * S / 2 ^ 51 := by
  have hq0 : 0 < q := by linarith only [hq]
  have k1 : |q1 - q| ≤ q / 2 ^ 50 := by
    have e : |S1 - S| = |q1 - q| * (q1 + q) := by
      rw [← hS, ← hS1, show q1 ^ 2 - q ^ 2 = (q1 - q) * (q1 + q) by ring, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ q1 + q by linarith only [hq1, hq0])]
    rw [e, ← hS] at hs
    have h2 : |q1 - q| * q ≤ q / 2 ^ 50 * q := by
      have := mul_le_mul_of_nonneg_left (show q ≤ q1 + q by linarith only [hq1])
        (abs_nonneg (q1 - q))
      nlinarith only [this, hs]
    exact le_of_mul_le_mul_right h2 hq0
  rw [abs_of_nonneg hq1] at hR
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hEq : E ≤ q / 2 ^ 170 := by linarith only [hE, hq]
  have k2 : |R - q1| ≤ q / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [r1, r2, a1, a2, hEq, hq0]
  refine ⟨by rw [abs_le]; constructor <;> linarith only [r1, r2, a1, a2, hEq, hq0], ?_⟩
  have e : S1 - R ^ 2 = (q1 - R) * (q1 + R) := by rw [← hS1]; ring
  rw [e, abs_mul, abs_sub_comm,
    abs_of_nonneg (show (0 : ℝ) ≤ q1 + R by linarith only [r1, a1, hq0, hq1, hEq])]
  have h3 : q1 + R ≤ 3 * q := by linarith only [r2, a2, hEq, hq0]
  have := mul_le_mul k2 h3 (by linarith only [r1, a1, hq0, hq1, hEq]) (by positivity)
  rw [← hS]; linarith only [this]

/-- **The Newton step** of the square root, from `R` within `q/2^49`. -/
theorem asm_newton {q R : ℝ} (hq : 0 < q) (hR : |R - q| ≤ q / 2 ^ 49) :
    |R + (q ^ 2 - R ^ 2) / (2 * R) - q| ≤ q / 2 ^ 98 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hR0 : 0 < R := by linarith only [r1, hq]
  have e : R + (q ^ 2 - R ^ 2) / (2 * R) - q = (R - q) ^ 2 / (2 * R) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : (R - q) ^ 2 ≤ (q / 2 ^ 49) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have h2 : (q / 2 ^ 49) ^ 2 ≤ q / 2 ^ 98 * (2 * R) := by
    have : q ≤ 2 * R := by linarith only [r1, hq]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ q / 2 ^ 98)
    nlinarith only [this]
  linarith only [h1, h2]

/-- `|X/(2R)| ≤ K·q` for `|X| ≤ K·q²` and `q ≤ 2R`. -/
theorem asm_div_2R {X K R q : ℝ} (hq : 0 < q) (hR : q ≤ 2 * R) (hK : 0 ≤ K)
    (hX : |X| ≤ K * q ^ 2) : |X / (2 * R)| ≤ K * q := by
  have hR0 : 0 < 2 * R := lt_of_lt_of_le hq hR
  rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  have := mul_le_mul_of_nonneg_left hR (mul_nonneg hK hq.le)
  nlinarith only [this, hX]

/-- **The correction** `rl` against `(q² - R²)/(2R)`, for `S1 + (S2 + Q)` within `S/2^100` of
`S`. -/
theorem asm_rl {S S1 S2 Q q R e n E2 rl E : ℝ} (hq : 1 / 2 ^ 26 ≤ q) (hS : q ^ 2 = S)
    (hsum : |S1 + (S2 + Q) - S| ≤ S / 2 ^ 100) (hs : |S1 - S| ≤ S / 2 ^ 50)
    (hR : |R - q| ≤ q / 2 ^ 49) (h13 : |S1 - R ^ 2| ≤ 3 * S / 2 ^ 51)
    (he : |e - (S1 - R ^ 2)| ≤ 1 / 2 ^ 52 * |S1 - R ^ 2| + E)
    (hn : |n - (S2 + Q)| ≤ 1 / 2 ^ 52 * |S2 + Q| + E)
    (hE2 : |E2 - (e + n)| ≤ 1 / 2 ^ 52 * |e + n| + E)
    (hrl : |rl - E2 / (R + R)| ≤ 1 / 2 ^ 52 * |E2 / (R + R)| + E)
    (hE : E ≤ 1 / 2 ^ 199) :
    |rl - (q ^ 2 - R ^ 2) / (2 * R)| ≤ q / 2 ^ 96 ∧ |rl| ≤ 6 * q / 2 ^ 51 := by
  have hq0 : 0 < q := by linarith only [hq]
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hSE : E ≤ S / 2 ^ 140 := by
    have := pow_le_pow_left₀ (by norm_num) hq 2
    rw [hS] at this; norm_num at this; linarith only [this, hE]
  have hEq : E ≤ q / 2 ^ 170 := by linarith only [hE, hq]
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have h2R : q ≤ 2 * R := by linarith only [r1, hq0]
  have hSQ : |S2 + Q| ≤ 21 / 10 * S / 2 ^ 51 := by
    have k := abs_add_le (S1 + (S2 + Q) - S) (-(S1 - S))
    rw [show S1 + (S2 + Q) - S + -(S1 - S) = S2 + Q by ring, abs_neg] at k
    linarith only [k, hsum, hs, hS0]
  set D := q ^ 2 - R ^ 2 with hDd
  set δ := S1 + (S2 + Q) - S with hδ
  have eD : D = (S1 - R ^ 2) + (S2 + Q) - δ := by rw [hDd, hS, hδ]; ring
  clear_value D δ
  have bD : |D| ≤ 52 / 10 * S / 2 ^ 51 := by
    rw [eD]
    have k1 := abs_sub ((S1 - R ^ 2) + (S2 + Q)) δ
    have k2 := abs_add_le (S1 - R ^ 2) (S2 + Q)
    linarith only [k1, k2, h13, hSQ, hsum, hS0]
  have b1 : |e + n - D| ≤ 6 * S / 2 ^ 100 + 2 * E := by
    rw [eD, show e + n - ((S1 - R ^ 2) + (S2 + Q) - δ) =
      (e - (S1 - R ^ 2)) + (n - (S2 + Q)) + δ by ring]
    have k1 := abs_add_three (e - (S1 - R ^ 2)) (n - (S2 + Q)) δ
    linarith only [k1, he, hn, h13, hSQ, hsum, hS0]
  have bEn : |e + n| ≤ 6 * S / 2 ^ 51 := by
    have := abs_add_le D (e + n - D); rw [add_sub_cancel] at this
    linarith only [this, bD, b1, hSE, hS0]
  have b2 : |E2 - D| ≤ 8 * S / 2 ^ 100 + 3 * E := by
    have := abs_add_le (E2 - (e + n)) (e + n - D); rw [sub_add_sub_cancel] at this
    linarith only [this, hE2, b1, bEn, hS0]
  have bE2 : |E2| ≤ 6 * S / 2 ^ 51 := by
    have := abs_add_le D (E2 - D); rw [add_sub_cancel] at this
    linarith only [this, bD, b2, hSE, hS0]
  rw [show R + R = 2 * R by ring] at hrl
  have d1 : |E2 / (2 * R)| ≤ 6 / 2 ^ 51 * q :=
    asm_div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bE2])
  have d2 : |(E2 - D) / (2 * R)| ≤ 9 / 2 ^ 100 * q := by
    refine asm_div_2R hq0 h2R (by norm_num) ?_
    rw [hS]; linarith only [b2, hSE, hS0]
  have d3 : |D / (2 * R)| ≤ 52 / 10 / 2 ^ 51 * q :=
    asm_div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bD])
  have k : |rl - D / (2 * R)| ≤ q / 2 ^ 96 := by
    rw [show rl - D / (2 * R) = (rl - E2 / (2 * R)) + (E2 - D) / (2 * R) by ring]
    have := abs_add_le (rl - E2 / (2 * R)) ((E2 - D) / (2 * R))
    have k1 := mul_le_mul_of_nonneg_left d1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, hrl, k1, d2, hEq, hq]
  refine ⟨k, ?_⟩
  have := abs_add_le (D / (2 * R)) (rl - D / (2 * R)); rw [add_sub_cancel] at this
  linarith only [this, k, d3, hq0]

/-- **The sum** `th + tl` against `X + q`, `th = RM(R + X)`, `th - R` exact,
`tl0 = RM(X - (th - R))`, `tl = RM(tl0 + rl)`. -/
theorem asm_t {a q R rl th tl0 tl E : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) (hR : |R - q| ≤ q / 2 ^ 49)
    (hnew : |R + rl - q| ≤ q / 2 ^ 95) (hrl : |rl| ≤ 6 * q / 2 ^ 51)
    (hth : |th - (R + a)| ≤ 1 / 2 ^ 52 * |R + a| + E)
    (htl0 : |tl0 - (a - (th - R))| ≤ 1 / 2 ^ 52 * |a - (th - R)| + E)
    (htl : |tl - (tl0 + rl)| ≤ 1 / 2 ^ 52 * |tl0 + rl| + E)
    (hE : E ≤ 1 / 2 ^ 199) :
    |th + tl - (a + q)| ≤ (a + q) / 2 ^ 94 ∧ |tl| ≤ th / 2 ^ 47 ∧ (a + q) / 2 ≤ th := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hRa : 0 ≤ R + a := by linarith only [r1, hq, ha]
  rw [abs_of_nonneg hRa] at hth
  obtain ⟨t1, t2⟩ := abs_le.1 hth
  have bX : |a - (th - R)| ≤ (R + a) / 2 ^ 52 + E := by
    rw [show a - (th - R) = -(th - (R + a)) by ring, abs_neg]; linarith only [hth]
  have bt0 : |tl0| ≤ (R + a) / 2 ^ 51 + 2 * E := by
    have k := abs_add_le (a - (th - R)) (tl0 - (a - (th - R)))
    rw [add_sub_cancel] at k
    have := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [k, htl0, bX, this, hRa, hE, r1, hq, ha]
  have b1 : |tl0 + rl| ≤ (R + a) / 2 ^ 51 + 2 * E + 6 * q / 2 ^ 51 := by
    have := abs_add_le tl0 rl; linarith only [this, bt0, hrl]
  have e : th + tl - (a + q) = (tl - (tl0 + rl)) + (tl0 - (a - (th - R))) + (R + rl - q) := by
    ring
  have hE0 : E ≤ q / 2 ^ 190 := by linarith only [hE, hq]
  refine ⟨?_, ?_, by linarith only [t1, r1, r2, ha, hq, hE0]⟩
  · rw [e]
    have k := abs_add_three (tl - (tl0 + rl)) (tl0 - (a - (th - R))) (R + rl - q)
    have k2 := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have k3 := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [k, htl, htl0, k2, k3, hnew, r2, ha, hq, hE0]
  · have := abs_add_le (tl0 + rl) (tl - (tl0 + rl)); rw [add_sub_cancel] at this
    have k2 := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, b1, htl, k2, t1, r1, r2, ha, hq, hE0]

end Mathri.Asinh
