/-
The errors of `x + √(x² - 1)` as a double-double (`Mathri.Asinh.F64.AcoshRed`), on real numbers,
for `1 < x < 2^25`: the lemmas of `Mathri.Asinh.F64.RedErr` with `q = √(x² - 1)` as small as
`2^-26` (there `q ≥ 1`). With `u = x - 1`, `S = u² + 2u = S1 + (S2 + Q)` (`P + Q = u²` and
`S1 + S2 = P + 2u` exact), `q = √S`, `q1 = √S1` and `R = RN(q1)`:

* `acosh_s`: `S1` is within `S/2^51` of `S`;
* `acosh_r`: `R` is within `q/2^50` of `q`, and `|S1 - R²| ≤ 3·S/2^52`;
* `acosh_rl`: `rl = RN(RN(RN(S1 - R²) + RN(S2 + Q))/(2R))` is within `q/2^100` of
  `(q² - R²)/(2R)`;
* `acosh_t64`: with `th = RN(x + R)`, `tl0 = x + R - th` and `tl = RN(tl0 + rl)`, `th + tl` is within
  `(x + q)/2^98` of `x + q`, and `|tl| ≤ th/2^48`.
-/
module

public import Mathri.Asinh.F64.RedErr

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `S1 = RN(RN(u²) + 2u)` against `S = u² + 2u`. -/
theorem acosh_s {u P S1 E : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2 ^ 25)
    (hP : |P - u ^ 2| ≤ 1 / 2 ^ 53 * |u ^ 2| + E)
    (hS1 : |S1 - (P + 2 * u)| ≤ 1 / 2 ^ 53 * |P + 2 * u| + E) (hE : E ≤ 1 / 2 ^ 1000)
    (hS : 1 / 2 ^ 52 ≤ u ^ 2 + 2 * u) :
    |S1 - (u ^ 2 + 2 * u)| ≤ (u ^ 2 + 2 * u) / 2 ^ 51 := by
  have ha0 : 0 ≤ u ^ 2 := sq_nonneg u
  rw [abs_of_nonneg ha0] at hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have hu2 : u ^ 2 ≤ 2 ^ 50 := by
    have := pow_le_pow_left₀ hu0 hu1 2; rw [← pow_mul] at this; exact this
  have h1P : 0 ≤ P + 2 * u := by linarith only [p1, ha0, hE, hu0, hS]
  rw [abs_of_nonneg h1P] at hS1
  obtain ⟨s1, s2⟩ := abs_le.1 hS1
  rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, ha0, hE, hu0, hu2, hS]

/-- `R = RN(√S1)` against `q = √S`. -/
theorem acosh_r {S S1 q q1 R E : ℝ} (hq : 1 / 2 ^ 26 ≤ q) (hS : q ^ 2 = S) (hq1 : 0 ≤ q1)
    (hS1 : q1 ^ 2 = S1) (hs : |S1 - S| ≤ S / 2 ^ 51) (hR : |R - q1| ≤ 1 / 2 ^ 53 * |q1| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |R - q| ≤ q / 2 ^ 50 ∧ |S1 - R ^ 2| ≤ 3 * S / 2 ^ 52 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have k1 : |q1 - q| ≤ q / 2 ^ 51 := by
    have e : |S1 - S| = |q1 - q| * (q1 + q) := by
      rw [← hS, ← hS1, show q1 ^ 2 - q ^ 2 = (q1 - q) * (q1 + q) by ring, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ q1 + q by linarith only [hq1, hq0])]
    rw [e, ← hS] at hs
    have h2 : |q1 - q| * q ≤ q / 2 ^ 51 * q := by
      have := mul_le_mul_of_nonneg_left (show q ≤ q1 + q by linarith only [hq1])
        (abs_nonneg (q1 - q))
      nlinarith only [this, hs]
    exact le_of_mul_le_mul_right h2 hq0
  rw [abs_of_nonneg hq1] at hR
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hEq : E ≤ q / 2 ^ 900 := by linarith only [hE, hq]
  have k2 : |R - q1| ≤ q / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [r1, r2, a1, a2, hEq, hq0]
  refine ⟨by rw [abs_le]; constructor <;> linarith only [r1, r2, a1, a2, hEq, hq0], ?_⟩
  have e : S1 - R ^ 2 = (q1 - R) * (q1 + R) := by rw [← hS1]; ring
  rw [e, abs_mul, abs_sub_comm,
    abs_of_nonneg (show (0 : ℝ) ≤ q1 + R by linarith only [r1, a1, hq0, hq1, hEq])]
  have h3 : q1 + R ≤ 3 * q := by linarith only [r2, a2, hEq, hq0]
  have := mul_le_mul k2 h3 (by linarith only [r1, a1, hq0, hq1, hEq]) (by positivity)
  rw [← hS]; linarith only [this]

/-- **The correction** `rl` against `(q² - R²)/(2R)`. -/
theorem acosh_rl {S S1 S2 Q q R e n E2 rl E : ℝ} (hq : 1 / 2 ^ 26 ≤ q) (hS : q ^ 2 = S)
    (hsum : S1 + (S2 + Q) = S) (hs : |S1 - S| ≤ S / 2 ^ 51) (hR : |R - q| ≤ q / 2 ^ 50)
    (h13 : |S1 - R ^ 2| ≤ 3 * S / 2 ^ 52)
    (he : |e - (S1 - R ^ 2)| ≤ 1 / 2 ^ 53 * |S1 - R ^ 2| + E)
    (hn : |n - (S2 + Q)| ≤ 1 / 2 ^ 53 * |S2 + Q| + E)
    (hE2 : |E2 - (e + n)| ≤ 1 / 2 ^ 53 * |e + n| + E)
    (hrl : |rl - E2 / (R + R)| ≤ 1 / 2 ^ 53 * |E2 / (R + R)| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |rl - (q ^ 2 - R ^ 2) / (2 * R)| ≤ q / 2 ^ 100 ∧ |rl| ≤ 6 * q / 2 ^ 52 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hS52 : 1 / 2 ^ 52 ≤ S := by
    rw [← hS]; have := pow_le_pow_left₀ (by norm_num) hq 2
    rw [div_pow, ← pow_mul] at this; norm_num at this ⊢; exact this
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have h2R : q ≤ 2 * R := by linarith only [r1, hq0]
  have hSQ : |S2 + Q| ≤ 2 * S / 2 ^ 52 := by
    rw [show S2 + Q = -(S1 - S) by linarith only [hsum], abs_neg]; linarith only [hs]
  set D := q ^ 2 - R ^ 2 with hDd
  have eD : D = (S1 - R ^ 2) + (S2 + Q) := by rw [hDd, hS]; linarith only [hsum]
  have bD : |D| ≤ 5 * S / 2 ^ 52 := by
    rw [eD]; have := abs_add_le (S1 - R ^ 2) (S2 + Q); linarith only [this, h13, hSQ]
  have b1 : |e + n - D| ≤ 5 * S / 2 ^ 105 + 2 * E := by
    rw [eD, show e + n - (S1 - R ^ 2 + (S2 + Q)) = (e - (S1 - R ^ 2)) + (n - (S2 + Q)) by ring]
    have := abs_add_le (e - (S1 - R ^ 2)) (n - (S2 + Q))
    linarith only [this, he, hn, h13, hSQ]
  have bEn : |e + n| ≤ 6 * S / 2 ^ 52 := by
    have := abs_add_le D (e + n - D); rw [add_sub_cancel] at this
    linarith only [this, bD, b1, hE, hS52]
  have b2 : |E2 - D| ≤ 11 * S / 2 ^ 105 + 3 * E := by
    have := abs_add_le (E2 - (e + n)) (e + n - D); rw [sub_add_sub_cancel] at this
    linarith only [this, hE2, b1, bEn]
  have bE2 : |E2| ≤ 6 * S / 2 ^ 52 := by
    have := abs_add_le D (E2 - D); rw [add_sub_cancel] at this
    linarith only [this, bD, b2, hE, hS52]
  rw [show R + R = 2 * R by ring] at hrl
  have d1 : |E2 / (2 * R)| ≤ 6 / 2 ^ 52 * q :=
    div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bE2])
  have d2 : |(E2 - D) / (2 * R)| ≤ 12 / 2 ^ 105 * q := by
    refine div_2R hq0 h2R (by norm_num) ?_
    rw [hS]; linarith only [b2, hE, hS52]
  have d3 : |D / (2 * R)| ≤ 5 / 2 ^ 52 * q :=
    div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bD])
  have k : |rl - D / (2 * R)| ≤ q / 2 ^ 100 := by
    rw [show rl - D / (2 * R) = (rl - E2 / (2 * R)) + (E2 - D) / (2 * R) by ring]
    have := abs_add_le (rl - E2 / (2 * R)) ((E2 - D) / (2 * R))
    linarith only [this, hrl, d1, d2, hE, hq]
  refine ⟨k, ?_⟩
  have := abs_add_le (D / (2 * R)) (rl - D / (2 * R)); rw [add_sub_cancel] at this
  linarith only [this, k, d3, hq0]

/-- **The sum** `th + tl` against `x + q`. -/
theorem acosh_t64 {a q R rl th tl0 tl E : ℝ} (ha : 1 ≤ a) (hq : 0 ≤ q) (hR : |R - q| ≤ q / 2 ^ 50)
    (hnew : |R + rl - q| ≤ q / 2 ^ 99) (hrl : |rl| ≤ 6 * q / 2 ^ 52)
    (hth : th + tl0 = a + R) (hth' : |th - (a + R)| ≤ 1 / 2 ^ 53 * |a + R| + E)
    (htl : |tl - (tl0 + rl)| ≤ 1 / 2 ^ 53 * |tl0 + rl| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |th + tl - (a + q)| ≤ (a + q) / 2 ^ 98 ∧ |tl| ≤ th / 2 ^ 48 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hRa : 0 ≤ a + R := by linarith only [r1, hq, ha]
  rw [abs_of_nonneg hRa] at hth'
  have bt0 : |tl0| ≤ (a + R) / 2 ^ 53 + E := by
    rw [show tl0 = -(th - (a + R)) by linarith only [hth], abs_neg]; linarith only [hth']
  have b1 : |tl0 + rl| ≤ (a + R) / 2 ^ 53 + E + 6 * q / 2 ^ 52 := by
    have := abs_add_le tl0 rl; linarith only [this, bt0, hrl]
  have e : th + tl - (a + q) = (tl - (tl0 + rl)) + (R + rl - q) := by linarith only [hth]
  obtain ⟨t1, t2⟩ := abs_le.1 hth'
  refine ⟨?_, ?_⟩
  · rw [e]
    have := abs_add_le (tl - (tl0 + rl)) (R + rl - q)
    linarith only [this, htl, b1, hnew, r2, ha, hq, hE]
  · have := abs_add_le (tl0 + rl) (tl - (tl0 + rl)); rw [add_sub_cancel] at this
    linarith only [this, b1, htl, t1, r1, r2, ha, hq, hE]

end Mathri.Asinh
