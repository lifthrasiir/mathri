/-
The errors of `a + √(1 + a²)` as a double-double (`Mathri.Asinh.F64.Red`), on real numbers, for
`2^-26 ≤ a ≤ 2^25`. With `S = 1 + a² = S1 + (S2 + Q)` (`P + Q = a²` and `S1 + S2 = 1 + P` exact),
`q = √S`, `q1 = √S1` and `R = RN(q1)`:

* `red_s`: `S1` is within `S/2^51` of `S`, and at least `a² + 1/4` (so `R ≥ a`);
* `red_r`: `R` is within `q/2^50` of `q`, and `|S1 - R²| ≤ 3·S/2^52`;
* `red_newton`: `R + (q² - R²)/(2R)` is within `q/2^100` of `q`;
* `red_rl`: `rl = RN(RN(RN(S1 - R²) + RN(S2 + Q))/(2R))` is within `q/2^100` of `(q² - R²)/(2R)`;
* `red_t`: with `th = RN(R + a)`, `tl0 = R + a - th` and `tl = RN(tl0 + rl)`, `th + tl` is within
  `(a + q)/2^98` of `a + q`, and `|tl| ≤ th/2^48`;
* `red_tight`, `red_tl`: `R` within `2.005·2^-53·q`, and so `|tl| ≤ 13/4·2^-53·th`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `S1 = RN(1 + RN(a²))` against `S = 1 + a²`. -/
theorem red_s {a P S1 E : ℝ} (ha1 : a ^ 2 ≤ 2 ^ 50) (hP : |P - a ^ 2| ≤ 1 / 2 ^ 53 * |a ^ 2| + E)
    (hS1 : |S1 - (1 + P)| ≤ 1 / 2 ^ 53 * |1 + P| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |S1 - (1 + a ^ 2)| ≤ (1 + a ^ 2) / 2 ^ 51 ∧ a ^ 2 + 1 / 4 ≤ S1 := by
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  rw [abs_of_nonneg ha0] at hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have h1P : 0 ≤ 1 + P := by linarith only [p1, ha0, hE]
  rw [abs_of_nonneg h1P] at hS1
  obtain ⟨s1, s2⟩ := abs_le.1 hS1
  refine ⟨?_, by linarith only [s1, p1, ha1, hE, ha0]⟩
  rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, ha0, hE]

/-- `R = RN(√S1)` against `q = √S`. -/
theorem red_r {S S1 q q1 R E : ℝ} (hq : 1 ≤ q) (hS : q ^ 2 = S) (hq1 : 0 ≤ q1) (hS1 : q1 ^ 2 = S1)
    (hs : |S1 - S| ≤ S / 2 ^ 51) (hR : |R - q1| ≤ 1 / 2 ^ 53 * |q1| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |R - q| ≤ q / 2 ^ 50 ∧ |S1 - R ^ 2| ≤ 3 * S / 2 ^ 52 := by
  have hq0 : 0 < q := by linarith only [hq]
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

/-- **The Newton step** of the square root. -/
theorem red_newton {q R : ℝ} (hq : 0 < q) (hR : |R - q| ≤ q / 2 ^ 50) :
    |R + (q ^ 2 - R ^ 2) / (2 * R) - q| ≤ q / 2 ^ 100 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hR0 : 0 < R := by linarith only [r1, hq]
  have e : R + (q ^ 2 - R ^ 2) / (2 * R) - q = (R - q) ^ 2 / (2 * R) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : (R - q) ^ 2 ≤ (q / 2 ^ 50) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have h2 : (q / 2 ^ 50) ^ 2 ≤ q / 2 ^ 100 * (2 * R) := by
    have : q ≤ 2 * R := by linarith only [r1, hq]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ q / 2 ^ 100)
    nlinarith only [this]
  linarith only [h1, h2]

/-- `|X/(2R)| ≤ K·q` for `|X| ≤ K·q²` and `q ≤ 2R`. -/
theorem div_2R {X K R q : ℝ} (hq : 0 < q) (hR : q ≤ 2 * R) (hK : 0 ≤ K) (hX : |X| ≤ K * q ^ 2) :
    |X / (2 * R)| ≤ K * q := by
  have hR0 : 0 < 2 * R := lt_of_lt_of_le hq hR
  rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  have := mul_le_mul_of_nonneg_left hR (mul_nonneg hK hq.le)
  nlinarith only [this, hX]

/-- **The correction** `rl` against `(q² - R²)/(2R)`. -/
theorem red_rl {S S1 S2 Q q R e n E2 rl E : ℝ} (hq : 1 ≤ q) (hS : q ^ 2 = S)
    (hsum : S1 + (S2 + Q) = S) (hs : |S1 - S| ≤ S / 2 ^ 51) (hR : |R - q| ≤ q / 2 ^ 50)
    (h13 : |S1 - R ^ 2| ≤ 3 * S / 2 ^ 52)
    (he : |e - (S1 - R ^ 2)| ≤ 1 / 2 ^ 53 * |S1 - R ^ 2| + E)
    (hn : |n - (S2 + Q)| ≤ 1 / 2 ^ 53 * |S2 + Q| + E)
    (hE2 : |E2 - (e + n)| ≤ 1 / 2 ^ 53 * |e + n| + E)
    (hrl : |rl - E2 / (R + R)| ≤ 1 / 2 ^ 53 * |E2 / (R + R)| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |rl - (q ^ 2 - R ^ 2) / (2 * R)| ≤ q / 2 ^ 100 ∧ |rl| ≤ 6 * q / 2 ^ 52 := by
  have hq0 : 0 < q := by linarith only [hq]
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hqS : q ≤ S := by rw [← hS]; nlinarith only [hq]
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have h2R : q ≤ 2 * R := by linarith only [r1, hq0]
  have hR1 : 1 / 2 ≤ R := by linarith only [r1, hq]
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
    linarith only [this, bD, b1, hE, hqS, hq]
  have b2 : |E2 - D| ≤ 11 * S / 2 ^ 105 + 3 * E := by
    have := abs_add_le (E2 - (e + n)) (e + n - D); rw [sub_add_sub_cancel] at this
    linarith only [this, hE2, b1, bEn]
  have bE2 : |E2| ≤ 6 * S / 2 ^ 52 := by
    have := abs_add_le D (E2 - D); rw [add_sub_cancel] at this
    linarith only [this, bD, b2, hE, hqS, hq]
  rw [show R + R = 2 * R by ring] at hrl
  have d1 : |E2 / (2 * R)| ≤ 6 / 2 ^ 52 * q :=
    div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bE2])
  have d2 : |(E2 - D) / (2 * R)| ≤ 12 / 2 ^ 105 * q := by
    refine div_2R hq0 h2R (by norm_num) ?_
    rw [hS]; linarith only [b2, hE, hqS, hq]
  have d3 : |D / (2 * R)| ≤ 5 / 2 ^ 52 * q :=
    div_2R hq0 h2R (by norm_num) (by rw [hS]; linarith only [bD])
  have k : |rl - D / (2 * R)| ≤ q / 2 ^ 100 := by
    rw [show rl - D / (2 * R) = (rl - E2 / (2 * R)) + (E2 - D) / (2 * R) by ring]
    have := abs_add_le (rl - E2 / (2 * R)) ((E2 - D) / (2 * R))
    linarith only [this, hrl, d1, d2, hE, hq]
  refine ⟨k, ?_⟩
  have := abs_add_le (D / (2 * R)) (rl - D / (2 * R)); rw [add_sub_cancel] at this
  linarith only [this, k, d3, hq0]

/-- **The sum** `th + tl` against `a + q`. -/
theorem red_t {a q R rl th tl0 tl E : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) (hR : |R - q| ≤ q / 2 ^ 50)
    (hnew : |R + rl - q| ≤ q / 2 ^ 99) (hrl : |rl| ≤ 6 * q / 2 ^ 52)
    (hth : th + tl0 = R + a) (hth' : |th - (R + a)| ≤ 1 / 2 ^ 53 * |R + a| + E)
    (htl : |tl - (tl0 + rl)| ≤ 1 / 2 ^ 53 * |tl0 + rl| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    |th + tl - (a + q)| ≤ (a + q) / 2 ^ 98 ∧ |tl| ≤ th / 2 ^ 48 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hRa : 0 ≤ R + a := by linarith only [r1, hq, ha]
  rw [abs_of_nonneg hRa] at hth'
  have bt0 : |tl0| ≤ (R + a) / 2 ^ 53 + E := by
    rw [show tl0 = -(th - (R + a)) by linarith only [hth], abs_neg]; linarith only [hth']
  have b1 : |tl0 + rl| ≤ (R + a) / 2 ^ 53 + E + 6 * q / 2 ^ 52 := by
    have := abs_add_le tl0 rl; linarith only [this, bt0, hrl]
  have e : th + tl - (a + q) = (tl - (tl0 + rl)) + (R + rl - q) := by linarith only [hth]
  obtain ⟨t1, t2⟩ := abs_le.1 hth'
  refine ⟨?_, ?_⟩
  · rw [e]
    have := abs_add_le (tl - (tl0 + rl)) (R + rl - q)
    linarith only [this, htl, b1, hnew, r2, ha, hq, hE]
  · have := abs_add_le (tl0 + rl) (tl - (tl0 + rl)); rw [add_sub_cancel] at this
    linarith only [this, b1, htl, t1, r1, r2, ha, hq, hE]

/-- **The square root, closely**: `R` is within `2.005·2^-53·q` of `q`. -/
theorem red_tight {S S1 q q1 R E : ℝ} (hq : 1 / 2 ^ 26 ≤ q) (hS : q ^ 2 = S) (hq1 : 0 ≤ q1) (hS1 : q1 ^ 2 = S1)
    (hs : |S1 - S| ≤ 2002 / 1000 * S / 2 ^ 53) (hR : |R - q1| ≤ 1 / 2 ^ 53 * |q1| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |R - q| ≤ 2005 / 1000 * q / 2 ^ 53 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have e : |q1 - q| * (q1 + q) ≤ 2002 / 1000 * q / 2 ^ 53 * q := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ q1 + q by linarith only [hq1, hq0]), ← abs_mul,
      show (q1 - q) * (q1 + q) = S1 - S by rw [← hS, ← hS1]; ring]
    exact hs.trans_eq (by rw [← hS]; ring)
  have k0 : |q1 - q| ≤ 2002 / 1000 * q / 2 ^ 53 := by
    have h := mul_le_mul_of_nonneg_left (show q ≤ q1 + q by linarith only [hq1]) (abs_nonneg (q1 - q))
    exact le_of_mul_le_mul_right (h.trans e) hq0
  have k1 : |q1 - q| ≤ 1002 / 1000 * q / 2 ^ 53 := by
    have h := mul_le_mul_of_nonneg_left (show 1999 / 1000 * q ≤ q1 + q by
      linarith only [(abs_le.1 k0).1, hq0]) (abs_nonneg (q1 - q))
    refine le_of_mul_le_mul_right ((h.trans e).trans ?_) (show 0 < 1999 / 1000 * q by linarith only [hq0])
    have := mul_pos hq0 hq0
    linarith only [this]
  rw [abs_of_nonneg hq1] at hR
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  rw [abs_le]; constructor <;> linarith only [r1, r2, a1, a2, hE, hq]

/-- **The tail of `a + q`** is at most `13/4` half units of the head. -/
theorem red_tl {a q R rl th tl0 tl E : ℝ} (ha : 0 ≤ a) (hq : 1 / 2 ^ 26 ≤ q)
    (hR : |R - q| ≤ 2005 / 1000 * q / 2 ^ 53) (hn : |R + rl - q| ≤ q / 2 ^ 99) (h0 : tl0 = R + a - th)
    (hth : |th - (R + a)| ≤ 1 / 2 ^ 53 * |R + a| + E) (htl : |tl - (tl0 + rl)| ≤ 1 / 2 ^ 53 * |tl0 + rl| + E)
    (hE : E ≤ 1 / 2 ^ 1000) : |tl| ≤ 13 / 4 / 2 ^ 53 * th := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  rw [abs_of_nonneg (by linarith only [r1, hq, ha] : (0 : ℝ) ≤ R + a)] at hth
  obtain ⟨t1, t2⟩ := abs_le.1 hth
  have b : |tl0 + rl| ≤ 301 / 100 * (a + q) / 2 ^ 53 := by
    rw [h0, abs_le]; constructor <;> linarith only [r1, r2, n1, n2, t1, t2, hE, hq, ha]
  have := abs_sub_abs_le_abs_sub tl (tl0 + rl)
  linarith only [this, htl, b, t1, r1, hE, hq, ha]

end Mathri.Asinh
