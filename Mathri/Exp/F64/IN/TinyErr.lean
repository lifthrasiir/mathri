/-
The real bounds of the tiny path of the binary64 `exp_in` (`Mathri.Exp.F64.IN.Tiny`), for
`2^-56 ≤ |x| < 2^-38`:

    c = RN(1 + x),  D = 1 + x - c                     exact (Fast2Sum)
    p = RN(x²),  pl = x² - p                          exact (FMA or Dekker's square)
    m ≈ x³/6 + x⁴/24 = x·RN(p·RN(C3 + RN(x·C4)))      within 2^-164 (`tiny_m_err`)
    t = RN(RN(pl/2) + m),  a = RN(D + p/2),  e = RN(a + t)

With `g = e^x - 1 - x - x²/2`, `V = e^x - c = (D + p/2) + pl/2 + g`, and `t` is within `2^-163` of
`pl/2 + g` (`tiny_t_err`). Either `a = D + p/2` (Sterbenz, when `-D` and `p/2` are within a factor
of two), or `|D + p/2| ≥ p/4`, far above every error; either way `a + t` lies within `|V|/2` of `V`
once `|V| > 2^-161` (`tiny_sign`).
-/
module

public import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

private theorem pow3_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2 ^ 38) : s ^ 3 ≤ 1 / 2 ^ 114 := by
  calc s ^ 3 ≤ (1 / 2 ^ 38) ^ 3 := pow_le_pow_left₀ hs0 hs 3
    _ = 1 / 2 ^ 114 := by norm_num

/-- **The error of `m`**: `x·RN(p·RN(C3 + RN(x·C4)))`, rounded, against `x³/6 + x⁴/24`. -/
theorem tiny_m_err {x P pl y u w m C3 C4 η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2 ^ 200)
    (hs : |x| ≤ 1 / 2 ^ 38) (hP : P = x ^ 2 - pl) (hpl : |pl| ≤ x ^ 2 / 2 ^ 52)
    (hC3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 56) (hC4 : |C4 - 1 / 24| ≤ 1 / 2 ^ 58)
    (hy : |y - x * C4| ≤ |x * C4| / 2 ^ 53 + η) (hu : |u - (C3 + y)| ≤ |C3 + y| / 2 ^ 53 + η)
    (hw : |w - P * u| ≤ |P * u| / 2 ^ 53 + η) (hm : |m - x * w| ≤ |x * w| / 2 ^ 53 + η) :
    |m - (x ^ 3 / 6 + x ^ 4 / 24)| ≤ 1 / 2 ^ 164 := by
  set s := |x| with hsd
  have hs0 : 0 ≤ s := abs_nonneg x
  have hx2 : x ^ 2 = s ^ 2 := (sq_abs x).symm
  have hs3 := pow3_le hs0 hs
  -- `y` and `u`
  have hC4a : |C4| ≤ 1 / 20 := by
    have := abs_le.1 hC4; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hxC4 : |x * C4| ≤ 1 / 2 ^ 42 := by
    rw [abs_mul]
    calc |x| * |C4| ≤ 1 / 2 ^ 38 * (1 / 20) := mul_le_mul hs hC4a (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 42 := by norm_num
  have hy' : |y - x * C4| ≤ 1 / 2 ^ 94 := by linarith only [hy, hxC4, hη']
  have hya : |y| ≤ 1 / 2 ^ 41 := by
    have := abs_le.1 hy'; have := abs_le.1 hxC4; rw [abs_le]
    constructor <;> linarith only [this, abs_le.1 hy', abs_le.1 hxC4]
  have hC3y : |C3 + y| ≤ 17 / 100 := by
    have := abs_le.1 hC3; have := abs_le.1 hya; rw [abs_le]
    constructor <;> linarith only [abs_le.1 hC3, abs_le.1 hya]
  have hu' : |u - (C3 + y)| ≤ 17 / 100 / 2 ^ 53 + η := by linarith only [hu, hC3y]
  have hxd : |x * (C4 - 1 / 24)| ≤ 1 / 2 ^ 96 := by
    rw [abs_mul]
    calc |x| * |C4 - 1 / 24| ≤ 1 / 2 ^ 38 * (1 / 2 ^ 58) := mul_le_mul hs hC4 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 96 := by norm_num
  set du := u - (1 / 6 + x / 24) with hdu
  have hdu' : du = (u - (C3 + y)) + (C3 - 1 / 6) + (y - x * C4) + x * (C4 - 1 / 24) := by
    rw [hdu]; ring
  have hdub : |du| ≤ 1 / 2 ^ 54 := by
    have a1 := abs_le.1 hu'; have a2 := abs_le.1 hC3; have a3 := abs_le.1 hy'
    have a4 := abs_le.1 hxd
    rw [hdu', abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hη']
  have hua : |u| ≤ 1 / 5 := by
    have a1 := abs_le.1 hu'; have a2 := abs_le.1 hC3y
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hη']
  -- `w` and `m`
  have hPa : |P| ≤ 2 * s ^ 2 := by
    have a1 := abs_le.1 hpl
    have : 0 ≤ s ^ 2 := sq_nonneg s
    rw [hP, abs_le, hx2]; rw [hx2] at a1
    constructor <;> linarith only [a1.1, a1.2, this]
  have hPu : |P * u| ≤ 2 / 5 * s ^ 2 := by
    rw [abs_mul]
    calc |P| * |u| ≤ 2 * s ^ 2 * (1 / 5) := mul_le_mul hPa hua (abs_nonneg _) (by positivity)
      _ = 2 / 5 * s ^ 2 := by ring
  have hw' : |w - P * u| ≤ 2 / 5 * s ^ 2 / 2 ^ 53 + η := by linarith only [hw, hPu]
  have hwa : |w| ≤ 1 / 2 * s ^ 2 + η := by
    have a1 := abs_le.1 hw'; have a2 := abs_le.1 hPu
    have : 0 ≤ s ^ 2 := sq_nonneg s
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, this]
  have hxw : |x * w| ≤ 1 / 2 * s ^ 3 + η := by
    rw [abs_mul]
    calc |x| * |w| ≤ s * (1 / 2 * s ^ 2 + η) := mul_le_mul_of_nonneg_left hwa hs0
      _ = 1 / 2 * s ^ 3 + s * η := by ring
      _ ≤ 1 / 2 * s ^ 3 + η := by
          have : s * η ≤ 1 * η := mul_le_mul_of_nonneg_right (hs.trans (by norm_num)) hη
          linarith only [this]
  -- `x·w` against the target
  have hid : x * w - (x ^ 3 / 6 + x ^ 4 / 24) = x ^ 3 * du - x * pl * u + x * (w - P * u) := by
    rw [hdu, hP]; ring
  have b1 : |x ^ 3 * du| ≤ s ^ 3 / 2 ^ 54 := by
    rw [abs_mul, abs_pow]
    calc s ^ 3 * |du| ≤ s ^ 3 * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hdub (pow_nonneg hs0 3)
      _ = s ^ 3 / 2 ^ 54 := by ring
  have b2 : |x * pl * u| ≤ s ^ 3 / 5 / 2 ^ 52 := by
    rw [abs_mul, abs_mul]
    rw [hx2] at hpl
    calc |x| * |pl| * |u| ≤ s * (s ^ 2 / 2 ^ 52) * (1 / 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpl hs0) hua (abs_nonneg _) (by positivity)
      _ = s ^ 3 / 5 / 2 ^ 52 := by ring
  have b3 : |x * (w - P * u)| ≤ 2 / 5 * s ^ 3 / 2 ^ 53 + η := by
    rw [abs_mul]
    calc |x| * |w - P * u| ≤ s * (2 / 5 * s ^ 2 / 2 ^ 53 + η) := mul_le_mul_of_nonneg_left hw' hs0
      _ = 2 / 5 * s ^ 3 / 2 ^ 53 + s * η := by ring
      _ ≤ 2 / 5 * s ^ 3 / 2 ^ 53 + η := by
          have : s * η ≤ 1 * η := mul_le_mul_of_nonneg_right (hs.trans (by norm_num)) hη
          linarith only [this]
  have htw : |x * w - (x ^ 3 / 6 + x ^ 4 / 24)| ≤ s ^ 3 / 2 ^ 54 + s ^ 3 / 5 / 2 ^ 52 +
      (2 / 5 * s ^ 3 / 2 ^ 53 + η) := by
    rw [hid]
    calc |x ^ 3 * du - x * pl * u + x * (w - P * u)|
        ≤ |x ^ 3 * du - x * pl * u| + |x * (w - P * u)| := abs_add_le _ _
      _ ≤ |x ^ 3 * du| + |x * pl * u| + |x * (w - P * u)| := by
          have := abs_sub (x ^ 3 * du) (x * pl * u); linarith only [this]
      _ ≤ _ := by linarith only [b1, b2, b3]
  have := abs_sub_le m (x * w) (x ^ 3 / 6 + x ^ 4 / 24)
  have hs3' : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  linarith only [this, hm, hxw, htw, hs3, hs3', hη']

/-- `e^x` by its Taylor polynomial of degree 4, for `|x| ≤ 1`. -/
theorem exp_taylor4 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have := Real.exp_bound hx (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  convert this using 2; ring

/-- **The error of `t`** against `pl/2 + g`, `g = e^x - 1 - x - x²/2`. -/
theorem tiny_t_err {x pl q m t η : ℝ} (hη' : η ≤ 1 / 2 ^ 200)
    (hs : |x| ≤ 1 / 2 ^ 38) (hpl : |pl| ≤ x ^ 2 / 2 ^ 52)
    (hm : |m - (x ^ 3 / 6 + x ^ 4 / 24)| ≤ 1 / 2 ^ 164)
    (hq : |q - pl / 2| ≤ |pl / 2| / 2 ^ 53 + η) (ht : |t - (q + m)| ≤ |q + m| / 2 ^ 53 + η) :
    |t - (pl / 2 + (Real.exp x - 1 - x - x ^ 2 / 2))| ≤ 1 / 2 ^ 163 := by
  set s := |x| with hsd
  have hs0 : 0 ≤ s := abs_nonneg x
  have hx2 : x ^ 2 = s ^ 2 := (sq_abs x).symm
  have hs3 := pow3_le hs0 hs
  have hs2 : s ^ 2 ≤ 1 / 2 ^ 76 := by
    calc s ^ 2 ≤ (1 / 2 ^ 38) ^ 2 := pow_le_pow_left₀ hs0 hs 2
      _ = 1 / 2 ^ 76 := by norm_num
  have hs4 : s ^ 4 ≤ s ^ 3 := by
    have : s ^ 4 = s * s ^ 3 := by ring
    rw [this]
    exact mul_le_of_le_one_left (pow_nonneg hs0 3) (hs.trans (by norm_num))
  have hs5 : s ^ 5 ≤ 1 / 2 ^ 190 := by
    calc s ^ 5 ≤ (1 / 2 ^ 38) ^ 5 := pow_le_pow_left₀ hs0 hs 5
      _ = 1 / 2 ^ 190 := by norm_num
  have hT := exp_taylor4 (hs.trans (by norm_num))
  rw [← hsd] at hT
  have hpl' : |pl| ≤ 1 / 2 ^ 128 := by
    rw [hx2] at hpl; linarith only [hpl, hs2]
  have hpl2 : |pl / 2| ≤ 1 / 2 ^ 129 := by rw [abs_div, abs_two]; linarith only [hpl']
  have hx3 : |x ^ 3 / 6 + x ^ 4 / 24| ≤ 1 / 2 ^ 116 := by
    have e1 : |x ^ 3 / 6| = s ^ 3 / 6 := by rw [abs_div, abs_pow, ← hsd]; norm_num
    have e2 : |x ^ 4 / 24| = s ^ 4 / 24 := by rw [abs_div, abs_pow, ← hsd]; norm_num
    have := abs_add_le (x ^ 3 / 6) (x ^ 4 / 24)
    linarith only [this, e1, e2, hs3, hs4]
  have hqm : |q + m| ≤ 1 / 2 ^ 115 := by
    have a1 := abs_le.1 hq; have a2 := abs_le.1 hm; have a3 := abs_le.1 hpl2; have a4 := abs_le.1 hx3
    rw [abs_le]; constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hη', hpl2]
  have hid : t - (pl / 2 + (Real.exp x - 1 - x - x ^ 2 / 2)) =
      (t - (q + m)) + (q - pl / 2) + (m - (x ^ 3 / 6 + x ^ 4 / 24)) -
        (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) := by ring
  rw [hid]
  have a1 := abs_le.1 ht; have a2 := abs_le.1 hq; have a3 := abs_le.1 hm; have a4 := abs_le.1 hT
  rw [abs_le]; constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hqm, hpl2, hη', hs5]

/-- `|g| ≤ x²·2^-38` for `|x| ≤ 2^-38`, `g = e^x - 1 - x - x²/2`. -/
theorem tiny_g_le {x : ℝ} (hs : |x| ≤ 1 / 2 ^ 38) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ x ^ 2 / 2 ^ 38 := by
  set s := |x| with hsd
  have hs0 : 0 ≤ s := abs_nonneg x
  have hx2 : x ^ 2 = s ^ 2 := (sq_abs x).symm
  have hT := exp_taylor4 (hs.trans (by norm_num))
  rw [← hsd] at hT
  have hs1 : s ≤ 1 := hs.trans (by norm_num)
  have h3 : s ^ 3 ≤ s ^ 2 * (1 / 2 ^ 38) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg s)
  have h4 : s ^ 4 ≤ s ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 3) hs1
  have h5 : s ^ 5 ≤ s ^ 4 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 4) hs1
  have e1 : |x ^ 3 / 6| = s ^ 3 / 6 := by rw [abs_div, abs_pow, ← hsd]; norm_num
  have e2 : |x ^ 4 / 24| = s ^ 4 / 24 := by rw [abs_div, abs_pow, ← hsd]; norm_num
  have hid : Real.exp x - 1 - x - x ^ 2 / 2 =
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) + x ^ 3 / 6 + x ^ 4 / 24 := by ring
  rw [hid]
  have a1 := abs_le.1 hT
  have a2 := abs_le.1 (le_of_eq e1); have a3 := abs_le.1 (le_of_eq e2)
  have : 0 ≤ s ^ 5 := pow_nonneg hs0 5
  rw [abs_le]; constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, h3, h4, h5, this, hx2]

set_option maxRecDepth 8000 in
/-- **The sign of `a + t` is that of `V`**: `a + t` lies within `|V|/2` of `V`. -/
theorem tiny_sign {x D P pl g a t V η : ℝ} (hη' : η ≤ 1 / 2 ^ 200)
    (hx2 : 1 / 2 ^ 112 ≤ x ^ 2) (hP1 : x ^ 2 / 2 ≤ P) (hpl : |pl| ≤ x ^ 2 / 2 ^ 52)
    (hg : |g| ≤ x ^ 2 / 2 ^ 38) (hV : V = D + P / 2 + pl / 2 + g) (hVb : 1 / 2 ^ 161 < |V|)
    (ht : |t - (pl / 2 + g)| ≤ 1 / 2 ^ 163)
    (ha : a = D + P / 2 ∨ (P / 4 ≤ |D + P / 2| ∧ |a - (D + P / 2)| ≤ |D + P / 2| / 2 ^ 53 + η)) :
    |a + t - V| ≤ |V| / 2 := by
  rcases ha with ha | ⟨hK, ha⟩
  · rw [show a + t - V = t - (pl / 2 + g) by rw [ha, hV]; ring]
    linarith only [ht, hVb]
  · have e1 : a + t - V = (a - (D + P / 2)) + (t - (pl / 2 + g)) := by rw [hV]; ring
    have e2 : D + P / 2 = V - (pl / 2 + g) := by rw [hV]; ring
    have hK' : |D + P / 2| ≤ |V| + (|pl| / 2 + |g|) := by
      rw [e2]
      have := abs_sub V (pl / 2 + g)
      have := abs_add_le (pl / 2) g
      rw [abs_div, abs_two] at this
      linarith only [this, abs_sub V (pl / 2 + g)]
    have := abs_add_le (a - (D + P / 2)) (t - (pl / 2 + g))
    rw [e1]
    linarith only [this, ha, ht, hK, hK', hP1, hx2, hpl, hg, hη']

end Mathri.Exp
