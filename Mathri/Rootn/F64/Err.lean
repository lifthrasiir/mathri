/-
The errors of the binary64 `rootn`'s core on reals (`Mathri.Rootn.rt_real`), for `rt_t` in
`Mathri.Rootn.F64.Core`: the quotient `th = hn/nh`, the remainder `Z = (hn - th·nh) + (ln - th·nl)`
and `tl = Z/nh`, against `L/n`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Rootn

set_option exponentiation.threshold 2000

/-! ## The errors, on reals -/

/-- `|t·nh - hn| ≤ u·|hn| + η'·|nh|` for `t` within `u·|hn/nh| + η'` of `hn/nh`. -/
theorem rt_q {hn nh Th e : ℝ} (hnh : nh ≠ 0) (h : |Th - hn / nh| ≤ 1 / 9007199254740992 * |hn / nh| + e) :
    |Th * nh - hn| ≤ 1 / 9007199254740992 * |hn| + e * |nh| := by
  have e1 : Th * nh - hn = (Th - hn / nh) * nh := by field_simp
  have ha : 0 < |nh| := abs_pos.2 hnh
  rw [e1, abs_mul]
  have := mul_le_mul_of_nonneg_right h ha.le
  have e2 : (1 / 9007199254740992 * |hn / nh| + e) * |nh| = 1 / 9007199254740992 * |hn| + e * |nh| := by
    rw [abs_div]; field_simp
  linarith only [this, e2]

/-- `|t·nl| ≤ |nh|/2^84` for `|t·nh| ≤ 1102` and `nl = 0` or `|nh| ≥ 2^53`. -/
private theorem rt_tnl {Th nh nl : ℝ} (hb : |Th * nh| ≤ 1102) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|)
    (hz : nl = 0 ∨ 2 ^ 53 ≤ |nh|) : |Th * nl| ≤ |nh| / 2 ^ 84 ∧ |Th| * 2 ^ 53 ≤ 1102 ∨ nl = 0 := by
  rcases hz with h | h
  · exact Or.inr h
  · left
    have hn0 : 0 < |nh| := lt_of_lt_of_le (by norm_num) h
    have hT : |Th| * |nh| ≤ 1102 := by rwa [← abs_mul]
    have hT2 : |Th| * 2 ^ 53 ≤ 1102 :=
      le_trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)) hT
    refine ⟨?_, hT2⟩
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hrel (abs_nonneg Th)
    have h2 : |Th| * (1 / 2 ^ 43 * |nh|) ≤ |nh| / 2 ^ 84 := by
      have : |Th| ≤ 1102 / 2 ^ 53 := by
        rw [le_div_iff₀ (by norm_num)]; exact hT2
      have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 43 * |nh| by positivity)
      linarith only [h3, hn0]
    linarith only [h1, h2]

/-- `|a/b| ≤ 2·|a|` for `|b| ≥ 1/2`. -/
theorem div_half {a b : ℝ} (hb : 1 / 2 ≤ |b|) : |a / b| ≤ 2 * |a| := by
  rw [abs_div, div_le_iff₀ (by linarith only [hb])]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * |a|)
  linarith only [this]

/-- `|(a + b·|nh|)/nh| ≤ 2a + b`. -/
private theorem div_lin {s nh A B : ℝ} (hA : 0 ≤ A) (hb : 1 / 2 ≤ |nh|) (h : |s| ≤ A + B * |nh|) :
    |s / nh| ≤ 2 * A + B := by
  have hn0 : 0 < |nh| := by linarith only [hb]
  rw [abs_div, div_le_iff₀ hn0]
  have : A ≤ 2 * A * |nh| := by nlinarith only [hb, hA]
  nlinarith only [h, this]

/-- `th + Z/nh - H/n = (nl/nh)·(H/n - th)`. -/
private theorem rt_alg {hn ln Th nh nl : ℝ} (hnh : nh ≠ 0) (hN : nh + nl ≠ 0) :
    Th + (hn - Th * nh + (ln - Th * nl)) / nh - (hn + ln) / (nh + nl) =
      nl / nh * ((hn + ln) / (nh + nl) - Th) := by
  field_simp
  ring

/-- The last term, below `2^-83`. -/
private theorem rt_last {H Th nh nl : ℝ} (hHb : |H| ≤ 1100) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|)
    (hc : |Th * nl| ≤ |nh| / 2 ^ 84 ∧ |Th| * 2 ^ 53 ≤ 1102 ∨ nl = 0) (hz : nl = 0 ∨ 2 ^ 53 ≤ |nh|) :
    |nl / nh * (H / (nh + nl) - Th)| ≤ 1 / 2 ^ 83 := by
  rcases hz with h | h
  · rw [h, zero_div, zero_mul, abs_zero]; positivity
  rcases hc with ⟨-, hT⟩ | h0
  · have hn0 : 0 < |nh| := lt_of_lt_of_le (by norm_num) h
    have h1 : |nl / nh| ≤ 1 / 2 ^ 43 := by
      rw [abs_div, div_le_iff₀ hn0]; exact hrel
    have hNl : 2 ^ 52 ≤ |nh + nl| := by
      have := abs_sub_abs_le_abs_sub nh (-nl)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith only [this, hrel, h]
    have h2 : |H / (nh + nl)| ≤ 1100 / 2 ^ 52 := by
      rw [abs_div, div_le_div_iff₀ (by linarith only [hNl]) (by norm_num)]
      nlinarith only [hHb, hNl, abs_nonneg H]
    have h3 : |Th| ≤ 1102 / 2 ^ 53 := by rw [le_div_iff₀ (by norm_num)]; exact hT
    have h4 : |H / (nh + nl) - Th| ≤ 1 / 2 ^ 40 := by
      have := abs_sub (H / (nh + nl)) Th
      linarith only [this, h2, h3]
    rw [abs_mul]
    calc |nl / nh| * |H / (nh + nl) - Th| ≤ 1 / 2 ^ 43 * (1 / 2 ^ 40) :=
          mul_le_mul h1 h4 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 83 := by norm_num
  · rw [h0, zero_div, zero_mul, abs_zero]; positivity

set_option maxHeartbeats 1000000 in
/-- **The exponent, on reals.** -/
theorem rt_real {hn ln Th P Ev D1 D2 M Sv S TL nh nl Lg : ℝ}
    (hK : |hn + ln - Lg| ≤ 37 / 2 ^ 69 * |Lg|) (hHb : |hn + ln| ≤ 1100) (hhn : |hn| ≤ 1101)
    (hln : |ln| ≤ 1 / 9007199254740992 * |hn + ln| + 1 / 2 ^ 200)
    (hnh1 : 1 / 2 ≤ |nh|) (hnh : |nh| ≤ 2 ^ 63) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|)
    (hz : nl = 0 ∨ 2 ^ 53 ≤ |nh|) (hN : nh + nl ≠ 0)
    (eTh : |Th - hn / nh| ≤ 1 / 9007199254740992 * |hn / nh| + 1 / 2 ^ 200)
    (eP : |P - Th * nh| ≤ 1 / 9007199254740992 * |Th * nh| + 1 / 2 ^ 200)
    (eE : |Ev - (Th * nh - P)| ≤ 1 / 2 ^ 94)
    (eD1 : |D1 - (hn - P)| ≤ 1 / 9007199254740992 * |hn - P| + 1 / 2 ^ 200)
    (eD2 : |D2 - (D1 - Ev)| ≤ 1 / 9007199254740992 * |D1 - Ev| + 1 / 2 ^ 200)
    (eM : |M - Th * nl| ≤ 1 / 9007199254740992 * |Th * nl| + 1 / 2 ^ 200)
    (eSv : |Sv - (ln - M)| ≤ 1 / 9007199254740992 * |ln - M| + 1 / 2 ^ 200)
    (eS : |S - (D2 + Sv)| ≤ 1 / 9007199254740992 * |D2 + Sv| + 1 / 2 ^ 200)
    (eTL : |TL - S / nh| ≤ 1 / 9007199254740992 * |S / nh| + 1 / 2 ^ 200) :
    |TL| ≤ 4500 / 2 ^ 53 ∧ |Th + TL - Lg / (nh + nl)| ≤ 37 / 2 ^ 69 * |Lg / (nh + nl)| + 1 / 2 ^ 78 := by
  have hnh0 : nh ≠ 0 := fun h => by rw [h, abs_zero] at hnh1; norm_num at hnh1
  -- `th·nh` near `hn`
  have hq := rt_q hnh0 eTh
  have hη : 1 / 2 ^ 200 * |nh| ≤ 1 / 2 ^ 137 := by
    have := mul_le_mul_of_nonneg_left hnh (show (0 : ℝ) ≤ 1 / 2 ^ 200 by norm_num); linarith only [this]
  have hTn : |Th * nh| ≤ 1102 := by
    have := abs_sub_abs_le_abs_sub (Th * nh) hn; linarith only [this, hq, hhn, hη, abs_nonneg hn]
  have hc := rt_tnl hTn hrel hz
  have hTl : |Th * nl| ≤ |nh| / 2 ^ 84 := by
    rcases hc with ⟨h, -⟩ | h
    · exact h
    · rw [h, mul_zero, abs_zero]; positivity
  -- the remainder `hn - th·nh`, as `D2`
  have bP : |hn - P| ≤ 1 / 2 ^ 41 := by
    have := abs_sub_le hn (Th * nh) P
    rw [abs_sub_comm (Th * nh) P] at this
    rw [abs_sub_comm hn (Th * nh)] at this
    linarith only [this, hq, eP, hTn, hhn, hη, abs_nonneg hn]
  have bE : |Ev| ≤ 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub Ev (Th * nh - P)
    have h2 : |Th * nh - P| ≤ 1 / 9007199254740992 * 1102 + 1 / 2 ^ 200 := by
      rw [abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hTn (show (0 : ℝ) ≤ 1 / 9007199254740992 by norm_num)
      linarith only [eP, this]
    linarith only [this, eE, h2]
  have bD1 : |D1| ≤ 1 / 2 ^ 41 + 1 / 2 ^ 90 := by
    have := abs_sub_abs_le_abs_sub D1 (hn - P); linarith only [this, eD1, bP]
  have bD1E : |D1 - Ev| ≤ 1 / 2 ^ 40 := by
    have := abs_sub D1 Ev; linarith only [this, bD1, bE]
  have eD : |D2 - (hn - Th * nh)| ≤ 1 / 2 ^ 91 := by
    have e : D2 - (hn - Th * nh) = (D2 - (D1 - Ev)) + (D1 - (hn - P)) - (Ev - (Th * nh - P)) := by ring
    rw [e]
    have h1 := abs_sub ((D2 - (D1 - Ev)) + (D1 - (hn - P))) (Ev - (Th * nh - P))
    have h2 := abs_add_le (D2 - (D1 - Ev)) (D1 - (hn - P))
    linarith only [h1, h2, eD2, eD1, eE, bD1E, bP]
  -- the low part `ln - th·nl`, as `Sv`
  have bln : |ln| ≤ 1100 / 9007199254740992 + 1 / 2 ^ 200 := by linarith only [hln, hHb]
  have bM : |M - Th * nl| ≤ |nh| / 2 ^ 137 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hTl (show (0 : ℝ) ≤ 1 / 9007199254740992 by norm_num)
    linarith only [eM, this]
  have blM : |ln - M| ≤ 1 / 2 ^ 42 + |nh| / 2 ^ 83 := by
    have e : ln - M = ln - Th * nl - (M - Th * nl) := by ring
    rw [e]
    have h1 := abs_sub (ln - Th * nl) (M - Th * nl)
    have h2 := abs_sub ln (Th * nl)
    linarith only [h1, h2, bln, hTl, bM, abs_nonneg nh]
  have eL : |Sv - (ln - Th * nl)| ≤ 1 / 2 ^ 94 + |nh| / 2 ^ 130 := by
    have e : Sv - (ln - Th * nl) = (Sv - (ln - M)) - (M - Th * nl) := by ring
    rw [e]
    have h1 := abs_sub (Sv - (ln - M)) (M - Th * nl)
    linarith only [h1, eSv, blM, bM, abs_nonneg nh]
  -- `S` near `Z`
  set Z := hn - Th * nh + (ln - Th * nl) with hZ
  have bR : |hn - Th * nh| ≤ 1101 / 9007199254740992 + 1 / 2 ^ 137 := by
    rw [abs_sub_comm]; linarith only [hq, hhn, hη]
  have bZ : |Z| ≤ 2202 / 9007199254740992 + 1 / 2 ^ 84 * |nh| := by
    have h1 := abs_add_le (hn - Th * nh) (ln - Th * nl)
    have h2 := abs_sub ln (Th * nl)
    linarith only [h1, h2, bR, bln, hTl]
  have eSZ : |S - Z| ≤ 1 / 2 ^ 90 + 1 / 2 ^ 128 * |nh| := by
    have e : S - Z = (S - (D2 + Sv)) + (D2 - (hn - Th * nh)) + (Sv - (ln - Th * nl)) := by
      rw [hZ]; ring
    have bDS : |D2 + Sv| ≤ 1 / 2 ^ 40 + |nh| / 2 ^ 83 := by
      have e2 : D2 + Sv = Z + (D2 - (hn - Th * nh)) + (Sv - (ln - Th * nl)) := by rw [hZ]; ring
      rw [e2]
      have h1 := abs_add_le (Z + (D2 - (hn - Th * nh))) (Sv - (ln - Th * nl))
      have h2 := abs_add_le Z (D2 - (hn - Th * nh))
      linarith only [h1, h2, bZ, eD, eL, abs_nonneg nh]
    rw [e]
    have h1 := abs_add_le ((S - (D2 + Sv)) + (D2 - (hn - Th * nh))) (Sv - (ln - Th * nl))
    have h2 := abs_add_le (S - (D2 + Sv)) (D2 - (hn - Th * nh))
    linarith only [h1, h2, eS, bDS, eD, eL, abs_nonneg nh]
  -- `tl` near `Z/nh`
  have bS : |S| ≤ 1 / 2 ^ 41 + 1 / 2 ^ 83 * |nh| := by
    have := abs_sub_abs_le_abs_sub S Z; linarith only [this, bZ, eSZ, abs_nonneg nh]
  have bSn := div_lin (by norm_num) hnh1 bS
  have eSn : |S / nh - Z / nh| ≤ 2 * (1 / 2 ^ 90) + 1 / 2 ^ 128 := by
    rw [← sub_div]; exact div_lin (by norm_num) hnh1 eSZ
  have eT : |TL - Z / nh| ≤ 1 / 2 ^ 88 := by
    have e : TL - Z / nh = (TL - S / nh) + (S / nh - Z / nh) := by ring
    rw [e]
    have h1 := abs_add_le (TL - S / nh) (S / nh - Z / nh)
    linarith only [h1, eTL, bSn, eSn]
  have bZn : |Z / nh| ≤ 4404 / 9007199254740992 + 1 / 2 ^ 84 :=
    (div_lin (by norm_num) hnh1 bZ).trans (by norm_num)
  refine ⟨?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub TL (Z / nh); linarith only [this, eT, bZn]
  -- `th + Z/nh` near `H/n`, and `H/n` near `L/n`
  have hlast := rt_last hHb hrel hc hz
  rw [← rt_alg (hn := hn) (ln := ln) hnh0 hN] at hlast
  have hHL : |(hn + ln) / (nh + nl) - Lg / (nh + nl)| ≤ 37 / 2 ^ 69 * |Lg / (nh + nl)| := by
    rw [← sub_div, abs_div, abs_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hK (abs_nonneg _)
  have e : Th + TL - Lg / (nh + nl) = (TL - Z / nh) + (Th + Z / nh - (hn + ln) / (nh + nl)) +
      ((hn + ln) / (nh + nl) - Lg / (nh + nl)) := by ring
  rw [e]
  have h1 := abs_add_le ((TL - Z / nh) + (Th + Z / nh - (hn + ln) / (nh + nl)))
    ((hn + ln) / (nh + nl) - Lg / (nh + nl))
  have h2 := abs_add_le (TL - Z / nh) (Th + Z / nh - (hn + ln) / (nh + nl))
  linarith only [h1, h2, eT, hlast, hHL]

/-! ## The exponent, on the program's numbers -/

/-- A value within `u·|r| + 2^-200` of `r` is at most `2|r| + 1`. -/
theorem crude {v r B : ℝ} (h : |v - r| ≤ 1 / 9007199254740992 * |r| + 1 / 2 ^ 200)
    (hb : |r| ≤ B) : |v| ≤ 2 * B + 1 := by
  have := abs_sub_abs_le_abs_sub v r
  have h0 : 0 ≤ |r| := abs_nonneg r
  linarith only [this, h, hb, h0]

end Mathri.Rootn
