/-
The Taylor branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2T`), on real numbers:
for `qh = x ≤ 129/32768` and `ql = l`, `|l| ≤ 2^-50·x`,

    L = RN(l + RN(RN(x·m) - RN(S·l))),  m = RN(S·P),  S = RN(x²),  P ≈ -1/3 + s/5 - s²/7 + s³/9

and `x + L ≈ arctan(x + l)`: the series to `x^9` within `2^-79·x` (`a64_ser9`), `arctan(x + l)`
against `arctan x + l - x²·l` within `2^-80·x` (`a64_shift2`), and the error of each rounding
as `k2T_real` collects them.
-/
module

import Mathri.Atan.F64.CR.FastKerP
public import Mathri.Atan.F64.CoreT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of `arctan` to `q^9`, in Horner form in `s = q²`. -/
noncomputable def a64P9 (s : ℝ) : ℝ := -1 / 3 + s * (1 / 5 + s * (-1 / 7 + s * (1 / 9)))

/-- The series to `q^9` on `[0, 129/32768]`: within `2^-79·q`. -/
private theorem a64_ser9 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 129 / 32768) :
    |Real.arctan Q - (Q + Q * (Q * Q * a64P9 (Q * Q)))| ≤ Q / 2 ^ 79 := by
  have hQ1 : |Q| < 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have e := Mathri.Real.atan_series_err hQ1 5
  have hsum : ∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * Q ^ (2 * i + 1) / (2 * i + 1) =
      Q + Q * (Q * Q * a64P9 (Q * Q)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a64P9]; norm_num; ring
  rw [hsum, abs_of_nonneg h0] at e
  have hq2 : Q ^ 2 ≤ (129 / 32768) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have ht : Q * (Q ^ 2) ^ 5 / (1 - Q ^ 2) ≤
      Q * (((129 / 32768) ^ 2) ^ 5 / (1 - (129 / 32768) ^ 2)) := by
    rw [mul_div_assoc]
    gcongr
  have hn : ((129 / 32768 : ℝ) ^ 2) ^ 5 / (1 - (129 / 32768) ^ 2) ≤ 1 / 2 ^ 79 := by norm_num
  have := mul_le_mul_of_nonneg_left hn h0
  linarith only [e, ht, this]

/-- Adding `ℓ` to a small `Q`: `arctan(Q + ℓ) = arctan Q + ℓ - Q²·ℓ` within `2^-80·Q`. -/
private theorem a64_shift2 {Q l : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 129 / 32768) (hl : |l| ≤ Q / 2 ^ 50) :
    |Real.arctan (Q + l) - Real.arctan Q - (l - Q * Q * l)| ≤ Q / 2 ^ 80 := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hqQ : 0 ≤ (Q + l) * Q := by
    have : 0 ≤ Q + l := by linarith only [h0, hl1]
    positivity
  have hD : 1 ≤ 1 + (Q + l) * Q := by linarith only [hqQ]
  have hD0 : (0 : ℝ) < 1 + (Q + l) * Q := by linarith only [hD]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q + l) (t := Q) (by linarith only [hqQ])
  rw [show Q + l - Q = l by ring] at hsub
  set x := l / (1 + (Q + l) * Q) with hx
  have hla : |l| ≤ 1 / 2 ^ 57 := hl.trans (by linarith only [h1])
  have hQ4 : Q ^ 4 ≤ (129 / 32768) ^ 4 := pow_le_pow_left₀ h0.le h1 4
  have hQ3 : Q ^ 3 ≤ 1 := by
    have := pow_le_pow_left₀ h0.le h1 3; linarith only [this]
  have hQl : |Q ^ 3 * l| ≤ 1 / 2 ^ 57 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul hQ3 hla (abs_nonneg _) (by norm_num); linarith only [this]
  have hQl' : |Q * l| ≤ 1 / 2 ^ 57 := by
    rw [abs_mul, abs_of_pos h0]
    have := mul_le_mul (show Q ≤ 1 by linarith only [h1]) hla (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hK : |Q ^ 4 + Q ^ 3 * l - Q * l| ≤ 1 / 2 ^ 31 := by
    have e1 := abs_sub (Q ^ 4 + Q ^ 3 * l) (Q * l)
    have e2 := abs_add_le (Q ^ 4) (Q ^ 3 * l)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q ^ 4)] at e2
    have : ((129 : ℝ) / 32768) ^ 4 + 2 / 2 ^ 57 ≤ 1 / 2 ^ 31 := by norm_num
    linarith only [e1, e2, hQ4, hQl, hQl', this]
  have hxl : |x - (l - Q * Q * l)| ≤ Q / 2 ^ 50 * (1 / 2 ^ 31) := by
    have e : x - (l - Q * Q * l) = l * (Q ^ 4 + Q ^ 3 * l - Q * l) / (1 + (Q + l) * Q) := by
      rw [hx, eq_div_iff hD0.ne', sub_mul, div_mul_cancel₀ _ hD0.ne']; ring
    rw [e, abs_div, abs_mul, abs_of_pos hD0]
    refine (div_le_self (by positivity) hD).trans ?_
    exact mul_le_mul hl hK (abs_nonneg _) (by positivity)
  have hxa : |x| ≤ |l| := by
    rw [hx, abs_div, abs_of_pos hD0]; exact div_le_self (abs_nonneg _) hD
  have hx1 : |x| < 1 := by linarith only [hxa, hla]
  have es := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at es
  have hx2 : x ^ 2 ≤ 1 / 2 ^ 100 := by
    rw [← sq_abs]; calc |x| ^ 2 ≤ (1 / 2 ^ 57) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hxa.trans hla) 2
      _ ≤ 1 / 2 ^ 100 := by norm_num
  have htail : |x| * x ^ 2 / (1 - x ^ 2) ≤ |x| / 2 ^ 99 := by
    rw [div_le_div_iff₀ (by linarith only [hx2]) (by norm_num)]
    have h4 : |x| * x ^ 2 ≤ |x| * (1 / 2 ^ 100) := mul_le_mul_of_nonneg_left hx2 (abs_nonneg x)
    have h5 : |x| * x ^ 2 * 2 ^ 99 ≤ |x| * (1 / 2) := by linarith only [h4]
    have h6 : |x| * (1 / 2) ≤ |x| * (1 - x ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx2]) (abs_nonneg x)
    linarith only [h5, h6]
  rw [hsub]
  have e : Real.arctan x - (l - Q * Q * l) = (Real.arctan x - x) + (x - (l - Q * Q * l)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [es, htail, hxa, hl, hxl, h0]

/-- `arctan(x + l) ≥ 0.9999·x` for `x ≤ 129/32768`, `|l| ≤ 2^-50·x`. -/
theorem a64_atan_lb2 {x l : ℝ} (h0 : 0 < x) (h1 : x ≤ 129 / 32768) (hl : |l| ≤ x / 2 ^ 50) :
    9999 / 10000 * x ≤ Real.arctan (x + l) := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hq0 : 0 ≤ x + l := by linarith only [h0, hl1]
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0)
  rw [le_div_iff₀ (by positivity)]
  have hq1 : x + l ≤ 1 / 250 := by linarith only [h1, hl2, h0]
  have h2 : (x + l) ^ 2 ≤ 1 / 62500 := by
    have := mul_le_mul hq1 hq1 hq0 (by norm_num); rw [← sq] at this; linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  nlinarith [h3, h0, hl1]

/-- The last Horner step `P = RN(c + RN(S·a))`, before the rounding of `P`: within
`2^-55 + 2^-67` of `-1/3 + s·α`, below `1/2`. -/
theorem a64_P9a {s S a α b c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64000) (hS : |S - s| ≤ 1 / 2 ^ 68)
    (ha : |a - α| ≤ 1 / 2 ^ 52) (hα : |α| ≤ 21 / 100) (eb : |b - S * a| ≤ u * |S * a| + η)
    (hc : |c - -1 / 3| ≤ 1 / 2 ^ 55) :
    |c + b - (-1 / 3 + s * α)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 67 ∧ |c + b| < 1 / 2 := by
  replace eb := weaken_η eb
  have hSa : |S| ≤ 1 / 64000 + 1 / 2 ^ 68 := by
    have := abs_le_of_sub hS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have haa : |a| ≤ 21 / 100 + 1 / 2 ^ 52 := by
    have := abs_le_of_sub ha; linarith only [this, hα]
  have hSa' : |S * a| ≤ (1 / 64000 + 1 / 2 ^ 68) * (21 / 100 + 1 / 2 ^ 52) := pm hSa haa
  have hd1 : |(S - s) * a| ≤ 1 / 2 ^ 68 * (21 / 100 + 1 / 2 ^ 52) := pm hS haa
  have hd2 : |s * (a - α)| ≤ 1 / 64000 * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 ha (abs_nonneg _) (by norm_num)
  have hsα : |s * α| ≤ 1 / 64000 * (21 / 100) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 hα (abs_nonneg _) (by norm_num)
  have e : c + b - (-1 / 3 + s * α) = (c - -1 / 3) + (b - S * a) + ((S - s) * a + s * (a - α)) := by
    ring
  have h4 := abs_add_le ((S - s) * a) (s * (a - α))
  have h5 := a64_add3 (c - -1 / 3) (b - S * a) ((S - s) * a + s * (a - α))
  have hb : |c + b - (-1 / 3 + s * α)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 67 := by
    rw [e]; linarith only [h4, h5, hc, eb, hSa', hd1, hd2]
  refine ⟨hb, ?_⟩
  have := abs_le_of_sub hb
  have h6 : |-1 / 3 + s * α| ≤ 1 / 3 + 1 / 64000 * (21 / 100) := by
    have h7 := abs_add_le (-1 / 3 : ℝ) (s * α)
    have h3 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    linarith only [h7, h3, hsα]
  linarith only [this, h6]

/-- **The error of the Taylor branch**, on real numbers, from the error of each step:
`x + L - arctan(x + l)` within `dL + dw + dy + x·dm + 0.33334·x·dS + x·s·(2^-54 + 2^-66)` and
`2^-77·x`. -/
theorem k2T_real {x l S P m y z w L dS dm dy dw dL : ℝ} (hx0 : 1 / 2 ^ 56 ≤ x)
    (hx1 : x ≤ 129 / 32768) (hl : |l| ≤ x / 2 ^ 50) (eS : |S - x * x| ≤ dS)
    (hdS : dS ≤ 1 / 2 ^ 68) (eP : |P - a64P9 (x * x)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 66)
    (hP : |P| ≤ 33334 / 100000) (em : |m - S * P| ≤ dm) (ey : |y - x * m| ≤ dy)
    (ez : |z - S * l| ≤ u * |S * l| + η) (ew : |w - (y - z)| ≤ dw) (eL : |L - (l + w)| ≤ dL) :
    |x + L - Real.arctan (x + l)| ≤ dL + dw + dy + x * dm + x * (dS * (33334 / 100000)) +
      x * (x * x * (1 / 2 ^ 54 + 1 / 2 ^ 66)) + x / 2 ^ 77 := by
  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  have hser := a64_ser9 hxp.le hx1
  have hsh := a64_shift2 hxp hx1 hl
  set s := x * x with hs
  have hs0 : 0 ≤ s := mul_self_nonneg x
  have hs1 : s ≤ 1 := by
    have := mul_le_mul hx1 hx1 hxp.le (by norm_num); rw [← hs] at this; linarith only [this]
  have hηx : η ≤ x / 2 ^ 1000 := by
    have := a64_η
    have : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 56 / 2 ^ 1000 := by norm_num
    linarith only [this, hx0, a64_η]
  -- `z ≈ s·l`
  replace ez := weaken_η ez
  have hSa : |S| ≤ 2 := by
    have := abs_le_of_sub eS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1, hdS]
  have hSl : |S * l| ≤ 2 * (x / 2 ^ 50) := pm hSa hl
  have hdl : |(S - s) * l| ≤ 1 / 2 ^ 68 * (x / 2 ^ 50) := pm (eS.trans hdS) hl
  have hz : |z - s * l| ≤ x / 2 ^ 90 := by
    rw [show z - s * l = (z - S * l) + (S - s) * l by ring]
    refine (abs_add_le _ _).trans ?_
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 56 / 2 ^ 100 := by norm_num
    linarith only [ez, hSl, hdl, this, hx0, hxp]
  have t1 : |x * (m - S * P)| ≤ x * dm := by
    rw [abs_mul, abs_of_pos hxp]; exact mul_le_mul_of_nonneg_left em hxp.le
  have t2 : |x * ((S - s) * P)| ≤ x * (dS * (33334 / 100000)) := by
    rw [abs_mul, abs_of_pos hxp]; exact mul_le_mul_of_nonneg_left (pm eS hP) hxp.le
  have t3 : |x * (s * (P - a64P9 s))| ≤ x * (s * (1 / 2 ^ 54 + 1 / 2 ^ 66)) := by
    rw [abs_mul, abs_of_pos hxp, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eP hs0) hxp.le
  have e : x + L - Real.arctan (x + l) = (L - (l + w)) + (w - (y - z)) + (y - x * m) +
      x * (m - S * P) + x * ((S - s) * P) + x * (s * (P - a64P9 s)) - (z - s * l) -
      (Real.arctan x - (x + x * (s * a64P9 s))) -
      (Real.arctan (x + l) - Real.arctan x - (l - s * l)) := by ring
  rw [e]
  have k1 := a64_add3 (L - (l + w)) (w - (y - z)) (y - x * m)
  have k2 := a64_add3 ((L - (l + w)) + (w - (y - z)) + (y - x * m)) (x * (m - S * P))
    (x * ((S - s) * P))
  have k3 := abs_add_le ((L - (l + w)) + (w - (y - z)) + (y - x * m) + x * (m - S * P) +
    x * ((S - s) * P)) (x * (s * (P - a64P9 s)))
  have k4 := abs_sub ((L - (l + w)) + (w - (y - z)) + (y - x * m) + x * (m - S * P) +
    x * ((S - s) * P) + x * (s * (P - a64P9 s))) (z - s * l)
  have k5 := abs_sub ((L - (l + w)) + (w - (y - z)) + (y - x * m) + x * (m - S * P) +
    x * ((S - s) * P) + x * (s * (P - a64P9 s)) - (z - s * l))
    (Real.arctan x - (x + x * (s * a64P9 s)))
  have k6 := abs_sub ((L - (l + w)) + (w - (y - z)) + (y - x * m) + x * (m - S * P) +
    x * ((S - s) * P) + x * (s * (P - a64P9 s)) - (z - s * l) -
    (Real.arctan x - (x + x * (s * a64P9 s))))
    (Real.arctan (x + l) - Real.arctan x - (l - s * l))
  linarith only [k1, k2, k3, k4, k5, k6, eL, ew, ey, t1, t2, t3, hz, hser, hsh, hxp]

end Mathri.Atan
