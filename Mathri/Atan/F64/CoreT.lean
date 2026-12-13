/-
The Taylor branch of the binary64 `atan` core (`Mathri.Atan.a64KerT`): for `qh ≤ 129/2048`,
`H = qh` and `L = RN(ql + RN(qh·RN(S·P)))`, `S = RN(qh²)`, `P` the Horner evaluation of
`-1/3 + s/5 - … + s⁵/13`, are within `2^-56·arctan(qh + ql)` of `arctan(qh + ql)`
(`Mathri.Atan.a64KerT_spec`, in `CoreTF`).

The budget, with `q = qh + ql`, in units of `qh·2^-60`: the series truncated after `q^13` at most
`2` (`a64_ser13`, the alternating term `q^15/15`), `arctan q - arctan qh - ql` at most `8`
(`a64_shift`, `|ql|·qh·q ≤ 2^-58·qh`), the roundings of `P` (each Horner step within `2^-52`,
`a64_hstep`), of `m`, `mm` and `L` below `1/4`; against `arctan q ≥ 0.99·qh`.

`a64_hstep` is also the polynomial step of the table branch.
-/
module

public import Mathri.Atan.F64.Table
public import Mathri.Real.Atan
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

theorem a64_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith only [h1, h2]

theorem a64_η : η ≤ 1 / 2 ^ 1070 := by
  rw [show (1 : ℝ) / 2 ^ 1070 = 2 ^ (-1070 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem a64_cast_abs {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  rw [← Rat.cast_abs]; exact_mod_cast h

/-- **One Horner step** `a' = RN(c + RN(S·a))` against `γ + s·α`, with `S ≈ s`, `a ≈ α`,
`c ≈ γ`: stays within `2^-52`. -/
theorem a64_hstep {S s a α c γ b a' : ℝ} (hS : |S - s| ≤ 1 / 2 ^ 60) (hs : |s| ≤ 1 / 128)
    (ha : |a - α| ≤ 1 / 2 ^ 52) (hα : |α| ≤ 1) (hc : |c - γ| ≤ 1 / 2 ^ 55) (hγ : |γ| ≤ 1 / 3)
    (eb : |b - S * a| ≤ u * |S * a| + η) (ea : |a' - (c + b)| ≤ u * |c + b| + η) :
    |a' - (γ + s * α)| ≤ 1 / 2 ^ 52 ∧ |γ + s * α| ≤ 1 := by
  replace eb := weaken_η eb; replace ea := weaken_η ea
  have hSa : |S| ≤ 1 / 128 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub hS; linarith only [this, hs]
  have haa : |a| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_le_of_sub ha; linarith only [this, hα]
  have hca : |c| ≤ 1 / 3 + 1 / 2 ^ 55 := by
    have := abs_le_of_sub hc; linarith only [this, hγ]
  have hSa' : |S * a| ≤ (1 / 128 + 1 / 2 ^ 60) * (1 + 1 / 2 ^ 52) := pm hSa haa
  have hd1 : |(S - s) * a| ≤ 1 / 2 ^ 60 * (1 + 1 / 2 ^ 52) := pm hS haa
  have hd2 : |s * (a - α)| ≤ 1 / 128 * (1 / 2 ^ 52) := pm hs ha
  have hsα : |s * α| ≤ 1 / 128 * 1 := pm hs hα
  have hb : |b| ≤ 1 / 100 := by
    have := abs_le_of_sub eb; linarith only [this, hSa']
  have hcb : |c + b| ≤ 1 / 3 + 1 / 2 ^ 55 + 1 / 100 :=
    (abs_add_le _ _).trans (by linarith only [hca, hb])
  have e : a' - (γ + s * α) = (a' - (c + b)) + (c - γ) + (b - S * a) +
      ((S - s) * a + s * (a - α)) := by ring
  have h4 := abs_add_le ((S - s) * a) (s * (a - α))
  have h5 := a64_add3 (a' - (c + b)) (c - γ) (b - S * a)
  have h6 := abs_add_le ((a' - (c + b)) + (c - γ) + (b - S * a)) ((S - s) * a + s * (a - α))
  refine ⟨?_, (abs_add_le _ _).trans (by linarith only [hγ, hsα])⟩
  rw [e]
  linarith only [h4, h5, h6, ea, hcb, hc, eb, hSa', hd1, hd2]

/-- The Taylor polynomial of `arctan` to `q^13`, in Horner form in `s = q²`. -/
noncomputable def a64P13 (s : ℝ) : ℝ := -1 / 3 + s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11 + s * (1 / 13)))))

/-- The series to `q^13` on `[0, 129/2048]`: within `2^-59·q`. -/
theorem a64_ser13 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 129 / 2048) :
    |Real.arctan Q - (Q + Q * (Q * Q * a64P13 (Q * Q)))| ≤ Q / 2 ^ 59 := by
  have hQ1 : |Q| < 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have e := Mathri.Real.atan_series_err hQ1 8
  have hsum : ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * Q ^ (2 * i + 1) / (2 * i + 1) =
      Q + Q * (Q * Q * a64P13 (Q * Q)) - Q ^ 15 / 15 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a64P13]; norm_num; ring
  rw [hsum, abs_of_nonneg h0] at e
  have hq2 : Q ^ 2 ≤ (129 / 2048) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hq14 : Q ^ 14 ≤ (129 / 2048) ^ 14 := pow_le_pow_left₀ h0 h1 14
  have ht : Q * (Q ^ 2) ^ 8 / (1 - Q ^ 2) ≤ Q * (((129 / 2048) ^ 2) ^ 8 / (1 - (129 / 2048) ^ 2)) := by
    rw [mul_div_assoc]
    gcongr
  have h15 : Q ^ 15 / 15 ≤ Q * ((129 / 2048) ^ 14 / 15) := by
    rw [show Q ^ 15 / 15 = Q * (Q ^ 14 / 15) by ring]
    gcongr
  have hn : ((129 / 2048 : ℝ) ^ 2) ^ 8 / (1 - (129 / 2048) ^ 2) + (129 / 2048) ^ 14 / 15 ≤
      1 / 2 ^ 59 := by norm_num
  have e2 : Real.arctan Q - (Q + Q * (Q * Q * a64P13 (Q * Q))) =
      (Real.arctan Q - (Q + Q * (Q * Q * a64P13 (Q * Q)) - Q ^ 15 / 15)) - Q ^ 15 / 15 := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q ^ 15 / 15)]
  have := mul_le_mul_of_nonneg_left hn h0
  linarith only [e, ht, h15, this]

/-- Adding `ℓ` to a small `Q`: `arctan(Q + ℓ) = arctan Q + ℓ` within `2^-57·Q`. -/
theorem a64_shift {Q l : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 129 / 2048) (hl : |l| ≤ Q / 2 ^ 50) :
    |Real.arctan (Q + l) - Real.arctan Q - l| ≤ Q / 2 ^ 57 := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hq0 : 0 < Q + l := by linarith only [h0, hl1]
  have hqQ : 0 ≤ (Q + l) * Q := by positivity
  have hqQ1 : (Q + l) * Q ≤ 1 / 250 := by
    have : Q + l ≤ 63 / 1000 := by linarith only [h1, hl2, h0]
    calc (Q + l) * Q ≤ 63 / 1000 * (129 / 2048) := mul_le_mul this h1 h0.le (by norm_num)
      _ ≤ 1 / 250 := by norm_num
  have hD : 1 ≤ 1 + (Q + l) * Q := by linarith only [hqQ]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q + l) (t := Q) (by linarith only [hqQ])
  rw [show Q + l - Q = l by ring] at hsub
  set x := l / (1 + (Q + l) * Q) with hx
  have hxl : |x - l| ≤ |l| * ((Q + l) * Q) := by
    have e : x - l = -(l * ((Q + l) * Q)) / (1 + (Q + l) * Q) := by
      rw [hx]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_nonneg hqQ, abs_of_pos (show (0 : ℝ) < 1 + (Q + l) * Q by linarith only [hD])]
    exact div_le_self (by positivity) hD
  have hxa : |x| ≤ 1 / 2 ^ 50 := by
    have : |x| ≤ |l| := by
      rw [hx, abs_div, abs_of_pos (show (0 : ℝ) < 1 + (Q + l) * Q by linarith only [hD])]; exact div_le_self (abs_nonneg _) hD
    linarith only [this, hl, h1]
  have hx1 : |x| < 1 := by linarith only [hxa]
  have es := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at es
  have hx2 : x ^ 2 ≤ 1 / 2 ^ 100 := by
    rw [← sq_abs]; calc |x| ^ 2 ≤ (1 / 2 ^ 50) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxa 2
      _ = 1 / 2 ^ 100 := by norm_num
  have htail : |x| * x ^ 2 / (1 - x ^ 2) ≤ |x| / 2 ^ 99 := by
    rw [div_le_div_iff₀ (by linarith only [hx2]) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hx2 (abs_nonneg x)
    have h3 : |x| * (x ^ 2 * 2 ^ 99) ≤ |x| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx2]) (abs_nonneg x)
    have h4 : |x| * x ^ 2 ≤ |x| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx2]) (abs_nonneg x)
    linarith only [h3, h4]
  have hxQ : |x| ≤ Q / 2 ^ 50 := by
    have : |x| ≤ |l| := by
      rw [hx, abs_div, abs_of_pos (show (0 : ℝ) < 1 + (Q + l) * Q by linarith only [hD])]; exact div_le_self (abs_nonneg _) hD
    linarith only [this, hl]
  have hlq : |l| * ((Q + l) * Q) ≤ Q / 2 ^ 50 * (1 / 250) :=
    mul_le_mul hl hqQ1 hqQ (by positivity)
  rw [hsub]
  have e : Real.arctan x - l = (Real.arctan x - x) + (x - l) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [es, htail, hxQ, hxl, hlq, h0]

/-- `arctan q ≥ 0.99·q` on `[0, 1/10]`. -/
theorem a64_atan_lb {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 10) : 99 / 100 * q ≤ Real.arctan q := by
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan h0)
  rw [le_div_iff₀ (by positivity)]
  have h2 : q ^ 2 ≤ 1 / 100 := by
    have := mul_le_mul h1 h1 h0 (by norm_num); rw [← sq] at this; linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  linarith only [h3, h0]

end Mathri.Atan
