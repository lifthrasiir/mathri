/-
Two real lemmas of the table branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2B`):

* `atan_add_small`: `arctan(a + b) = arctan a + b` within `(1 + 2^-10)·|b|·|a|·|a + b| + 2|b|³`
  for `|a|, |b| ≤ 1/64` (the low part `hl` of the quotient enters `L` unscaled);
* `k2B_c`: `c = RN(h·RN(S·P))`, `P` the Horner polynomial to `h^11` with coefficients within
  `2^-55`, is `arctan h - h` within `2^-51·|h|·h²` (and `|c| ≤ 0.3335·|h|·h²`), up to `2^-190`.
-/
module

public import Mathri.Atan.F64.CoreT
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Adding a small `b` to a small `a`. -/
theorem atan_add_small {a b : ℝ} (ha : |a| ≤ 1 / 64) (hb : |b| ≤ 1 / 64) :
    |Real.arctan (a + b) - Real.arctan a - b| ≤
      |b| * |a| * |a + b| * (1 + 1 / 2 ^ 10) + 2 * (|b| * |b| * |b|) := by
  have hab : |a + b| ≤ 1 / 32 := (abs_add_le _ _).trans (by linarith only [ha, hb])
  have hw : |(a + b) * a| ≤ 1 / 32 * (1 / 64) := pm hab ha
  have hw' := abs_le.1 hw
  have hD : 0 < 1 + (a + b) * a := by linarith only [hw'.1]
  have hsub := Mathri.Real.arctan_sub_eq (q := a + b) (t := a) (by linarith only [hw'.1])
  rw [show a + b - a = b by ring] at hsub
  set z := b / (1 + (a + b) * a) with hz
  -- `|z - b| ≤ (1 + 2^-10)·|b|·|a|·|a + b|`
  have hzb : z - b = -(b * ((a + b) * a)) / (1 + (a + b) * a) := by
    rw [hz, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']; ring
  have hD1 : 2047 / 2048 ≤ 1 + (a + b) * a := by linarith only [hw'.1]
  have hzb' : |z - b| ≤ |b| * |a| * |a + b| * (1 + 1 / 2 ^ 10) := by
    rw [hzb, abs_div, abs_neg, abs_of_pos hD, div_le_iff₀ hD, abs_mul, abs_mul]
    have h0 : 0 ≤ |b| * (|a + b| * |a|) := by positivity
    have h1 : |b| * |a| * |a + b| * (1 + 1 / 2 ^ 10) * (2047 / 2048) ≤
        |b| * |a| * |a + b| * (1 + 1 / 2 ^ 10) * (1 + (a + b) * a) :=
      mul_le_mul_of_nonneg_left hD1 (by positivity)
    nlinarith only [h1, h0]
  -- `|z| ≤ (2048/2047)·|b|`
  have hzabs : |z| ≤ |b| * (2048 / 2047) := by
    rw [hz, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ |b| * (2048 / 2047) by positivity)
    linarith only [this]
  have hz1 : |z| ≤ 1 / 63 := by linarith only [hzabs, hb]
  have hser := Mathri.Real.atan_series_err (h := z) (by linarith only [hz1]) 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at hser
  have hz2 : z ^ 2 = |z| * |z| := by rw [abs_mul_abs_self, sq]
  rw [hz2] at hser
  have hzz : |z| * |z| ≤ 1 / 63 * (1 / 63) := mul_le_mul hz1 hz1 (abs_nonneg _) (by norm_num)
  have hden : 3968 / 3969 ≤ 1 - |z| * |z| := by linarith only [hzz]
  have hcube : |z| * (|z| * |z|) / (1 - |z| * |z|) ≤ 2 * (|b| * |b| * |b|) := by
    rw [div_le_iff₀ (by linarith only [hden])]
    have hz3 : |z| * (|z| * |z|) ≤ (|b| * (2048 / 2047)) * ((|b| * (2048 / 2047)) *
        (|b| * (2048 / 2047))) := by
      have h0 := abs_nonneg z
      have h2 := mul_le_mul hzabs hzabs h0 (by positivity)
      exact mul_le_mul hzabs h2 (by positivity) (by positivity)
    have hb3 : 0 ≤ |b| * |b| * |b| := by positivity
    have h4 := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * (|b| * |b| * |b|) by positivity)
    nlinarith only [hz3, h4, hb3]
  have e : Real.arctan (a + b) - Real.arctan a - b = (Real.arctan z - z) + (z - b) := by
    rw [hsub]; ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith only [hser, hcube, hzb'])

/-- The Taylor polynomial of `arctan` to `h^11`, in Horner form in `s = h²`. -/
noncomputable def a64P11 (s : ℝ) : ℝ :=
  -1 / 3 + s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11))))

/-- The series to `h^11` for `|h| ≤ 1/127`: within `2^-69·|h|·h²`. -/
private theorem a64_ser11 {h : ℝ} (hh : |h| ≤ 1 / 127) :
    |Real.arctan h - (h + h * (h * h * a64P11 (h * h)))| ≤ |h| * (h * h) / 2 ^ 69 := by
  have hQ1 : |h| < 1 := by linarith only [hh]
  have e := Mathri.Real.atan_series_err hQ1 6
  have hsum : ∑ i ∈ Finset.range 6, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1) =
      h + h * (h * h * a64P11 (h * h)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a64P11]; norm_num; ring
  rw [hsum] at e
  have hs : h ^ 2 = h * h := sq h
  have hs0 : 0 ≤ h * h := mul_self_nonneg h
  have hs1 : h * h ≤ 1 / 127 * (1 / 127) := by
    rw [← abs_mul_abs_self h]; exact mul_le_mul hh hh (abs_nonneg _) (by norm_num)
  rw [hs] at e
  refine e.trans ?_
  rw [div_le_iff₀ (by linarith only [hs1]), show (h * h) ^ 6 = (h * h) * (h * h) ^ 5 by ring]
  have h5 : (h * h) ^ 5 ≤ (1 / 127 * (1 / 127)) ^ 5 := pow_le_pow_left₀ hs0 hs1 5
  have hA : 0 ≤ |h| * (h * h) := by positivity
  have k1 := mul_le_mul_of_nonneg_left h5 hA
  have k2 := mul_le_mul_of_nonneg_left hs1 hA
  have e2 : |h| * ((h * h) * (h * h) ^ 5) = |h| * (h * h) * (h * h) ^ 5 := by ring
  rw [e2]
  have e3 : |h| * (h * h) / 2 ^ 69 * (1 - h * h) = |h| * (h * h) / 2 ^ 69 -
      |h| * (h * h) * (h * h) / 2 ^ 69 := by ring
  rw [e3]
  norm_num at k1 k2 ⊢
  linarith only [k1, k2, hA]

set_option maxHeartbeats 400000 in
/-- **The correction** `c = RN(h·RN(S·P))`: within `2^-51·|h|·h²` of `arctan h - h`. -/
theorem k2B_c {h S C3 C5 C7 C9 C11 b11 a9 b9 a7 b7 a5 b5 P m c : ℝ} (hh : |h| ≤ 1 / 127)
    (hc3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55) (hc9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (hc11 : |C11 - -1 / 11| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η)
    (eb11 : |b11 - S * C11| ≤ u * |S * C11| + η) (ea9 : |a9 - (C9 + b11)| ≤ u * |C9 + b11| + η)
    (eb9 : |b9 - S * a9| ≤ u * |S * a9| + η) (ea7 : |a7 - (C7 + b9)| ≤ u * |C7 + b9| + η)
    (eb7 : |b7 - S * a7| ≤ u * |S * a7| + η) (ea5 : |a5 - (C5 + b7)| ≤ u * |C5 + b7| + η)
    (eb5 : |b5 - S * a5| ≤ u * |S * a5| + η) (eP : |P - (C3 + b5)| ≤ u * |C3 + b5| + η)
    (em : |m - S * P| ≤ u * |S * P| + η) (ec : |c - h * m| ≤ u * |h * m| + η) :
    |c - (Real.arctan h - h)| ≤ |h| * (h * h) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |c| ≤ |h| * (h * h) * (3335 / 10000) + 1 / 2 ^ 190 := by
  set s := h * h with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg h
  have hs1 : s ≤ 1 / 127 * (1 / 127) := by
    rw [hsd, ← abs_mul_abs_self h]; exact mul_le_mul hh hh (abs_nonneg _) (by norm_num)
  have hsa : |s| = s := abs_of_nonneg hs0
  have eS' := weaken_η eS
  rw [hsa] at eS'
  have hS : |S - s| ≤ 1 / 2 ^ 60 := by linarith only [eS', hs1]
  have hsl : |s| ≤ 1 / 128 := by rw [hsa]; linarith only [hs1]
  -- the Horner steps
  have h11 : |C11 - -1 / 11| ≤ 1 / 2 ^ 52 := hc11.trans (by norm_num)
  obtain ⟨s9, a9b⟩ := a64_hstep hS hsl h11 (by norm_num) hc9 (by norm_num) eb11 ea9
  obtain ⟨s7, a7b⟩ := a64_hstep hS hsl s9 a9b hc7 (by norm_num) eb9 ea7
  obtain ⟨s5, a5b⟩ := a64_hstep hS hsl s7 a7b hc5 (by norm_num) eb7 ea5
  obtain ⟨sP, -⟩ := a64_hstep hS hsl s5 a5b hc3 (by norm_num) eb5 eP
  set P11 := -1 / 3 + s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11)))) with hP11
  have hP11e : P11 = a64P11 s := rfl
  -- `|P11| ≤ 1/3 + s/4`
  have hP11b : |P11| ≤ 3334 / 10000 := by
    have k1 : |1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11)))| ≤ 1 := a5b
    have k2 : |s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11))))| ≤ 1 / 127 * (1 / 127) * 1 :=
      pm (by rw [hsa]; exact hs1) k1
    have k3 := abs_add_le (-1 / 3 : ℝ) (s * (1 / 5 + s * (-1 / 7 + s * (1 / 9 + s * (-1 / 11)))))
    have k4 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [hP11]; linarith only [k2, k3, k4]
  have hPb : |P| ≤ 33341 / 100000 := by
    have := abs_le_of_sub sP; linarith only [this, hP11b]
  -- `S·P` against `s·P11`
  have hSb : |S| ≤ s * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eS'; rw [hsa] at this; linarith only [this]
  have hSP : |S * P| ≤ (s * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (33341 / 100000) := pm hSb hPb
  have hd1 : |(S - s) * P| ≤ (1 / 9007199254740992 * s + 1 / 2 ^ 200) * (33341 / 100000) := pm eS' hPb
  have hd2 : |s * (P - P11)| ≤ s * (1 / 2 ^ 52) := by
    rw [abs_mul, hsa]; exact mul_le_mul_of_nonneg_left sP hs0
  replace em := weaken_η em
  have hm1 : |m - s * P11| ≤ s * (13336 / 10000 / 2 ^ 52) + 1 / 2 ^ 198 := by
    have e : m - s * P11 = (m - S * P) + ((S - s) * P + s * (P - P11)) := by ring
    rw [e]
    have k1 := abs_add_le (m - S * P) ((S - s) * P + s * (P - P11))
    have k2 := abs_add_le ((S - s) * P) (s * (P - P11))
    linarith only [k1, k2, em, hSP, hd1, hd2, hs0]
  have hmb : |m| ≤ s * (33341 / 100000) + 1 / 2 ^ 197 := by
    have k1 := abs_le_of_sub hm1
    have k2 : |s * P11| ≤ s * (3334 / 10000) := by
      rw [abs_mul, hsa]; exact mul_le_mul_of_nonneg_left hP11b hs0
    linarith only [k1, k2, hs0, hs1]
  -- `c` against `h·s·P11`
  replace ec := weaken_η ec
  have ha0 := abs_nonneg h
  have hhm : |h * m| ≤ |h| * s * (33341 / 100000) + 1 / 2 ^ 200 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hmb ha0
    have k : |h| * (1 / 2 ^ 197) ≤ 1 / 127 * (1 / 2 ^ 197) :=
      mul_le_mul_of_nonneg_right hh (by norm_num)
    nlinarith only [this, k]
  have hhm1 : |h * (m - s * P11)| ≤ |h| * s * (13336 / 10000 / 2 ^ 52) + 1 / 2 ^ 200 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hm1 ha0
    have k : |h| * (1 / 2 ^ 198) ≤ 1 / 127 * (1 / 2 ^ 198) :=
      mul_le_mul_of_nonneg_right hh (by norm_num)
    nlinarith only [this, k]
  have hc1 : |c - h * (s * P11)| ≤ |h| * s * (16 / 10 / 2 ^ 52) + 1 / 2 ^ 198 := by
    have e : c - h * (s * P11) = (c - h * m) + h * (m - s * P11) := by ring
    rw [e]
    have k1 := abs_add_le (c - h * m) (h * (m - s * P11))
    have hA : 0 ≤ |h| * s := by positivity
    linarith only [k1, ec, hhm, hhm1, hA]
  have hser := a64_ser11 hh
  rw [← hsd, ← hP11e] at hser
  have hA : 0 ≤ |h| * s := by positivity
  constructor
  · have e : c - (Real.arctan h - h) = (c - h * (s * P11)) -
        (Real.arctan h - (h + h * (s * P11))) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [hc1, hser, hA]
  · have k := abs_le_of_sub hc1
    have k2 : |h * (s * P11)| ≤ |h| * s * (3334 / 10000) := by
      rw [abs_mul, abs_mul, hsa, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hP11b hA
    linarith only [k, k2, hA]

end Mathri.Atan
