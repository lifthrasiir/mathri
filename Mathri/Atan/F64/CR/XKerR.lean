/-
The table branch of the extended binary64 `atan_cr` core with FMA (`Mathri.Atan.a64KX`) on real
numbers, for `Q ≥ 129/32768` with the table point `t` within `2^-7·Q` of `Q` and
`H = (Q - t)/(1 + Q·t)`, so that `arctan Q = arctan t + arctan H`:

* `|H| ≤ 0.51·2^-7`, and `|H| ≤ (33/32)·2^-7·arctan Q` (`kx_Hb`);
* replacing `H` by `zh` (within `2^-50·|H|`) under `arctan` moves `arctan zh - zh` by at most
  `2^-14·|zh - H|` (`kx_atan_pert`);
* with `zh + zl` within `2^-97·|H|` of `H` (`Mathri.Atan.kx_quot`), `c` within `2^-51·|zh|³` of
  `arctan zh - zh` (`Mathri.Atan.k2B_c`), `(S1, s2)` the exact Fast2Sum of `Th` and `zh` and
  `L = RN(s2 + RN(Tl + RN(zl + c)))`, `S1 + L` is within `2^-68·arctan Q` of `arctan Q`
  (`kx_real`), the bound of Ziv's test.
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64

set_option exponentiation.threshold 2000

/-- `Q/(1 + (127/128)·Q²) ≤ 51/100` for every `Q`. -/
private theorem kx_peak (Q : ℝ) : Q ≤ 51 / 100 * (1 + 127 / 128 * Q ^ 2) := by
  nlinarith only [sq_nonneg (Q - 1)]

/-- **The reduced argument** `H = (Q - t)/(1 + Q·t)`: small, and small against `arctan Q`. -/
theorem kx_Hb {Q t : ℝ} (hQ0 : 0 < Q) (hQt : |Q - t| ≤ Q / 2 ^ 7) :
    |(Q - t) / (1 + Q * t)| ≤ 33 / 32 / 2 ^ 7 * Real.arctan Q ∧
      |(Q - t) / (1 + Q * t)| ≤ 51 / 100 / 2 ^ 7 := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have htq : 127 / 128 * Q ≤ t := by linarith only [ht2]
  have hqt : 127 / 128 * Q ^ 2 ≤ Q * t := by
    have := mul_le_mul_of_nonneg_left htq hQ0.le; linarith only [this]
  have hD : 0 < 1 + Q * t := by nlinarith only [hqt, hQ0]
  rw [abs_div, abs_of_pos hD]
  constructor
  · have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by norm_num))
    rw [div_le_iff₀ hD, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hQt (by positivity : (0 : ℝ) ≤ 1 + Q ^ 2)
    have h2 : Q / 2 ^ 7 * (1 + Q ^ 2) ≤ 33 / 32 / 2 ^ 7 * Q * (1 + Q * t) := by
      have := mul_le_mul_of_nonneg_left hqt hQ0.le
      linarith only [this, hQ0, pow_nonneg hQ0.le 3]
    linarith only [h1, h2]
  · rw [div_le_iff₀ hD]
    have := kx_peak Q
    have : Q / 2 ^ 7 ≤ 51 / 100 / 2 ^ 7 * (1 + Q * t) := by nlinarith only [this, hqt]
    linarith only [hQt, this]

/-- `arctan z - z` against `arctan H - H` for small `z`, `H` close to each other. -/
theorem kx_atan_pert {z H : ℝ} (hz : |z| ≤ 1 / 127) (hH : |H| ≤ 1 / 250)
    (hzH : |z - H| ≤ 1 / 2 ^ 40) :
    |Real.arctan z - Real.arctan H - (z - H)| ≤ |z - H| / 2 ^ 14 := by
  have hp : |z * H| ≤ 1 / 127 * (1 / 250) := pm hz hH
  have hp' := abs_le.1 hp
  have hD : 0 < 1 + z * H := by linarith only [hp'.1]
  rw [Mathri.Real.arctan_sub_eq (by linarith only [hp'.1])]
  set d := (z - H) / (1 + z * H) with hd
  have hda : |d| ≤ |z - H| * (31750 / 31749) := by
    rw [hd, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := abs_nonneg (z - H)
    nlinarith only [this, hp'.1]
  have hd1 : |d| < 1 := by linarith only [hda, hzH, abs_nonneg (z - H)]
  have hs := Mathri.Real.atan_series_err hd1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at hs
  have hd2 : d ^ 2 ≤ 1 / 2 ^ 78 := by
    have h0 := abs_nonneg d
    have : |d| ≤ 1 / 2 ^ 39 := by linarith only [hda, hzH, abs_nonneg (z - H)]
    rw [← sq_abs]; nlinarith only [this, h0]
  have hs' : |Real.arctan d - d| ≤ |d| / 2 ^ 77 := by
    refine hs.trans ?_
    rw [div_le_div_iff₀ (by nlinarith only [hd2]) (by positivity)]
    have h0 := abs_nonneg d
    have := mul_le_mul_of_nonneg_left hd2 h0
    nlinarith only [this, h0, hd2]
  -- `d - (z - H) = -(z - H)·z·H/(1 + z·H)`
  have he : |d - (z - H)| ≤ |z - H| * (1 / 31749) := by
    rw [show d - (z - H) = -((z - H) * (z * H) / (1 + z * H)) by rw [hd]; field_simp; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
    have h0 := abs_nonneg (z - H)
    have := mul_le_mul_of_nonneg_left hp h0
    nlinarith only [this, h0, hp'.1]
  rw [show Real.arctan d - (z - H) = (Real.arctan d - d) + (d - (z - H)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h0 := abs_nonneg (z - H)
  linarith only [hs', he, hda, h0]

/-- The table entry, the Fast2Sum precondition and the bounds of `arctan Q`. -/
theorem kx_pre {Q t Th Tl zh : ℝ} (hQ0 : 129 / 32768 ≤ Q)
    (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200) :
    1 / 2 ^ 100 ≤ Th ∧ Th ≤ 8 / 5 ∧ |zh| ≤ Th / 4 ∧ |zh| ≤ 1 / 127 ∧
      1 / 2 ^ 9 ≤ Real.arctan Q ∧ Real.arctan Q ≤ 8 / 5 := by
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have ht0 : 0 < t := by linarith only [hq0, ht2]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  set H := (Q - t) / (1 + Q * t)
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0.le
  have hpi := Real.pi_lt_d2
  have hθ1 : θ ≤ 8 / 5 - 1 / 100 := by
    have := Real.arctan_lt_pi_div_two t; linarith only [this, hpi]
  have hA1 : A ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two Q; linarith only [this, hpi]
  have hA0 : 1 / 2 ^ 9 ≤ A := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  have hat := Mathri.Real.abs_arctan_le H
  have hHθ : |H| ≤ 33 / 4063 * θ := by
    have := abs_le.1 hat
    have hAθ : A ≤ θ + |H| := by linarith only [hsub, this.2]
    linarith only [hHA, hAθ]
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTab
  obtain ⟨hTl1, hTl2⟩ := abs_le.1 hTl
  have hHa := abs_nonneg H
  have hTh0 : θ / 2 ≤ Th := by linarith only [hT1, hTl2, hθ0, hHθ, hHa]
  have hθA : 1 / 2 ^ 10 ≤ θ := by
    have := abs_le.1 hat
    linarith only [hsub, this.2, hHθ, hA0, hHa]
  have hzh : |zh| ≤ |H| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; linarith only [this]
  refine ⟨by linarith only [hTh0, hθA], by linarith only [hT2, hTl1, hθ0, hθ1], ?_, ?_, hA0, hA1⟩
  · linarith only [hzh, hHθ, hTh0, hθA]
  · linarith only [hzh, hH1]

set_option maxHeartbeats 1000000 in
/-- **The error of the table branch**, on real numbers. -/
theorem kx_real {Q t Th Tl zh zl c S1 s2 r1 r2 L : ℝ} (hQ0 : 129 / 32768 ≤ Q)
    (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hzz : |zh + zl - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 97 + 1 / 2 ^ 160)
    (hc : |c - (Real.arctan zh - zh)| ≤ |zh| * (zh * zh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |zh| * (zh * zh) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : S1 + s2 = Th + zh) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e1 : |r1 - (zl + c)| ≤ u * |zl + c| + η) (e2 : |r2 - (Tl + r1)| ≤ u * |Tl + r1| + η)
    (e3 : |L - (s2 + r2)| ≤ u * |s2 + r2| + η) :
    |S1 + L - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 68 ∧ |L| ≤ Real.arctan Q / 2 ^ 12 := by
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
  obtain ⟨-, hTh1, -, hz1, hA0, hA1⟩ := kx_pre hQ0 hQt hTab hTl hz
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have ht0 : 0 < t := by linarith only [hq0, ht2]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  set H := (Q - t) / (1 + Q * t)
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0.le
  have hHa := abs_nonneg H
  have hHA' : |H| ≤ 33 / 4096 * A := by linarith only [hHA]
  -- the sizes, against `A`
  have hzh : |zh| ≤ 33 / 4096 * A * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; linarith only [this, hHA']
  have hz0 := abs_nonneg zh
  have hzz2 : zh * zh ≤ 1 / 127 * (1 / 127) := by
    rw [← abs_mul_abs_self]; exact mul_le_mul hz1 hz1 hz0 (by norm_num)
  have hz3 : |zh| * (zh * zh) ≤ A / 2 ^ 20 := by
    have k := mul_le_mul_of_nonneg_left hzz2 hz0
    linarith only [k, hzh, hA0]
  have hcA : |c| ≤ A / 2 ^ 21 := by linarith only [hcb, hz3, hA0]
  have hzl : |zl| ≤ A / 2 ^ 55 := by
    have k : zl = (zh + zl - H) - (zh - H) := by ring
    rw [k]
    have := abs_sub (zh + zl - H) (zh - H)
    linarith only [this, hzz, hz, hHA', hA0]
  have hr1 : |r1| ≤ A / 2 ^ 20 := by
    have := abs_le_of_sub e1
    have k := abs_add_le zl c
    linarith only [this, k, hzl, hcA, hA0]
  have hTlA : |Tl| ≤ A / 2 ^ 42 := by linarith only [hTl, hTh1, hA0]
  have hr2 : |r2| ≤ A / 2 ^ 19 := by
    have := abs_le_of_sub e2
    have k := abs_add_le Tl r1
    linarith only [this, k, hTlA, hr1, hA0]
  have hs2A : |s2| ≤ A / 2 ^ 42 := by linarith only [hs2, hA0]
  have hLA : |L| ≤ A / 2 ^ 18 := by
    have := abs_le_of_sub e3
    have k := abs_add_le s2 r2
    linarith only [this, k, hs2A, hr2, hA0]
  refine ⟨?_, by linarith only [hLA, hA0]⟩
  -- the perturbation of `arctan`
  have hzH : |zh - H| ≤ 1 / 2 ^ 40 := by linarith only [hz, hH1]
  have hX := kx_atan_pert hz1 (by linarith only [hH1]) hzH
  have hθA : θ ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two t; have := Real.pi_lt_d2; linarith
  have e : S1 + L - A = (L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (zl + c)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh)) + (Real.arctan zh - Real.arctan H - (zh - H)) +
      (zh + zl - H) := by
    rw [hAd, show Real.arctan Q = θ + Real.arctan H by rw [← hsub]; ring]; linarith only [hs]
  rw [e]
  have k1 := abs_add_le ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (zl + c)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh)) + (Real.arctan zh - Real.arctan H - (zh - H))) (zh + zl - H)
  have k2 := abs_add_le ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (zl + c)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh))) (Real.arctan zh - Real.arctan H - (zh - H))
  have k3 := abs_add_le ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (zl + c)) + (Th + Tl - θ))
      (c - (Real.arctan zh - zh))
  have k4 := abs_add4 (L - (s2 + r2)) (r2 - (Tl + r1)) (r1 - (zl + c)) (Th + Tl - θ)
  have ka := abs_add_le s2 r2
  have kb := abs_add_le Tl r1
  have kc := abs_add_le zl c
  linarith only [k1, k2, k3, k4, ka, kb, kc, e1, e2, e3, hTab, hc, hX, hzz, hz, hz3, hs2A, hr2,
    hTlA, hr1, hzl, hcA, hHA', hA0, hθA, hθ0]

end Mathri.Atan
