/-
The two-stage binary64 `atan` with FMA (`Mathri.Atan.a64KZ`) on real numbers, for `Q ≥ 129/32768`
and its table point `t` within `2^-7·Q`, `H = (Q - t)/(1 + Q·t)`:

* `kz_poly` (`kz_polyK` for `κ·arctan`): `T·P`, with `T = RN(h·S)`, `P = RN(S²·RN(S·C9 + C7) + RN(S·C5 + C3))`, is
  `arctan h - h` within `2^-51·|h|³` (the term `h^11/11` is dropped);
* `kz_real`: with `s + e = Th + zh` exact, `r1 = RN(R·res + Tl)`, `r2 = RN(T·P + r1)`,
  `L = RN(r2 + e)`, `s + L` is within `2^-68·arctan Q` of `arctan Q`.
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atan

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of `arctan` to `h^9`, without its first term. -/
private noncomputable def kzP9 (s : ℝ) : ℝ := -1 / 3 + s * (1 / 5) + s * s * (-1 / 7 + s * (1 / 9))

private theorem kz_ser {h : ℝ} (hh : |h| ≤ 1 / 127) :
    |Real.arctan h - (h + h * (h * h) * kzP9 (h * h))| ≤ |h| * (h * h) / 2 ^ 55 := by
  have e := Mathri.Real.atan_series_err (show |h| < 1 by linarith only [hh]) 5
  have hsum : ∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1) =
      h + h * (h * h) * kzP9 (h * h) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, kzP9]; norm_num; ring
  rw [hsum] at e
  have hs0 : 0 ≤ h * h := mul_self_nonneg h
  have hs1 : h * h ≤ 1 / 127 * (1 / 127) := by
    rw [← abs_mul_abs_self h]; exact mul_le_mul hh hh (abs_nonneg _) (by norm_num)
  refine e.trans ?_
  rw [sq, div_le_iff₀ (by linarith only [hs1]), show (h * h) ^ 5 = (h * h) * (h * h) ^ 4 by ring]
  have h4 : (h * h) ^ 4 ≤ (1 / 127 * (1 / 127)) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
  have hA : 0 ≤ |h| * (h * h) := by positivity
  have k1 := mul_le_mul_of_nonneg_left h4 hA
  have k2 := mul_le_mul_of_nonneg_left hs1 hA
  linarith only [k1, k2, hA]

/-- A step `RN(S·a + b)` of the polynomial. -/
private theorem kz_step {S s a a' b b' r E : ℝ} (hS : |S - s| ≤ 1 / 2 ^ 66) (hs : |s| ≤ 1 / 16000)
    (ha : |a - a'| ≤ E) (hE : E ≤ 1 / 2 ^ 40) (ha' : |a'| ≤ 1) (hb : |b - b'| ≤ 1 / 2 ^ 55)
    (hb' : |b'| ≤ 1 / 3) (hr : |r - (S * a + b)| ≤ 1 / 9007199254740992 * |S * a + b| + 1 / 2 ^ 65) :
    |r - (s * a' + b')| ≤ E / 16000 + 1 / 2 ^ 55 + 3 / 2 ^ 56 := by
  have e1 := err_mul hS ha hs (show |a| ≤ 2 by
    have := abs_le_of_sub ha; linarith only [this, hE, ha'])
  have k1 : |s * a'| ≤ 1 / 16000 * 1 := pm hs ha'
  have k2 : |S * a + b - (s * a' + b')| ≤ E / 16000 + 1 / 2 ^ 55 + 1 / 2 ^ 65 := by
    rw [show S * a + b - (s * a' + b') = (S * a - s * a') + (b - b') by ring]
    have := abs_add_le (S * a - s * a') (b - b')
    linarith only [this, e1, hb]
  have k3 := abs_le_of_sub k2
  have k4 := abs_add_le (s * a') b'
  rw [show r - (s * a' + b') = (r - (S * a + b)) + (S * a + b - (s * a' + b')) by ring]
  have := abs_add_le (r - (S * a + b)) (S * a + b - (s * a' + b'))
  linarith only [this, hr, k1, k2, k3, k4, hb', hE]

/-- **The polynomial**: `T·P` against `κ·(arctan h - h)`, for coefficients near `κ·(-1)^k/(2k + 1)`.
Each step is off by `2^-65` more than a rounding, which leaves room for the second one of a product and a
sum without FMA. -/
theorem kz_polyS {κ h S T S2 C3 C5 C7 C9 a9 a5 P : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hh : |h| ≤ 1 / 127)
    (hc3 : |C3 - κ * (-1 / 3)| ≤ 1 / 2 ^ 55) (hc5 : |C5 - κ * (1 / 5)| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - κ * (-1 / 7)| ≤ 1 / 2 ^ 55) (hc9 : |C9 - κ * (1 / 9)| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η) (eT : |T - h * S| ≤ u * |h * S| + η)
    (eS2 : |S2 - S * S| ≤ u * |S * S| + η)
    (e9 : |a9 - (S * C9 + C7)| ≤ 1 / 9007199254740992 * |S * C9 + C7| + 1 / 2 ^ 65)
    (e5 : |a5 - (S * C5 + C3)| ≤ 1 / 9007199254740992 * |S * C5 + C3| + 1 / 2 ^ 65)
    (eP : |P - (S2 * a9 + a5)| ≤ 1 / 9007199254740992 * |S2 * a9 + a5| + 1 / 2 ^ 65) :
    |T * P - κ * (Real.arctan h - h)| ≤ |h| * (h * h) / 2 ^ 52 + 1 / 2 ^ 190 ∧
      |T * P| ≤ |h| * (h * h) * (3335 / 10000) + 1 / 2 ^ 190 := by
  have hser := kz_ser hh
  have hκa : |κ| = κ := abs_of_nonneg hκ0
  have bκ : ∀ {x b B : ℝ}, |x| ≤ b → b ≤ B → |κ * x| ≤ B := fun h1 h2 => by
    rw [abs_mul, hκa]
    exact (mul_le_of_le_one_left (abs_nonneg _) hκ1).trans (h1.trans h2)
  set s := h * h with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg h
  have hs1 : s ≤ 1 / 127 * (1 / 127) := by
    rw [hsd, ← abs_mul_abs_self h]; exact mul_le_mul hh hh (abs_nonneg _) (by norm_num)
  have hsa : |s| = s := abs_of_nonneg hs0
  replace eS := weaken_η eS; replace eT := weaken_η eT; replace eS2 := weaken_η eS2
  rw [hsa] at eS
  have hS : |S - s| ≤ 1 / 2 ^ 66 := by linarith only [eS, hs1]
  have hs16 : |s| ≤ 1 / 16000 := by rw [hsa]; linarith only [hs1]
  have k9 := kz_step hS hs16 hc9 (by norm_num) (bκ (b := 1 / 9) (by norm_num) (by norm_num)) hc7
    (bκ (b := 1 / 7) (by norm_num) (by norm_num)) e9
  have k5 := kz_step hS hs16 hc5 (by norm_num) (bκ (b := 1 / 5) (by norm_num) (by norm_num)) hc3
    (bκ (b := 1 / 3) (by norm_num) le_rfl) e5
  -- `S2` against `s²`
  have hSb : |S| ≤ 1 / 15000 := by have := abs_le_of_sub hS; linarith only [this, hs16]
  have kSS := err_mul hS hS hs16 hSb
  have kSSb : |S * S| ≤ 1 / 15000 * (1 / 15000) := pm hSb hSb
  have kS2 : |S2 - s * s| ≤ 1 / 2 ^ 70 := by
    rw [show S2 - s * s = (S2 - S * S) + (S * S - s * s) by ring]
    have := abs_add_le (S2 - S * S) (S * S - s * s)
    linarith only [this, eS2, kSS, kSSb]
  have hss : |s * s| ≤ 1 / 16000 * (1 / 16000) := pm hs16 hs16
  have b9 : |s * (κ * (1 / 9)) + κ * (-1 / 7)| ≤ 1 / 7 := by
    rw [show s * (κ * (1 / 9)) + κ * (-1 / 7) = κ * (s * (1 / 9) + -1 / 7) by ring]
    exact bκ (by rw [abs_le]; constructor <;> linarith only [hs0, hs1]) le_rfl
  have b5 : |s * (κ * (1 / 5)) + κ * (-1 / 3)| ≤ 1 / 3 := by
    rw [show s * (κ * (1 / 5)) + κ * (-1 / 3) = κ * (s * (1 / 5) + -1 / 3) by ring]
    exact bκ (by rw [abs_le]; constructor <;> linarith only [hs0, hs1]) le_rfl
  have a9b : |a9| ≤ 1 / 6 := by have := abs_le_of_sub k9; linarith only [this, b9]
  have kP1 := err_mul kS2 k9 hss a9b
  have hP9 : κ * kzP9 s = s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7)) + (s * (κ * (1 / 5)) + κ * (-1 / 3)) := by
    unfold kzP9; ring
  have kP2 : |S2 * a9 + a5 - κ * kzP9 s| ≤ 253 / 100 / 2 ^ 55 := by
    rw [hP9, show S2 * a9 + a5 - (s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7)) + (s * (κ * (1 / 5)) + κ * (-1 / 3))) =
      (S2 * a9 - s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7))) + (a5 - (s * (κ * (1 / 5)) + κ * (-1 / 3))) by ring]
    have := abs_add_le (S2 * a9 - s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7))) (a5 - (s * (κ * (1 / 5)) + κ * (-1 / 3)))
    linarith only [this, kP1, k5]
  have bP9 : |κ * kzP9 s| ≤ 33334 / 100000 := by
    have k1 : |s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7))| ≤ 1 / 16000 * (1 / 16000) * (1 / 7) := pm hss b9
    have k2 := abs_add_le (s * s * (s * (κ * (1 / 9)) + κ * (-1 / 7))) (s * (κ * (1 / 5)) + κ * (-1 / 3))
    rw [hP9]; linarith only [k1, k2, b5]
  have kP : |P - κ * kzP9 s| ≤ 1 / 2 ^ 53 := by
    rw [show P - κ * kzP9 s = (P - (S2 * a9 + a5)) + (S2 * a9 + a5 - κ * kzP9 s) by ring]
    have k1 := abs_add_le (P - (S2 * a9 + a5)) (S2 * a9 + a5 - κ * kzP9 s)
    have k2 := abs_le_of_sub kP2
    linarith only [k1, k2, eP, kP2, bP9]
  have bP : |P| ≤ 33335 / 100000 := by have := abs_le_of_sub kP; linarith only [this, bP9]
  -- `T` against `h·s`
  have ha0 := abs_nonneg h
  have hA : 0 ≤ |h| * s := mul_nonneg ha0 hs0
  have hhs : |h * s| = |h| * s := by rw [abs_mul, hsa]
  have t1 : |h * S - h * s| ≤ |h| * s * (1 / 9007199254740992) + 1 / 2 ^ 200 := by
    rw [show h * S - h * s = h * (S - s) by ring, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left eS ha0
    have k2 := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 1 / 2 ^ 200 by positivity)
    linarith only [k1, k2]
  have t2 : |T - h * s| ≤ |h| * s * (201 / 100 / 2 ^ 53) + 1 / 2 ^ 198 := by
    rw [show T - h * s = (T - h * S) + (h * S - h * s) by ring]
    have k1 := abs_add_le (T - h * S) (h * S - h * s)
    have k2 := abs_le_of_sub t1
    rw [hhs] at k2
    linarith only [k1, k2, eT, t1, hA]
  have t3 := err_mul t2 kP (X := |h| * s) (hhs.le) bP
  have t3' : |T * P - h * s * (κ * kzP9 s)| ≤ |h| * s * (168 / 100 / 2 ^ 53) + 1 / 2 ^ 198 := by
    linarith only [t3, hA]
  constructor
  · rw [show T * P - κ * (Real.arctan h - h) = (T * P - h * s * (κ * kzP9 s)) -
        κ * (Real.arctan h - (h + h * s * kzP9 s)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [t3', bκ hser le_rfl, hA]
  · have k := abs_le_of_sub t3'
    have k2 : |h * s * (κ * kzP9 s)| ≤ |h| * s * (33334 / 100000) := pm hhs.le bP9
    linarith only [k, k2, hA]

private theorem kz_w {v z : ℝ} (h : |v - z| ≤ u * |z| + η) :
    |v - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 65 :=
  (weaken_η h).trans (by linarith only [])

/-- `kz_polyS` with a rounder bound. -/
theorem kz_polyK {κ h S T S2 C3 C5 C7 C9 a9 a5 P : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hh : |h| ≤ 1 / 127)
    (hc3 : |C3 - κ * (-1 / 3)| ≤ 1 / 2 ^ 55) (hc5 : |C5 - κ * (1 / 5)| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - κ * (-1 / 7)| ≤ 1 / 2 ^ 55) (hc9 : |C9 - κ * (1 / 9)| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η) (eT : |T - h * S| ≤ u * |h * S| + η)
    (eS2 : |S2 - S * S| ≤ u * |S * S| + η)
    (e9 : |a9 - (S * C9 + C7)| ≤ u * |S * C9 + C7| + η)
    (e5 : |a5 - (S * C5 + C3)| ≤ u * |S * C5 + C3| + η)
    (eP : |P - (S2 * a9 + a5)| ≤ u * |S2 * a9 + a5| + η) :
    |T * P - κ * (Real.arctan h - h)| ≤ |h| * (h * h) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |T * P| ≤ |h| * (h * h) * (3335 / 10000) + 1 / 2 ^ 190 := by
  obtain ⟨h1, h2⟩ := kz_polyS hκ0 hκ1 hh hc3 hc5 hc7 hc9 eS eT eS2 (kz_w e9) (kz_w e5) (kz_w eP)
  exact ⟨h1.trans (by linarith only [mul_nonneg (abs_nonneg h) (mul_self_nonneg h)]), h2⟩

/-- **The polynomial**: `T·P` against `arctan h - h`. -/
theorem kz_poly {h S T S2 C3 C5 C7 C9 a9 a5 P : ℝ} (hh : |h| ≤ 1 / 127)
    (hc3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55) (hc9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η) (eT : |T - h * S| ≤ u * |h * S| + η)
    (eS2 : |S2 - S * S| ≤ u * |S * S| + η)
    (e9 : |a9 - (S * C9 + C7)| ≤ u * |S * C9 + C7| + η)
    (e5 : |a5 - (S * C5 + C3)| ≤ u * |S * C5 + C3| + η)
    (eP : |P - (S2 * a9 + a5)| ≤ u * |S2 * a9 + a5| + η) :
    |T * P - (Real.arctan h - h)| ≤ |h| * (h * h) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |T * P| ≤ |h| * (h * h) * (3335 / 10000) + 1 / 2 ^ 190 := by
  have := kz_polyK (κ := 1) (by norm_num) le_rfl hh (by rwa [one_mul]) (by rwa [one_mul])
    (by rwa [one_mul]) (by rwa [one_mul]) eS eT eS2 e9 e5 eP
  rwa [one_mul] at this

/-- **The error of the first stage**, on real numbers. -/
theorem kz_real {Q t Th Tl zh zl c S1 s2 r1 r2 L : ℝ} (hQ0 : 129 / 32768 ≤ Q)
    (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hzz : |zh + zl - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 97 + 1 / 2 ^ 160)
    (hc : |c - (Real.arctan zh - zh)| ≤ |zh| * (zh * zh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |zh| * (zh * zh) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : S1 + s2 = Th + zh) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e1 : |r1 - (zl + Tl)| ≤ u * |zl + Tl| + η) (e2 : |r2 - (c + r1)| ≤ u * |c + r1| + η)
    (e3 : |L - (r2 + s2)| ≤ u * |r2 + s2| + η) :
    |S1 + L - Real.arctan Q| ≤ 1 / 2 ^ 68 * Real.arctan Q ∧ |L| ≤ Real.arctan Q / 2 ^ 12 := by
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
  obtain ⟨-, hTh1, -, hz1, hA0, -⟩ := kx_pre hQ0 hQt hTab hTl hz
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  have ht0 : 0 < t := by have := (abs_le.1 hQt).2; linarith only [hq0, this]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  set H := (Q - t) / (1 + Q * t)
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t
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
  have hTlA : |Tl| ≤ A / 2 ^ 42 := by linarith only [hTl, hTh1, hA0]
  have ka := abs_add_le zl Tl
  have kb := abs_add_le c r1
  have kc := abs_add_le r2 s2
  have hr1 : |r1| ≤ A / 2 ^ 41 := by
    have := abs_le_of_sub e1; linarith only [this, ka, hzl, hTlA, hA0]
  have hr2 : |r2| ≤ A / 2 ^ 20 := by
    have := abs_le_of_sub e2; linarith only [this, kb, hcA, hr1, hA0]
  have hs2A : |s2| ≤ A / 2 ^ 42 := by linarith only [hs2, hA0]
  have hLA : |L| ≤ A / 2 ^ 18 := by
    have := abs_le_of_sub e3; linarith only [this, kc, hs2A, hr2, hA0]
  refine ⟨?_, by linarith only [hLA, hA0]⟩
  -- the perturbation of `arctan`
  have hzH : |zh - H| ≤ 1 / 2 ^ 40 := by linarith only [hz, hH1]
  have hX := kx_atan_pert hz1 (show |H| ≤ 1 / 250 by linarith only [hH1]) hzH
  have hθA : θ ≤ 8 / 5 := by
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.pi_lt_d2
    linarith only [h1, h2]
  have hθA' : θ ≤ 2 * A := by
    have k := abs_le.1 (Mathri.Real.abs_arctan_le H)
    linarith only [hsub, k.1, hHA', hA0]
  have e : S1 + L - A = (L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (zl + Tl)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh)) + (Real.arctan zh - Real.arctan H - (zh - H)) +
      (zh + zl - H) := by
    rw [hAd, show Real.arctan Q = θ + Real.arctan H by rw [← hsub]; ring]; linarith only [hs]
  rw [e]
  have k1 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (zl + Tl)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh)) + (Real.arctan zh - Real.arctan H - (zh - H))) (zh + zl - H)
  have k2 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (zl + Tl)) + (Th + Tl - θ) +
      (c - (Real.arctan zh - zh))) (Real.arctan zh - Real.arctan H - (zh - H))
  have k3 := abs_add_le ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (zl + Tl)) + (Th + Tl - θ))
      (c - (Real.arctan zh - zh))
  have k4 := abs_add4 (L - (r2 + s2)) (r2 - (c + r1)) (r1 - (zl + Tl)) (Th + Tl - θ)
  linarith only [k1, k2, k3, k4, ka, kb, kc, e1, e2, e3, hTab, hc, hX, hzz, hz, hz3, hs2A, hr2,
    hTlA, hr1, hzl, hcA, hHA', hA0, hθA']

/-- **The error below the table**, `Q ≤ 1/127`: `s = Q`, `L = RN(T·P)`. -/
theorem kz_real0 {Q c L : ℝ} (hQ0 : 1 / 2 ^ 28 ≤ Q) (hQ1 : Q ≤ 1 / 252)
    (hc : |c - (Real.arctan Q - Q)| ≤ |Q| * (Q * Q) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |Q| * (Q * Q) * (3335 / 10000) + 1 / 2 ^ 190)
    (e : |L - c| ≤ u * |c| + η) :
    |Q + L - Real.arctan Q| ≤ 1 / 2 ^ 64 * Real.arctan Q ∧ |L| ≤ Real.arctan Q / 2 ^ 8 ∧
      1 / 2 ^ 29 ≤ Real.arctan Q := by
  replace e := weaken_η e
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  rw [abs_of_pos hq0] at hc hcb
  have hqq : Q * Q ≤ 1 / 252 * (1 / 252) := mul_le_mul hQ1 hQ1 hq0.le (by norm_num)
  have h3 : Q * (Q * Q) ≤ Q * (1 / 252 * (1 / 252)) := mul_le_mul_of_nonneg_left hqq hq0.le
  have hA : Q * (99 / 100) ≤ Real.arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hqq, hq0]
  have hL := abs_le_of_sub e
  refine ⟨?_, by linarith only [hL, hcb, h3, hA, hQ0], by linarith only [hA, hQ0]⟩
  rw [show Q + L - Real.arctan Q = (L - c) + (c - (Real.arctan Q - Q)) by ring]
  have := abs_add_le (L - c) (c - (Real.arctan Q - Q))
  linarith only [this, e, hc, hcb, h3, hA, hQ0]

end Mathri.Atan
