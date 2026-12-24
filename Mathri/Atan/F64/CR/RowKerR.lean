/-
The table kernel of the two-stage binary64 `asin`, `acos`, `asinpi`, `acospi` on real numbers. With a
row `c₀ … c₇` of `κ·S`, `S(w) = arcsin(√w)/√w` (`κ = 1` or `1/π`), the errors in units of `2^-61·κ`,
`q = 0.2156·κ ≥ |c₂ + t·(…)|`:

* `rk_poly`: `c₀ + fl`, `fl = RN(t·P + c₁)`, is within `0.958 + 0.217·δ₁` of `κ·S(w)`, where the
  computed `t` is within `δ₁·2^-61` of `w - j/128`;
* `rk_sum`: `s + L`, with `(s, e) = Fast2Sum(C, m·c₀)` and
  `L = RN(m·fl + RN(RN(Cl + e) + RN(ml·c₀ + pl)))`, is within `1.4·|M|` (times `2^-61·κ`) of
  `C + M·κ·S(w)`, where `m + ml ≈ M` and `|ml| ≤ δ₂·2^-53·|M|`, `δ₁ + δ₂ ≤ 1`: `t` is exact from `1/2`
  up, and `ml = 0` below.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

open Mathri.F64

set_option exponentiation.threshold 2000

/-- A rounding of a value below `κ·b`. -/
private theorem rk_rnd {κ x z b : ℝ} (hκ : 3 / 10 ≤ κ) (h : |x - z| ≤ u * |z| + η)
    (hz : |z| ≤ κ * b) :
    |x - z| ≤ κ * (b / 2 ^ 53 + 1 / 2 ^ 190) ∧ |x| ≤ κ * (b * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 190) := by
  replace h := weaken_η h
  have := abs_le_of_sub h
  constructor <;> linarith only [h, hz, hκ, this]

/-- The polynomial `c₂ + t·(c₃ + …)` at two near points, times `t`. -/
private theorem rk_lip {c2 c3 c4 c5 c6 c7 t T d D : ℝ} (ht : |t| ≤ 1 / 2 ^ 8) (hT : |T| ≤ 1 / 2 ^ 8)
    (b4 : |c4| ≤ 1) (b5 : |c5| ≤ 1) (b6 : |c6| ≤ 1) (b7 : |c7| ≤ 1)
    (hd : |c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ d) (hD : |t - T| ≤ D) :
    |t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
      T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7)))))| ≤ D * d := by
  have hh : (0 : ℝ) ≤ 1 / 2 ^ 8 := by positivity
  have s2 : |t ^ 2 + t * T + T ^ 2| ≤ 3 * (1 / 2 ^ 8 * (1 / 2 ^ 8)) := by
    have k1 := pm ht ht; have k2 := pm ht hT; have k3 := pm hT hT
    have := abs_add_three (t * t) (t * T) (T * T)
    rw [sq, sq]; linarith only [this, k1, k2, k3]
  have s3 : |t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3| ≤ 4 * (1 / 2 ^ 8 * (1 / 2 ^ 8 * (1 / 2 ^ 8))) := by
    rw [show t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3 =
      t * (t * t) + t * (t * T) + t * (T * T) + T * (T * T) by ring]
    have := abs_add4 (t * (t * t)) (t * (t * T)) (t * (T * T)) (T * (T * T))
    linarith only [this, pm ht (pm ht ht), pm ht (pm ht hT), pm ht (pm hT hT), pm hT (pm hT hT)]
  have s4 : |t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4| ≤ 1 / 2 ^ 20 := by
    rw [show t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4 =
      t * (t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3) + T * (T * (T * T)) by ring]
    have := abs_add_le (t * (t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3)) (T * (T * (T * T)))
    linarith only [this, pm ht s3, pm hT (pm hT (pm hT hT))]
  have s5 : |t ^ 5 + t ^ 4 * T + t ^ 3 * T ^ 2 + t ^ 2 * T ^ 3 + t * T ^ 4 + T ^ 5| ≤ 1 / 2 ^ 20 := by
    rw [show t ^ 5 + t ^ 4 * T + t ^ 3 * T ^ 2 + t ^ 2 * T ^ 3 + t * T ^ 4 + T ^ 5 =
      t * (t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4) + T * (T * (T * (T * T))) by ring]
    have := abs_add_le (t * (t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4))
      (T * (T * (T * (T * T))))
    linarith only [this, pm ht s4, pm hT (pm hT (pm hT (pm hT hT)))]
  rw [show t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
      T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7))))) =
    (t - T) * (c2 + c3 * (t + T) + (c4 * (t ^ 2 + t * T + T ^ 2) +
      c5 * (t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3) +
      c6 * (t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4) +
      c7 * (t ^ 5 + t ^ 4 * T + t ^ 3 * T ^ 2 + t ^ 2 * T ^ 3 + t * T ^ 4 + T ^ 5))) by ring]
  refine pm hD (le_trans ?_ hd)
  have k1 := abs_add4 (c4 * (t ^ 2 + t * T + T ^ 2)) (c5 * (t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3))
    (c6 * (t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4))
    (c7 * (t ^ 5 + t ^ 4 * T + t ^ 3 * T ^ 2 + t ^ 2 * T ^ 3 + t * T ^ 4 + T ^ 5))
  have k2 : |c3 * (t + T)| ≤ |c3| * (1 / 2 ^ 7) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_add_le t T; linarith only [this, ht, hT]
  have k3 := abs_add_three c2 (c3 * (t + T)) (c4 * (t ^ 2 + t * T + T ^ 2) +
      c5 * (t ^ 3 + t ^ 2 * T + t * T ^ 2 + T ^ 3) +
      c6 * (t ^ 4 + t ^ 3 * T + t ^ 2 * T ^ 2 + t * T ^ 3 + T ^ 4) +
      c7 * (t ^ 5 + t ^ 4 * T + t ^ 3 * T ^ 2 + t ^ 2 * T ^ 3 + t * T ^ 4 + T ^ 5))
  linarith only [k1, k2, k3, pm b4 s2, pm b5 s3, pm b6 s4, pm b7 s5]

/-- **The polynomial with its roundings.** -/
theorem rk_poly {κ c0 c1 c2 c3 c4 c5 c6 c7 q d t T V δ t2 a76 a54 X Y P fl : ℝ}
    (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1) (hq : q ≤ 2156 / 10000 * κ) (hd : d ≤ 2170 / 10000 * κ)
    (b1 : |c1| ≤ 1 / 2 ^ 53) (b4 : |c4| ≤ q) (b5 : |c5| ≤ q) (b6 : |c6| ≤ q)
    (b7 : |c7| ≤ q) (hQ : |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ q)
    (hD : |c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ d)
    (ht : |t| ≤ 1 / 2 ^ 8) (hT : |T| ≤ 1 / 2 ^ 8)
    (htT : |t - T| ≤ δ / 2 ^ 61 + 1 / 2 ^ 190)
    (hV : |V - (c0 + c1 + T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7))))))| ≤
      κ * (31 / 100 / 2 ^ 61))
    (e2 : |t2 - t * t| ≤ u * |t * t| + η) (e76 : |a76 - (t * c7 + c6)| ≤ u * |t * c7 + c6| + η)
    (e54 : |a54 - (t * c5 + c4)| ≤ u * |t * c5 + c4| + η)
    (eX : |X - (t2 * a76 + a54)| ≤ u * |t2 * a76 + a54| + η)
    (eY : |Y - (t * c3 + c2)| ≤ u * |t * c3 + c2| + η)
    (eP : |P - (t2 * X + Y)| ≤ u * |t2 * X + Y| + η) (ef : |fl - (t * P + c1)| ≤ u * |t * P + c1| + η) :
    |c0 + fl - V| ≤ κ * ((958 / 1000 + 217 / 1000 * δ) / 2 ^ 61) ∧ |fl| ≤ κ * (1 / 2 ^ 10) := by
  have hq1 : q ≤ 1 := by linarith only [hq, hκ1]
  have htt := pm ht ht
  replace e2 := weaken_η e2
  have e2' : |t2 - t * t| ≤ 1 / 2 ^ 68 := by linarith only [e2, htt]
  have b2 : |t2| ≤ 1001 / 1000 / 2 ^ 16 := by have := abs_le_of_sub e2'; linarith only [this, htt]
  -- the tail
  have k76 : |t * c7 + c6| ≤ κ * (22 / 100) := by
    have := abs_add_le (t * c7) c6; linarith only [this, pm ht b7, b6, hq, hκ0]
  have k54 : |t * c5 + c4| ≤ κ * (22 / 100) := by
    have := abs_add_le (t * c5) c4; linarith only [this, pm ht b5, b4, hq, hκ0]
  obtain ⟨e76', b76⟩ := rk_rnd hκ0 e76 k76
  obtain ⟨e54', b54⟩ := rk_rnd hκ0 e54 k54
  have m1 := err_mul e2' e76' htt b76
  have kX : |t2 * a76 + a54| ≤ κ * (221 / 1000) := by
    have := abs_add_le (t2 * a76) a54; linarith only [this, pm b2 b76, b54, hκ0]
  obtain ⟨eX', bX⟩ := rk_rnd hκ0 eX kX
  have xX : |X - (t * c5 + c4 + t * t * (t * c7 + c6))| ≤ κ * (1 / 2 ^ 53) := by
    rw [show X - (t * c5 + c4 + t * t * (t * c7 + c6)) = (X - (t2 * a76 + a54)) +
      (a54 - (t * c5 + c4)) + (t2 * a76 - t * t * (t * c7 + c6)) by ring]
    have := abs_add_three (X - (t2 * a76 + a54)) (a54 - (t * c5 + c4))
      (t2 * a76 - t * t * (t * c7 + c6))
    linarith only [this, eX', e54', m1, hκ0]
  -- the head
  have bc2 : |t * c3 + c2| ≤ q - 1 / 2 ^ 15 := by
    have h1 := abs_add_le (t * c3) c2
    have h2 : |t * c3| ≤ 1 / 2 ^ 8 * |c3| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    linarith only [h1, h2, hQ]
  replace eY := weaken_η eY
  have m2 := err_mul e2' xX htt bX
  have kP : |t2 * X + Y| ≤ q := by
    have h1 := abs_add_le (t2 * X) Y
    have h2 := abs_le_of_sub eY
    linarith only [h1, h2, pm b2 bX, bc2, hq1, hκ1]
  replace eP := weaken_η eP
  have xP : |P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))| ≤
      κ * (4313 / 10000 / 2 ^ 53) := by
    rw [show P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) =
      (P - (t2 * X + Y)) + (Y - (t * c3 + c2)) +
      (t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6))) by ring]
    have := abs_add_three (P - (t2 * X + Y)) (Y - (t * c3 + c2))
      (t2 * X - t * t * (t * c5 + c4 + t * t * (t * c7 + c6)))
    linarith only [this, eP, eY, m2, kP, bc2, hq, hκ0]
  have bP : |P| ≤ κ * (21561 / 100000) := by
    have := abs_le_of_sub eP; linarith only [this, kP, hq, hκ0]
  -- `fl`
  have kf : |t * P + c1| ≤ κ * (21562 / 100000 / 2 ^ 8) := by
    have := abs_add_le (t * P) c1; linarith only [this, pm ht bP, b1, hκ0]
  obtain ⟨ef', bf⟩ := rk_rnd hκ0 ef kf
  refine ⟨?_, by linarith only [bf, hκ0]⟩
  have hl := rk_lip (D := δ / 2 ^ 61 + 1 / 2 ^ 190) ht hT (b4.trans hq1) (b5.trans hq1)
    (b6.trans hq1) (b7.trans hq1) (hD.trans hd) htT
  have hl' : (δ / 2 ^ 61 + 1 / 2 ^ 190) * (2170 / 10000 * κ) ≤
      κ * (217 / 1000 * δ / 2 ^ 61) + 1 / 2 ^ 190 := by linarith only [hκ1]
  rw [show c0 + fl - V = (fl - (t * P + c1)) +
      t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) +
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7)))))) -
      (V - (c0 + c1 + T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7))))))) by ring]
  have h1 := abs_sub ((fl - (t * P + c1)) +
      t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) +
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7)))))))
      (V - (c0 + c1 + T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7)))))))
  have h2 := abs_add_three (fl - (t * P + c1))
      (t * (P - (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))))
      (t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))) -
        T * (c2 + T * (c3 + T * (c4 + T * (c5 + T * (c6 + T * c7))))))
  linarith only [h1, h2, ef', pm ht xP, hl, hl', hV, hκ0]

/-- **The sum**: `s + L` against `Cs + M·V`. The constant `C + Cl` is `0`, or `ω = 1` lets the errors
of a constant near `1` through. -/
theorem rk_sum {κ c0 V fl δ1 δ2 ω C Cl Cs M m ml ph pl s e g1 g2 g L : ℝ}
    (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1) (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 21 / 20)
    (hδ1 : 0 ≤ δ1) (hδ2 : 0 ≤ δ2) (hδ : δ1 + δ2 ≤ 1) (hω : 0 ≤ ω)
    (hp : |c0 + fl - V| ≤ κ * ((958 / 1000 + 217 / 1000 * δ1) / 2 ^ 61))
    (hfl : |fl| ≤ κ * (1 / 2 ^ 10)) (hfl2 : |fl| ≤ κ * (21563 / 100000 / 2 ^ 8))
    (hm : |m + ml - M| ≤ |M| / 2 ^ 100 + 1 / 2 ^ 190)
    (hml : |ml| ≤ δ2 * (|M| * (1001 / 1000 / 2 ^ 53)) + 1 / 2 ^ 190)
    (hC : |C + Cl - Cs| ≤ ω / 2 ^ 90) (hCl : |Cl| ≤ ω / 2 ^ 50) (he : |e| ≤ ω / 2 ^ 50)
    (hs : s + e = C + ph) (eph : |ph - m * c0| ≤ u * |m * c0| + η)
    (epl : |pl - (m * c0 - ph)| ≤ u * |m * c0 - ph| + η)
    (e1 : |g1 - (Cl + e)| ≤ u * |Cl + e| + η) (e2 : |g2 - (ml * c0 + pl)| ≤ u * |ml * c0 + pl| + η)
    (eg : |g - (g1 + g2)| ≤ u * |g1 + g2| + η) (eL : |L - (m * fl + g)| ≤ u * |m * fl + g| + η) :
    |s + L - (Cs + M * V)| ≤ κ * |M| * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180 ∧
      |L| ≤ |M| / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180 := by
  replace eph := weaken_η eph; replace epl := weaken_η epl; replace e1 := weaken_η e1
  replace e2 := weaken_η e2; replace eg := weaken_η eg; replace eL := weaken_η eL
  have hMa := abs_nonneg M
  have hδ2' : δ2 * |M| ≤ |M| := by
    have : δ2 ≤ 1 := by linarith only [hδ, hδ1]
    exact mul_le_of_le_one_left hMa this
  have hml' : |ml| ≤ |M| / 2 ^ 52 + 1 / 2 ^ 190 := by linarith only [hml, hδ2', hMa]
  have hc0a : |c0| ≤ 21 / 20 := by rw [abs_of_nonneg hc0]; exact hc1
  have hma : |m| ≤ |M| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 189 := by
    have h1 := abs_sub_abs_le_abs_sub m (M - ml)
    rw [show m - (M - ml) = m + ml - M by ring] at h1
    have h2 := abs_sub M ml
    linarith only [h1, h2, hm, hml', hMa]
  have k1 : |m * c0| ≤ |M| * (107 / 100) + 1 / 2 ^ 188 := by
    have := pm hma hc0a; linarith only [this, hMa]
  have k2 : |pl - (m * c0 - ph)| ≤ |M| / 2 ^ 104 + 1 / 2 ^ 189 := by
    rw [abs_sub_comm] at eph; linarith only [epl, eph, k1, hMa]
  have k3 : |pl| ≤ |M| / 2 ^ 52 + 1 / 2 ^ 188 := by
    have := abs_le_of_sub k2; rw [abs_sub_comm] at eph; linarith only [this, eph, k1, hMa]
  have k4 : |ml * c0| ≤ |M| / 2 ^ 51 + 1 / 2 ^ 189 := by
    have := pm hml' hc0a; linarith only [this, hMa]
  have k5 := abs_add_le (ml * c0) pl
  have k6 := abs_add_le Cl e
  have b1 : |g1| ≤ ω / 2 ^ 48 + 1 / 2 ^ 199 := by
    have := abs_le_of_sub e1; linarith only [this, k6, hCl, he, hω]
  have b2 : |g2| ≤ |M| / 2 ^ 50 + 1 / 2 ^ 186 := by
    have := abs_le_of_sub e2; linarith only [this, k5, k4, k3, hMa]
  have k7 := abs_add_le g1 g2
  have bg : |g| ≤ |M| / 2 ^ 49 + ω / 2 ^ 47 + 1 / 2 ^ 185 := by
    have := abs_le_of_sub eg; linarith only [this, k7, b1, b2, hMa, hω]
  have k8 : |m * fl| ≤ κ * |M| * (21564 / 100000 / 2 ^ 8) + 1 / 2 ^ 188 := by
    have h1 := mul_le_mul hma hfl2 (abs_nonneg _) (by positivity)
    rw [abs_mul]
    have h2 : 0 ≤ κ * |M| := mul_nonneg (by linarith only [hκ0]) hMa
    linarith only [h1, h2, hκ1]
  have k9 := abs_add_le (m * fl) g
  have hκM : 3 / 10 * |M| ≤ κ * |M| := mul_le_mul_of_nonneg_right hκ0 hMa
  have hκM1 : κ * |M| ≤ |M| := mul_le_of_le_one_left hMa hκ1
  refine ⟨?_, ?_⟩
  swap
  · have := abs_le_of_sub eL
    have k8' : |m * fl| ≤ |M| * (1001 / 1000 / 2 ^ 10) + 1 / 2 ^ 188 := by
      have h1 := mul_le_mul hma hfl (abs_nonneg _) (by positivity)
      rw [abs_mul]; linarith only [h1, hκM1, hκ1, hMa]
    linarith only [this, k9, k8', bg, hMa, hω]
  -- the products
  have p1 : |M * (c0 + fl - V)| ≤ |M| * (κ * ((958 / 1000 + 217 / 1000 * δ1) / 2 ^ 61)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp hMa
  have p2 : |ml * fl| ≤ κ * |M| * δ2 * (2159 / 10000 / 2 ^ 61) + 1 / 2 ^ 188 := by
    have h1 := mul_le_mul hml hfl2 (abs_nonneg _) (by positivity)
    rw [abs_mul]
    have h2 : 0 ≤ κ * |M| * δ2 := mul_nonneg (mul_nonneg (by linarith only [hκ0]) hMa) hδ2
    linarith only [h1, h2, hκ1]
  have hcf : |c0 + fl| ≤ 2 := by
    have := abs_add_le c0 fl; linarith only [this, hc0a, hfl, hκ1]
  have p3 : |(m + ml - M) * (c0 + fl)| ≤ (|M| / 2 ^ 100 + 1 / 2 ^ 190) * 2 := pm hm hcf
  have hb : κ * |M| * δ1 * (217 / 1000) + κ * |M| * δ2 * (2159 / 10000) ≤ κ * |M| * (217 / 1000) := by
    have h2 : 0 ≤ κ * |M| := mul_nonneg (by linarith only [hκ0]) hMa
    have h3 := mul_le_mul_of_nonneg_left hδ h2
    have h4 := mul_nonneg h2 hδ2
    linarith only [h3, h4]
  rw [show s + L - (Cs + M * V) = ((L - (m * fl + g)) + (g - (g1 + g2)) + (g1 - (Cl + e)) +
      (g2 - (ml * c0 + pl))) + ((pl - (m * c0 - ph)) + (C + Cl - Cs) + M * (c0 + fl - V) +
      (m + ml - M) * (c0 + fl)) - ml * fl by linear_combination hs]
  have t1 := abs_sub (((L - (m * fl + g)) + (g - (g1 + g2)) + (g1 - (Cl + e)) +
      (g2 - (ml * c0 + pl))) + ((pl - (m * c0 - ph)) + (C + Cl - Cs) + M * (c0 + fl - V) +
      (m + ml - M) * (c0 + fl))) (ml * fl)
  have t2 := abs_add_le ((L - (m * fl + g)) + (g - (g1 + g2)) + (g1 - (Cl + e)) +
      (g2 - (ml * c0 + pl))) ((pl - (m * c0 - ph)) + (C + Cl - Cs) + M * (c0 + fl - V) +
      (m + ml - M) * (c0 + fl))
  have t3 := abs_add4 (L - (m * fl + g)) (g - (g1 + g2)) (g1 - (Cl + e)) (g2 - (ml * c0 + pl))
  have t4 := abs_add4 (pl - (m * c0 - ph)) (C + Cl - Cs) (M * (c0 + fl - V))
    ((m + ml - M) * (c0 + fl))
  linarith only [t1, t2, t3, t4, eL, eg, e1, e2, k2, k3, k4, k5, k6, k7, k8, k9, b1, b2, bg, hC, hCl,
    he, p1, p2, p3, hb, hκM, hMa, hω]

end Mathri.Atan
