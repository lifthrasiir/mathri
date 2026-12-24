/-
The error of the row kernel of `sin(π(j/64 + r))`, `|r| ≤ 2^-7 + 2^-16`: one polynomial of degree 7 in
`r` per `j`, evaluated by Estrin's scheme with FMAs (`Mathri.Sin.Row.ksin`, nine operations).

With `S = sin(πj/64)`, `C = cos(πj/64)` and `f = |sin(π(j/64 + r))|`, both `|S| ≤ 2.02f` and
`|πCr| ≤ 1.02f` (`parts_le`), at `j = 0 mod 64` too, where `S = 0`. So the roundings of `c0`, of
`c1` and of the last three FMAs cost about `6.1·2^-53·f`, all that is multiplied by `r²` almost
nothing, and the truncation `0.06·2^-53·f`: `|ksin - sin| ≤ 7·2^-53·f + 100η` (`row_err`).
-/
module

import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Sin.Row

/-- The Taylor coefficient `(-1)^(i/2)·π^i/i!·(S or C)`. -/
noncomputable def coef (S C : ℝ) : ℕ → ℝ
  | 0 => S
  | 1 => Real.pi * C
  | 2 => -(Real.pi ^ 2 / 2 * S)
  | 3 => -(Real.pi ^ 3 / 6 * C)
  | 4 => Real.pi ^ 4 / 24 * S
  | 5 => Real.pi ^ 5 / 120 * C
  | 6 => -(Real.pi ^ 6 / 720 * S)
  | 7 => -(Real.pi ^ 7 / 5040 * C)
  | _ => 0

theorem pi_sq_le : Real.pi ^ 2 ≤ 9.8697 := by
  have h := Real.pi_lt_d6; have h0 := Real.pi_pos
  nlinarith only [h, h0]

/-- The bound of `π|r|`. -/
theorem phi_le {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) : |Real.pi * r| ≤ 0.024593 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  calc Real.pi * |r| ≤ 3.141593 * (1 / 2 ^ 7 + 1 / 2 ^ 16) :=
        mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

/-- `|S|` and `|Cφ|` against `|sin(θ + φ)|`. -/
theorem parts_le' {S C φ : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 1.99 * |φ| ≤ |S|)
    (hφ : |φ| ≤ 0.024593) :
    |S| ≤ 2.02 * |S * Real.cos φ + C * Real.sin φ| ∧
      |C * φ| ≤ 1.02 * |S * Real.cos φ + C * Real.sin φ| := by
  have hC1 : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [h1, sq_nonneg S])
  have hφ0 := abs_nonneg φ
  have hq : φ ^ 2 ≤ 0.000605 := by rw [← sq_abs]; nlinarith only [hφ, hφ0]
  rcases hS with rfl | hS
  · have hC : |C| = 1 := by
      have : |C| ^ 2 = 1 := by rw [sq_abs]; linarith only [h1]
      nlinarith only [this, abs_nonneg C]
    have h := Mathri.Real.abs_sin_sub_self_le φ
    have h3 : |φ| ^ 3 / 6 ≤ 0.001 * |φ| := by
      rw [pow_succ, sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right hq hφ0, hφ0]
    have h4 : |φ| ≤ |Real.sin φ| + |Real.sin φ - φ| := by
      have := abs_sub_abs_le_abs_sub φ (Real.sin φ)
      rw [abs_sub_comm φ] at this; linarith only [this]
    rw [zero_mul, zero_add, abs_mul, abs_mul, hC, one_mul, one_mul, abs_zero]
    exact ⟨by positivity, by linarith only [h, h3, h4, hφ0]⟩
  · have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
    have hs : |C * Real.sin φ| ≤ |φ| := by
      rw [abs_mul]
      calc |C| * |Real.sin φ| ≤ 1 * |φ| :=
            mul_le_mul hC1 Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hc0 : 0 < Real.cos φ := by linarith only [hc, hq]
    have hA := abs_nonneg S
    have h5 : 0.9996 * |S| ≤ |S * Real.cos φ| := by
      rw [abs_mul, abs_of_pos hc0, mul_comm |S|]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc, hq]) hA
    have h6 := abs_sub_abs_le_abs_sub (S * Real.cos φ) (-(C * Real.sin φ))
    rw [abs_neg, sub_neg_eq_add] at h6
    have h7 : |C * φ| ≤ |φ| := by
      rw [abs_mul]; exact mul_le_of_le_one_left hφ0 hC1
    constructor <;> linarith only [h5, h6, hs, hS, hA, hφ0, h7]

theorem parts_le {S C φ : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.04906 ≤ |S|)
    (hφ : |φ| ≤ 0.024593) :
    |S| ≤ 2.02 * |S * Real.cos φ + C * Real.sin φ| ∧
      |C * φ| ≤ 1.02 * |S * Real.cos φ + C * Real.sin φ| :=
  parts_le' h1 (hS.imp_right fun h => by linarith only [h, hφ]) hφ

/-- The polynomial with exact coefficients, truncated from `sin(θ + φ)`. -/
private theorem trunc_le {S C φ : ℝ} (hφ : |φ| ≤ 0.024593) {f : ℝ} (hSf : |S| ≤ 2.02 * f)
    (hCf : |C * φ| ≤ 1.02 * f) :
    |(S * (1 - φ ^ 2 / 2 + φ ^ 4 / 24 - φ ^ 6 / 720) +
        C * φ * (1 - φ ^ 2 / 6 + φ ^ 4 / 120 - φ ^ 6 / 5040)) -
      (S * Real.cos φ + C * Real.sin φ)| ≤ 1 / 2 ^ 56 * f := by
  have hφ0 := abs_nonneg φ
  have hf : 0 ≤ f := by linarith only [hSf, abs_nonneg S]
  have hq : |φ| ^ 2 ≤ 0.000605 := by nlinarith only [hφ, hφ0]
  have hq8 : |φ| ^ 8 ≤ 1.35e-13 := by
    calc |φ| ^ 8 = (|φ| ^ 2) ^ 4 := by ring
      _ ≤ 0.000605 ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
      _ ≤ _ := by norm_num
  have hc := Mathri.Real.abs_cos_sub_taylor_le φ 7
  have hs := Mathri.Real.abs_sin_sub_taylor_le φ 8
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at hc
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial] at hc
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at hs
  have e1 : |S| * |Real.cos φ - (1 - φ ^ 2 / 2 + φ ^ 4 / 24 - φ ^ 6 / 720)| ≤
      2.02 * f * (1.35e-13 / 40320) := by
    refine mul_le_mul hSf ?_ (abs_nonneg _) (by positivity)
    refine le_trans (le_of_eq_of_le ?_ hc) (by linarith only [hq8])
    congr 1; ring
  have e2 : |C| * |Real.sin φ - φ * (1 - φ ^ 2 / 6 + φ ^ 4 / 120 - φ ^ 6 / 5040)| ≤
      1.02 * f * (1.35e-13 / 362880) := by
    calc _ ≤ |C| * (|φ| ^ 9 / 362880) := by
          refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hs) (abs_nonneg _)
          congr 1; ring
      _ = |C * φ| * (|φ| ^ 8 / 362880) := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul hCf (by linarith only [hq8]) (by positivity) (by positivity)
  have e3 := abs_add_le (S * ((1 - φ ^ 2 / 2 + φ ^ 4 / 24 - φ ^ 6 / 720) - Real.cos φ))
    (C * (φ * (1 - φ ^ 2 / 6 + φ ^ 4 / 120 - φ ^ 6 / 5040) - Real.sin φ))
  rw [abs_mul, abs_mul, abs_sub_comm _ (Real.cos φ), abs_sub_comm _ (Real.sin φ)] at e3
  refine le_trans (le_of_eq_of_le ?_ e3) ?_
  · congr 1; ring
  · linarith only [e1, e2, hf]

/-- A FMA of approximate operands: `X·Y + Z` bounded by `M·f`, `f, η ≤ 1`. -/
theorem step {x X y Y z Z w f η mx ex hx my ey hy ez hz M : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (pos : 0 ≤ mx ∧ 0 ≤ ex ∧ 0 ≤ hx ∧ 0 ≤ my ∧ 0 ≤ ey ∧ 0 ≤ hy)
    (hX : |X| ≤ mx * f) (hxX : |x - X| ≤ ex * f + hx * η) (hY : |Y| ≤ my)
    (hyY : |y - Y| ≤ ey + hy * η) (hzZ : |z - Z| ≤ ez * f + hz * η) (hM : |X * Y + Z| ≤ M * f)
    (hw : |w - (x * y + z)| ≤ 1 / 2 ^ 53 * |x * y + z| + η) :
    |w - (X * Y + Z)| ≤
      ((1 + 1 / 2 ^ 53) * (mx * ey + ex * my + ex * ey + ez) + 1 / 2 ^ 53 * M) * f +
      ((1 + 1 / 2 ^ 53) * (mx * hy + ex * hy + hx * my + hx * ey + hx * hy + hz) + 1) * η := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pos
  have hfη : f * η ≤ η := mul_le_of_le_one_left hη0 hf1
  have hηη : η * η ≤ η := mul_le_of_le_one_left hη0 hη1
  have a1 : |X * (y - Y)| ≤ mx * f * (ey + hy * η) := by
    rw [abs_mul]; exact mul_le_mul hX hyY (abs_nonneg _) (by positivity)
  have a2 : |(x - X) * Y| ≤ (ex * f + hx * η) * my := by
    rw [abs_mul]; exact mul_le_mul hxX hY (abs_nonneg _) (by positivity)
  have a3 : |(x - X) * (y - Y)| ≤ (ex * f + hx * η) * (ey + hy * η) := by
    rw [abs_mul]; exact mul_le_mul hxX hyY (abs_nonneg _) (by positivity)
  have b1 : mx * f * (ey + hy * η) ≤ mx * ey * f + mx * hy * η := by
    linarith only [mul_le_mul_of_nonneg_left hfη (mul_nonneg p1 p6)]
  have b3 : (ex * f + hx * η) * (ey + hy * η) ≤ ex * ey * f + (ex * hy + hx * ey + hx * hy) * η := by
    linarith only [mul_le_mul_of_nonneg_left hfη (mul_nonneg p2 p6),
      mul_le_mul_of_nonneg_left hηη (mul_nonneg p3 p6)]
  have e : |x * y + z - (X * Y + Z)| ≤ (mx * ey + ex * my + ex * ey + ez) * f +
      (mx * hy + ex * hy + hx * my + hx * ey + hx * hy + hz) * η := by
    have t1 := abs_add_le (X * (y - Y) + (x - X) * Y + (x - X) * (y - Y)) (z - Z)
    have t2 := abs_add_le (X * (y - Y) + (x - X) * Y) ((x - X) * (y - Y))
    have t3 := abs_add_le (X * (y - Y)) ((x - X) * Y)
    rw [show x * y + z - (X * Y + Z) =
      X * (y - Y) + (x - X) * Y + (x - X) * (y - Y) + (z - Z) by ring]
    linarith only [t1, t2, t3, a1, a2, a3, b1, b3, hzZ]
  have g1 := abs_add_le (w - (x * y + z)) (x * y + z - (X * Y + Z))
  have g2 := abs_add_le (x * y + z - (X * Y + Z)) (X * Y + Z)
  rw [show w - (x * y + z) + (x * y + z - (X * Y + Z)) = w - (X * Y + Z) by ring] at g1
  rw [show x * y + z - (X * Y + Z) + (X * Y + Z) = x * y + z by ring] at g2
  linarith only [g1, g2, e, hw, hM]

/-- The relative error of a coefficient, a little over half an ulp. -/
def εc : ℚ := 1001 / 1000 / 2 ^ 53

/-- `fma(b, r, a)` of two rounded coefficients. -/
theorem pair {a b A B r w f η m : ℝ} (ha : |a - A| ≤ εc * |A|) (hb : |b - B| ≤ εc * |B|)
    (hm : |A| + |B * r| ≤ m * f) (hw : |w - (b * r + a)| ≤ 1 / 2 ^ 53 * |b * r + a| + η) :
    |w - (B * r + A)| ≤ (1.0011 / 2 ^ 53) * m * f + 1 / 2 ^ 53 * |B * r + A| + η := by
  have hεc : ((εc : ℚ) : ℝ) = 1001 / 1000 / 2 ^ 53 := by norm_num [εc]
  rw [hεc] at ha hb
  have h1 : |(b - B) * r| ≤ 1001 / 1000 / 2 ^ 53 * |B * r| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h2 := abs_add_le ((b - B) * r) (a - A)
  rw [show (b - B) * r + (a - A) = b * r + a - (B * r + A) by ring] at h2
  have g1 := abs_add_le (w - (b * r + a)) (b * r + a - (B * r + A))
  have g2 := abs_add_le (b * r + a - (B * r + A)) (B * r + A)
  rw [show w - (b * r + a) + (b * r + a - (B * r + A)) = w - (B * r + A) by ring] at g1
  rw [show b * r + a - (B * r + A) + (B * r + A) = b * r + a by ring] at g2
  linarith only [g1, g2, h1, h2, ha, hm, hw, abs_nonneg A, abs_nonneg (B * r)]

/-- `fma(b, r, a)` of two rounded coefficients, by the bound `m·f` alone. -/
theorem pair' {a b A B r w f η m : ℝ} (ha : |a - A| ≤ εc * |A|) (hb : |b - B| ≤ εc * |B|)
    (hm : |A| + |B * r| ≤ m * f) (hw : |w - (b * r + a)| ≤ 1 / 2 ^ 53 * |b * r + a| + η) :
    |B * r + A| ≤ m * f ∧ |w - (B * r + A)| ≤ (2.0011 / 2 ^ 53 * m) * f + 1 * η := by
  have h := pair ha hb hm hw
  have h2 := abs_add_le (B * r) A
  exact ⟨by linarith only [h2, hm], by linarith only [h, h2, hm]⟩

/-- **The error of the nine operations** on real numbers: `c i` within `εc` of the coefficients, each
operation rounded with error `2^-53` relative and `η` absolute. -/
theorem row_err {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.04906 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 8, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 r4 p01 p23 p45 p67 lo hi y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 53 * |r * r| + η) (k4 : |r4 - r2 * r2| ≤ 1 / 2 ^ 53 * |r2 * r2| + η)
    (k01 : |p01 - (c 1 * r + c 0)| ≤ 1 / 2 ^ 53 * |c 1 * r + c 0| + η)
    (k23 : |p23 - (c 3 * r + c 2)| ≤ 1 / 2 ^ 53 * |c 3 * r + c 2| + η)
    (k45 : |p45 - (c 5 * r + c 4)| ≤ 1 / 2 ^ 53 * |c 5 * r + c 4| + η)
    (k67 : |p67 - (c 7 * r + c 6)| ≤ 1 / 2 ^ 53 * |c 7 * r + c 6| + η)
    (klo : |lo - (p23 * r2 + p01)| ≤ 1 / 2 ^ 53 * |p23 * r2 + p01| + η)
    (khi : |hi - (p67 * r2 + p45)| ≤ 1 / 2 ^ 53 * |p67 * r2 + p45| + η)
    (ky : |y - (hi * r4 + lo)| ≤ 1 / 2 ^ 53 * |hi * r4 + lo| + η) :
    |y - (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      7 / 2 ^ 53 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 100 * η := by
  have hφ := phi_le hr
  obtain ⟨hSf, hCf⟩ := parts_le h1 hS hφ
  have hf1 : |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith only [h1, Real.sin_sq_add_cos_sq (Real.pi * r),
      sq_nonneg (S * Real.sin (Real.pi * r) - C * Real.cos (Real.pi * r))]
  have hT := trunc_le hφ hSf hCf
  have hf0 := abs_nonneg (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))
  set F := S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)
  generalize hfF : |F| = f at *
  have hp2 := pi_sq_le
  have hp0 := sq_nonneg Real.pi
  have hp4 : Real.pi ^ 4 ≤ 97.411 := by
    calc Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      _ ≤ 9.8697 ^ 2 := pow_le_pow_left₀ hp0 hp2 2
      _ ≤ _ := by norm_num
  have hp6 : Real.pi ^ 6 ≤ 961.42 := by
    calc Real.pi ^ 6 = (Real.pi ^ 2) ^ 3 := by ring
      _ ≤ 9.8697 ^ 3 := pow_le_pow_left₀ hp0 hp2 3
      _ ≤ _ := by norm_num
  -- the sizes of the pairs
  have mul_f : ∀ {k K z m : ℝ}, 0 ≤ k → k ≤ K → |z| ≤ m * f → |k * z| ≤ K * (m * f) := by
    intro k K z m h0 hK hz
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hK hz (abs_nonneg _) (h0.trans hK)
  have m01 : |coef S C 0| + |coef S C 1 * r| ≤ 3.04 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf]
  have m23 : |coef S C 2| + |coef S C 3 * r| ≤ 12 * f := by
    simp only [coef]
    rw [show -(Real.pi ^ 3 / 6 * C) * r = -(Real.pi ^ 2 / 6 * (C * (Real.pi * r))) by ring,
      abs_neg, abs_neg]
    linarith only [mul_f (by positivity) (by linarith only [hp2] : Real.pi ^ 2 / 2 ≤ 4.935) hSf,
      mul_f (by positivity) (by linarith only [hp2] : Real.pi ^ 2 / 6 ≤ 1.645) hCf, hf0]
  have m45 : |coef S C 4| + |coef S C 5 * r| ≤ 10 * f := by
    simp only [coef]
    rw [show Real.pi ^ 5 / 120 * C * r = Real.pi ^ 4 / 120 * (C * (Real.pi * r)) by ring]
    linarith only [mul_f (by positivity) (by linarith only [hp4] : Real.pi ^ 4 / 24 ≤ 4.06) hSf,
      mul_f (by positivity) (by linarith only [hp4] : Real.pi ^ 4 / 120 ≤ 0.82) hCf, hf0]
  have m67 : |coef S C 6| + |coef S C 7 * r| ≤ 3 * f := by
    simp only [coef]
    rw [show -(Real.pi ^ 7 / 5040 * C) * r = -(Real.pi ^ 6 / 5040 * (C * (Real.pi * r))) by ring,
      abs_neg, abs_neg]
    linarith only [mul_f (by positivity) (by linarith only [hp6] : Real.pi ^ 6 / 720 ≤ 1.34) hSf,
      mul_f (by positivity) (by linarith only [hp6] : Real.pi ^ 6 / 5040 ≤ 0.2) hCf, hf0]
  have g01 := pair (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 k01
  obtain ⟨M23, g23⟩ := pair' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 k23
  obtain ⟨M45, g45⟩ := pair' (hc 4 (by norm_num)) (hc 5 (by norm_num)) m45 k45
  obtain ⟨M67, g67⟩ := pair' (hc 6 (by norm_num)) (hc 7 (by norm_num)) m67 k67
  clear hc k01 k23 k45 k67 m01 m23 m45 m67 mul_f
  -- the powers of `r`
  have hr0 := abs_nonneg r
  have R2 : |r * r| ≤ 6.2e-5 := by
    rw [abs_mul]
    calc |r| * |r| ≤ (1 / 2 ^ 7 + 1 / 2 ^ 16) * (1 / 2 ^ 7 + 1 / 2 ^ 16) :=
          mul_le_mul hr hr hr0 (by norm_num)
      _ ≤ _ := by norm_num
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 66 + 1 * η := by linarith only [k2, R2]
  have R4 : |r * r * (r * r)| ≤ 4e-9 := by
    rw [abs_mul]
    calc |r * r| * |r * r| ≤ 6.2e-5 * 6.2e-5 := mul_le_mul R2 R2 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have e4 : |r4 - r * r * (r * r)| ≤ 1 / 2 ^ 68 + 3 * η := by
    have h := step (x := r2) (X := r * r) (y := r2) (Y := r * r) (f := 1) (mx := 6.2e-5) (ex := 1 / 2 ^ 66) (hx := 1) (my := 6.2e-5)
      (ey := 1 / 2 ^ 66) (hy := 1) (z := 0) (Z := 0) (ez := 0) (hz := 0) (M := 4e-9) (w := r4)
      zero_le_one le_rfl hη0 hη1 (by norm_num) (by linarith only [R2]) (by linarith only [e2]) R2 e2
      (by simp) (by rw [add_zero]; linarith only [R4]) (by rw [add_zero]; exact k4)
    rw [add_zero] at h
    refine h.trans ?_
    norm_num
    linarith only [hη0]
  -- the two halves
  have hP : |coef S C 1 * r + coef S C 0| ≤ 3.04 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf, abs_add_le (C * (Real.pi * r)) S]
  set P01 := coef S C 1 * r + coef S C 0 with hP01
  set P23 := coef S C 3 * r + coef S C 2 with hP23
  set P45 := coef S C 5 * r + coef S C 4 with hP45
  set P67 := coef S C 7 * r + coef S C 6 with hP67
  have hF : |P67 * (r * r) * (r * r * (r * r)) + P45 * (r * r * (r * r)) + P23 * (r * r) + P01 - F| ≤
      1 / 2 ^ 56 * f := by
    refine le_of_eq_of_le ?_ hT
    congr 1; simp only [hP01, hP23, hP45, hP67, coef]; ring
  have T1 : |P23 * (r * r)| ≤ 0.00075 * f := by
    rw [abs_mul]
    linarith only [mul_le_mul M23 R2 (abs_nonneg _) (by positivity), hf0]
  have T3 : |P67 * (r * r)| ≤ 0.0002 * f := by
    rw [abs_mul]
    linarith only [mul_le_mul M67 R2 (abs_nonneg _) (by positivity), hf0]
  have MH : |P67 * (r * r) + P45| ≤ 11 * f := by
    linarith only [abs_add_le (P67 * (r * r)) P45, T3, M45, hf0]
  have T2 : |(P67 * (r * r) + P45) * (r * r * (r * r))| ≤ 1e-6 * f := by
    rw [abs_mul]
    linarith only [mul_le_mul MH R4 (abs_nonneg _) (by positivity), hf0]
  -- each partial sum is close to `F`
  have hFe := abs_sub_abs_le_abs_sub (P67 * (r * r) * (r * r * (r * r)) + P45 * (r * r * (r * r)) +
    P23 * (r * r) + P01) F
  have d1 := abs_sub_abs_le_abs_sub ((P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01))
    ((P67 * (r * r) + P45) * (r * r * (r * r)))
  have d2 := abs_sub_abs_le_abs_sub P01 (-(P23 * (r * r)))
  have hs : (P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01) =
      P67 * (r * r) * (r * r * (r * r)) + P45 * (r * r * (r * r)) + P23 * (r * r) + P01 := by ring
  rw [← hs] at hFe hF
  have MY : |(P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01)| ≤ 1.0001 * f := by
    linarith only [hFe, hF, hfF, hf0]
  have ML : |P23 * (r * r) + P01| ≤ 1.0001 * f := by
    have a := abs_sub ((P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01))
      ((P67 * (r * r) + P45) * (r * r * (r * r)))
    rw [add_sub_cancel_left] at a
    linarith only [a, hFe, hF, hfF, hf0, T2]
  have M01 : |P01| ≤ 1.001 * f := by
    have a := abs_sub (P23 * (r * r) + P01) (P23 * (r * r))
    rw [add_sub_cancel_left] at a
    linarith only [a, ML, T1, hf0]
  have g01' : |p01 - P01| ≤ 4.05 / 2 ^ 53 * f + 1 * η := by linarith only [g01, M01, hf0]
  have glo := step hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01' ML klo
  have ghi := step hf0 hf1 hη0 hη1 (by norm_num) M67 g67 R2 e2 g45 MH khi
  have glo' : |lo - (P23 * (r * r) + P01)| ≤ 5.1 / 2 ^ 53 * f + 20 * η :=
    glo.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num) hη0))
  have ghi' : |hi - (P67 * (r * r) + P45)| ≤ 40 / 2 ^ 53 * f + 10 * η :=
    ghi.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num) hη0))
  have gy := step hf0 hf1 hη0 hη1 (by norm_num) MH ghi' R4 e4 glo' MY ky
  have gy' := gy.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num : _ ≤ (6.5 / 2 ^ 53 : ℝ)) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (100 : ℝ)) hη0))
  have b := abs_sub_le y ((P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01)) F
  linarith only [b, gy', hF, hf0]

end Mathri.Sin.Row
