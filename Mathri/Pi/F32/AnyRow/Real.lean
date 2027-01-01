/-
The row kernels of `sinpif`, `cospif` and `tanpif` in every rounding mode, on real numbers: the bounds of
`Mathri.Sin.Row`, `Mathri.Tan.Row` and `Mathri.Pi.RowLow` with `2^-52` in place of `2^-53` for the error
of an operation. The coefficients are rounded to nearest as there, and the reduction
(`Mathri.F32.near_spec`) leaves the same `|r|`, so the kernel of `sinpi` and `cospi` stays within
`10·2^-53` of the value, relatively (`row_errM`), and each cubic of `tanpi` within `17·2^-53`
(`cub_errM`).
-/
module

public import Mathri.Sin.F32.CR.RowKernel
public import Mathri.Tan.F32.CR.RowKernel
public import Mathri.Pi.F32.RowReal
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.F64.Err
import Mathri.Pi.F64.TauReal

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.F64

/-! ## `sinpi`, `cospi` -/

section
open Mathri.Sin.Row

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
theorem stepM {x X y Y z Z w f η mx ex hx my ey hy ez hz M : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (pos : 0 ≤ mx ∧ 0 ≤ ex ∧ 0 ≤ hx ∧ 0 ≤ my ∧ 0 ≤ ey ∧ 0 ≤ hy)
    (hX : |X| ≤ mx * f) (hxX : |x - X| ≤ ex * f + hx * η) (hY : |Y| ≤ my)
    (hyY : |y - Y| ≤ ey + hy * η) (hzZ : |z - Z| ≤ ez * f + hz * η) (hM : |X * Y + Z| ≤ M * f)
    (hw : |w - (x * y + z)| ≤ 1 / 2 ^ 52 * |x * y + z| + η) :
    |w - (X * Y + Z)| ≤
      ((1 + 1 / 2 ^ 52) * (mx * ey + ex * my + ex * ey + ez) + 1 / 2 ^ 52 * M) * f +
      ((1 + 1 / 2 ^ 52) * (mx * hy + ex * hy + hx * my + hx * ey + hx * hy + hz) + 1) * η := by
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

/-- `fma(b, r, a)` of two rounded coefficients. -/
theorem pairM {a b A B r w f η m : ℝ} (ha : |a - A| ≤ εc * |A|) (hb : |b - B| ≤ εc * |B|)
    (hm : |A| + |B * r| ≤ m * f) (hw : |w - (b * r + a)| ≤ 1 / 2 ^ 52 * |b * r + a| + η) :
    |w - (B * r + A)| ≤ (1.0011 / 2 ^ 53) * m * f + 1 / 2 ^ 52 * |B * r + A| + η := by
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
theorem pairM' {a b A B r w f η m : ℝ} (ha : |a - A| ≤ εc * |A|) (hb : |b - B| ≤ εc * |B|)
    (hm : |A| + |B * r| ≤ m * f) (hw : |w - (b * r + a)| ≤ 1 / 2 ^ 52 * |b * r + a| + η) :
    |B * r + A| ≤ m * f ∧ |w - (B * r + A)| ≤ (3.0011 / 2 ^ 53 * m) * f + 1 * η := by
  have h := pairM ha hb hm hw
  have h2 := abs_add_le (B * r) A
  exact ⟨by linarith only [h2, hm], by linarith only [h, h2, hm]⟩

/-- **The error of the nine operations** on real numbers: `c i` within `εc` of the coefficients, each
operation rounded with error `2^-52` relative and `η` absolute. -/
theorem row_errM {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.04906 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 8, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 r4 p01 p23 p45 p67 lo hi y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + η) (k4 : |r4 - r2 * r2| ≤ 1 / 2 ^ 52 * |r2 * r2| + η)
    (k01 : |p01 - (c 1 * r + c 0)| ≤ 1 / 2 ^ 52 * |c 1 * r + c 0| + η)
    (k23 : |p23 - (c 3 * r + c 2)| ≤ 1 / 2 ^ 52 * |c 3 * r + c 2| + η)
    (k45 : |p45 - (c 5 * r + c 4)| ≤ 1 / 2 ^ 52 * |c 5 * r + c 4| + η)
    (k67 : |p67 - (c 7 * r + c 6)| ≤ 1 / 2 ^ 52 * |c 7 * r + c 6| + η)
    (klo : |lo - (p23 * r2 + p01)| ≤ 1 / 2 ^ 52 * |p23 * r2 + p01| + η)
    (khi : |hi - (p67 * r2 + p45)| ≤ 1 / 2 ^ 52 * |p67 * r2 + p45| + η)
    (ky : |y - (hi * r4 + lo)| ≤ 1 / 2 ^ 52 * |hi * r4 + lo| + η) :
    |y - (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      10 / 2 ^ 53 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 100 * η := by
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
  have g01 := pairM (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 k01
  obtain ⟨M23, g23⟩ := pairM' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 k23
  obtain ⟨M45, g45⟩ := pairM' (hc 4 (by norm_num)) (hc 5 (by norm_num)) m45 k45
  obtain ⟨M67, g67⟩ := pairM' (hc 6 (by norm_num)) (hc 7 (by norm_num)) m67 k67
  clear hc k01 k23 k45 k67 m01 m23 m45 m67 mul_f
  -- the powers of `r`
  have hr0 := abs_nonneg r
  have R2 : |r * r| ≤ 6.2e-5 := by
    rw [abs_mul]
    calc |r| * |r| ≤ (1 / 2 ^ 7 + 1 / 2 ^ 16) * (1 / 2 ^ 7 + 1 / 2 ^ 16) :=
          mul_le_mul hr hr hr0 (by norm_num)
      _ ≤ _ := by norm_num
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 65 + 1 * η := by linarith only [k2, R2]
  have R4 : |r * r * (r * r)| ≤ 4e-9 := by
    rw [abs_mul]
    calc |r * r| * |r * r| ≤ 6.2e-5 * 6.2e-5 := mul_le_mul R2 R2 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have e4 : |r4 - r * r * (r * r)| ≤ 1 / 2 ^ 67 + 3 * η := by
    have h := stepM (x := r2) (X := r * r) (y := r2) (Y := r * r) (f := 1) (mx := 6.2e-5) (ex := 1 / 2 ^ 65) (hx := 1) (my := 6.2e-5)
      (ey := 1 / 2 ^ 65) (hy := 1) (z := 0) (Z := 0) (ez := 0) (hz := 0) (M := 4e-9) (w := r4)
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
  have g01' : |p01 - P01| ≤ 5.06 / 2 ^ 53 * f + 1 * η := by linarith only [g01, M01, hf0]
  have glo := stepM hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01' ML klo
  have ghi := stepM hf0 hf1 hη0 hη1 (by norm_num) M67 g67 R2 e2 g45 MH khi
  have glo' : |lo - (P23 * (r * r) + P01)| ≤ 7.2 / 2 ^ 53 * f + 20 * η :=
    glo.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num) hη0))
  have ghi' : |hi - (P67 * (r * r) + P45)| ≤ 70 / 2 ^ 53 * f + 10 * η :=
    ghi.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num) hη0))
  have gy := stepM hf0 hf1 hη0 hη1 (by norm_num) MH ghi' R4 e4 glo' MY ky
  have gy' := gy.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num : _ ≤ (9.6 / 2 ^ 53 : ℝ)) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (100 : ℝ)) hη0))
  have b := abs_sub_le y ((P67 * (r * r) + P45) * (r * r * (r * r)) + (P23 * (r * r) + P01)) F
  linarith only [b, gy', hF, hf0]

end

/-! ## `tanpi` -/

section
open Mathri.Tan.Row
open Mathri.Sin.Row (εc)

/-- **The error of one cubic**: `c i` within `εc` of the coefficients, each operation rounded with
error `2^-52` relative and `η` absolute. -/
theorem cub_errM {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.02453 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 4, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 p q y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + η)
    (kp : |p - (c 1 * r + c 0)| ≤ 1 / 2 ^ 52 * |c 1 * r + c 0| + η)
    (kq : |q - (c 3 * r + c 2)| ≤ 1 / 2 ^ 52 * |c 3 * r + c 2| + η)
    (ky : |y - (q * r2 + p)| ≤ 1 / 2 ^ 52 * |q * r2 + p| + η) :
    |y - lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      17 / 2 ^ 53 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 100 * η := by
  have hφ : |Real.pi * r| ≤ 0.012321 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hSf, hCf⟩ := Mathri.Sin.Row.parts_le' h1
    (hS.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  have hf1 : |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith only [h1, Real.sin_sq_add_cos_sq (Real.pi * r),
      sq_nonneg (S * Real.sin (Real.pi * r) - C * Real.cos (Real.pi * r))]
  -- the cubic without roundings
  have hF := cub_err h1 hS hr le_rfl zero_le_one (c := coef S C)
    (fun i _ => by rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num [εc]) (abs_nonneg _))
    (r2 := r * r) (p := coef S C 1 * r + coef S C 0) (q := coef S C 3 * r + coef S C 2)
    (y := (coef S C 3 * r + coef S C 2) * (r * r) + (coef S C 1 * r + coef S C 0))
    (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
  simp only [coef, mul_zero, add_zero] at hF
  obtain ⟨-, hL⟩ := lam_mem hr
  obtain ⟨hL0, -⟩ := lam_mem hr
  have hf0 := abs_nonneg (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))
  have hLF : |lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      1.001 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| := by
    rw [abs_mul, abs_of_pos (by linarith only [hL0] : 0 < lam r)]
    exact mul_le_mul_of_nonneg_right hL hf0
  generalize lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)) = L at *
  generalize |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| = f at *
  have hC3 : 3.1415 * |C * r| ≤ 1.02 * f := by
    refine le_trans ?_ hCf
    rw [show C * (Real.pi * r) = Real.pi * (C * r) by ring, abs_mul Real.pi, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) (abs_nonneg _)
  have m01 : |coef S C 0| + |coef S C 1 * r| ≤ 3.04 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf]
  have m23 : |coef S C 2| + |coef S C 3 * r| ≤ 8.7 * f := by
    simp only [coef]
    rw [abs_mul dR, show bR * C * r = bR * (C * r) by ring, abs_mul bR]
    have a := mul_le_mul dR_abs hSf (abs_nonneg _) (by norm_num)
    have b := mul_le_mul_of_nonneg_right bR_abs (abs_nonneg (C * r))
    linarith only [a, b, hC3, hf0]
  have R2 : |r * r| ≤ 1.5379e-5 := by
    rw [abs_mul]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 67 + 1 * η := by linarith only [k2, R2]
  have g01 := pairM (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 kp
  obtain ⟨M23, g23⟩ := pairM' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 kq
  simp only [coef] at g01 g23 M23
  have MN : |(bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)| ≤ 1.0011 * f := by
    have a := abs_sub_abs_le_abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
    linarith only [a, hF, hLF, hf0]
  have M01 : |Real.pi * C * r + S| ≤ 1.0013 * f := by
    have a := abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S))
      ((bR * C * r + dR * S) * (r * r))
    rw [add_sub_cancel_left] at a
    have b := mul_le_mul M23 R2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b
    linarith only [a, b, MN, hf0]
  have g01' : |p - (Real.pi * C * r + S)| ≤ 5.06 / 2 ^ 53 * f + 1 * η := by
    linarith only [g01, M01, hf0]
  have g := stepM (mx := 8.7) (ex := 3.0011 / 2 ^ 53 * 8.7) (hx := 1) (my := 1.5379e-5)
    (ey := 1 / 2 ^ 67) (hy := 1) (ez := 5.06 / 2 ^ 53) (hz := 1) (M := 1.0011)
    hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01' MN ky
  have t := abs_sub_le y ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
  linarith only [t, g, hF, hf0, hη0]

/-- **The quotient** of two cubics within `17·2^-53` relative and `δ` absolute. -/
theorem quot_errM {n m s c l δ : ℝ} (hl0 : 0.999 ≤ l) (hc : c ≠ 0) (hδ0 : 0 ≤ δ)
    (hδ : 1000 * δ ≤ |c|) (hn : |n - l * s| ≤ 17 / 2 ^ 53 * |s| + δ)
    (hm : |m - l * c| ≤ 17 / 2 ^ 53 * |c| + δ) :
    0.99 * |c| ≤ |m| ∧
      |n / m - s / c| ≤ 35 / 2 ^ 53 * |s / c| + 1.1 * (δ * (1 + |s / c|) / |c|) := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  have hm1 : 0.99 * |c| ≤ |m| := by
    have a := abs_sub_abs_le_abs_sub (l * c) m
    rw [abs_sub_comm, abs_mul, abs_of_pos (by linarith only [hl0] : 0 < l)] at a
    have b := mul_le_mul_of_nonneg_right hl0 hc0.le
    linarith only [a, b, hm, hδ, hc0]
  have hm0 : 0 < |m| := by linarith only [hm1, hc0]
  refine ⟨hm1, ?_⟩
  have hs : s = s / c * c := by field_simp
  generalize hT : s / c = T at *
  have e : n / m - T = ((n - l * s) - T * (m - l * c)) / m := by
    have : m ≠ 0 := abs_pos.1 hm0
    field_simp; rw [hs]; ring
  rw [e, abs_div, div_le_iff₀ hm0]
  have hsa : |s| = |T| * |c| := by rw [← abs_mul, ← hs]
  have a := abs_sub (n - l * s) (T * (m - l * c))
  rw [abs_mul] at a
  have hT0 := abs_nonneg T
  have b := mul_le_mul_of_nonneg_left hm hT0
  have hW : 0 ≤ 35 / 2 ^ 53 * |T| + 1.1 * (δ * (1 + |T|) / |c|) := by positivity
  have g := mul_le_mul_of_nonneg_left hm1 hW
  have e2 : (35 / 2 ^ 53 * |T| + 1.1 * (δ * (1 + |T|) / |c|)) * (0.99 * |c|) =
      34.65 / 2 ^ 53 * (|T| * |c|) + 1.089 * (δ * (1 + |T|)) := by field_simp; ring
  rw [e2] at g
  rw [hsa] at hn
  linarith only [a, b, g, hn, mul_nonneg hT0 hc0.le, mul_nonneg hδ0 hT0, hδ0]

end

/-! ## The first columns -/

private theorem facts {S C r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7) :
    |S * r| ≤ 1 / 128 * |S| ∧ r * r ≤ 1 / 16384 ∧ |C * r| ≤ 319 / 1000 * |C * (Real.pi * r)| := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; have := mul_le_mul_of_nonneg_left hr (abs_nonneg S); linarith only [this]
  · rw [← abs_mul_abs_self]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [show C * (Real.pi * r) = Real.pi * (C * r) by ring, abs_mul Real.pi, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (abs_nonneg (C * r))
    linarith only [this, abs_nonneg (C * r)]

private theorem pi3 : Real.pi ^ 3 ≤ 32 := by
  have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  exact h.trans (by norm_num)

private theorem coef_c {S C r c0 c1 c2 c3 : ℝ} (hr : |r| ≤ 1 / 2 ^ 7)
    (_h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (h2 : |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 2 / 2 * S)|)
    (h3 : |c3 - -(Real.pi ^ 3 / 6 * C)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C)|) :
    |c1 * r - C * (Real.pi * r)| ≤ 1 / 2 ^ 52 * |C * (Real.pi * r)| ∧
      |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 5 / 2 ^ 52 * |S| ∧ |c2| ≤ 51 / 10 * |S| ∧
      |c3 * r - -(Real.pi ^ 3 / 6 * C * r)| ≤ 2 / 2 ^ 52 * |C * (Real.pi * r)| ∧
      |c3 * r| ≤ 2 * |C * (Real.pi * r)| := by
  obtain ⟨-, -, k3⟩ := facts (S := S) (C := C) hr
  have hp2 := Mathri.Sin.Row.pi_sq_le
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have m2 : |-(Real.pi ^ 2 / 2 * S)| ≤ 494 / 100 * |S| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp2]) hS0
  have g3 : |-(Real.pi ^ 3 / 6 * C * r)| ≤ 171 / 100 * |C * (Real.pi * r)| := by
    rw [abs_neg, show Real.pi ^ 3 / 6 * C * r = Real.pi ^ 3 / 6 * (C * r) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi ^ 3 / 6)]
    have := mul_le_mul (show Real.pi ^ 3 / 6 ≤ 534 / 100 by linarith only [pi3]) k3 (abs_nonneg _) (by norm_num)
    linarith only [this, hB0]
  have d3 : |c3 * r - -(Real.pi ^ 3 / 6 * C * r)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C * r)| := by
    rw [show c3 * r - -(Real.pi ^ 3 / 6 * C * r) = (c3 - -(Real.pi ^ 3 / 6 * C)) * r by ring,
      show -(Real.pi ^ 3 / 6 * C * r) = -(Real.pi ^ 3 / 6 * C) * r by ring, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show c1 * r - C * (Real.pi * r) = (c1 - Real.pi * C) * r by ring,
      show C * (Real.pi * r) = Real.pi * C * r by ring, abs_mul, abs_mul (Real.pi * C), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
  · linarith only [h2, m2, hS0]
  · have := abs_le_of_sub h2; linarith only [this, m2, hS0]
  · linarith only [d3, g3, hB0]
  · have := abs_le_of_sub d3; linarith only [this, g3, hB0]

/-- **The cubic's roundings.** -/
theorem round3M {S C r c0 c1 c2 c3 r2 p01 p23 y : ℝ} (hr : |r| ≤ 1 / 2 ^ 7)
    (h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (h2 : |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 2 / 2 * S)|)
    (h3 : |c3 - -(Real.pi ^ 3 / 6 * C)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C)|)
    (er : |r2 - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 200)
    (e01 : |p01 - (c1 * r + c0)| ≤ 1 / 4503599627370496 * |c1 * r + c0| + 1 / 2 ^ 200)
    (e23 : |p23 - (c3 * r + c2)| ≤ 1 / 4503599627370496 * |c3 * r + c2| + 1 / 2 ^ 200)
    (ey : |y - (p23 * r2 + p01)| ≤ 1 / 4503599627370496 * |p23 * r2 + p01| + 1 / 2 ^ 200) (_hS : |S| ≤ 1)
    (_hB1 : |C * (Real.pi * r)| ≤ 1) :
    |y - (S + C * (Real.pi * r) + (-(S * (Real.pi * r) ^ 2 / 2) - C * (Real.pi * r) * (Real.pi * r) ^ 2 / 6))| ≤
      1 / 2 ^ 49 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 190 := by
  obtain ⟨k1, k2, k3⟩ := facts (S := S) (C := C) hr
  obtain ⟨d1, d2, m2, d3, m3⟩ := coef_c hr h0 h1 h2 h3
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have hrr := mul_self_nonneg r
  have m0 : |c0| ≤ 101 / 100 * |S| := by have := abs_le_of_sub h0; linarith only [this, hS0]
  have m1 : |c1 * r| ≤ 101 / 100 * |C * (Real.pi * r)| := by have := abs_le_of_sub d1; linarith only [this, hB0]
  have n01 := abs_add_le (c1 * r) c0
  have n23 := abs_add_le (c3 * r) c2
  have dr2 : |r2| ≤ 1 / 16000 := by
    have := abs_le_of_sub er; rw [abs_of_nonneg hrr] at this; linarith only [this, k2]
  have g01 : |p01| ≤ 102 / 100 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub e01; linarith only [this, n01, m0, m1, hS0, hB0]
  have g23 : |p23| ≤ 52 / 10 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub e23; linarith only [this, n23, m2, m3, hS0, hB0]
  have gp := pm g23 dr2
  have gp' := abs_add_le (p23 * r2) p01
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(Real.pi ^ 2 / 2 * S) + -(Real.pi ^ 3 / 6 * C * r) := ⟨_, rfl⟩
  have dQ : |p23 - Q| ≤ 14 / 2 ^ 52 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 199 := by
    rw [show p23 - Q = (p23 - (c3 * r + c2)) + ((c3 * r - -(Real.pi ^ 3 / 6 * C * r)) + (c2 - -(Real.pi ^ 2 / 2 * S))) by
      rw [hQ]; ring]
    have a := abs_add_le (c3 * r - -(Real.pi ^ 3 / 6 * C * r)) (c2 - -(Real.pi ^ 2 / 2 * S))
    refine (abs_add_le _ _).trans ?_
    linarith only [a, e23, n23, m2, m3, d2, d3, hS0, hB0]
  have t1 := pm dQ dr2
  have mQ : |Q| ≤ 53 / 10 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 197 := by
    have a := abs_sub_abs_le_abs_sub Q p23
    rw [abs_sub_comm] at a
    linarith only [a, dQ, g23, hS0, hB0]
  have er' : |r2 - r * r| ≤ 1 / 2 ^ 65 := by
    rw [abs_of_nonneg hrr] at er; linarith only [er, k2]
  have t2 := pm mQ er'
  rw [show y - (S + C * (Real.pi * r) + (-(S * (Real.pi * r) ^ 2 / 2) - C * (Real.pi * r) * (Real.pi * r) ^ 2 / 6)) =
    (y - (p23 * r2 + p01)) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r)) + (c0 - S) + (p23 - Q) * r2 +
      Q * (r2 - r * r) by rw [hQ]; ring]
  have a1 := abs_add_le (y - (p23 * r2 + p01)) (p01 - (c1 * r + c0))
  have a2 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0))) (c1 * r - C * (Real.pi * r))
  have a3 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r))) (c0 - S)
  have a4 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r)) + (c0 - S))
    ((p23 - Q) * r2)
  refine (abs_add_le _ _).trans ?_
  linarith only [a1, a2, a3, a4, t1, t2, ey, gp, gp', g01, e01, n01, m0, m1, d1, h0, hS0, hB0]

/-- **One linear form.** -/
theorem round1M {S C r c0 c1 y : ℝ}
    (h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (ey : |y - (c1 * r + c0)| ≤ 1 / 4503599627370496 * |c1 * r + c0| + 1 / 2 ^ 200) :
    |y - (S + C * (Real.pi * r))| ≤ 3 / 2 ^ 52 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 199 := by
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have d1 : |c1 * r - C * (Real.pi * r)| ≤ 1 / 2 ^ 52 * |C * (Real.pi * r)| := by
    rw [show c1 * r - C * (Real.pi * r) = (c1 - Real.pi * C) * r by ring,
      show C * (Real.pi * r) = Real.pi * C * r by ring, abs_mul, abs_mul (Real.pi * C), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
  have m0 := abs_le_of_sub h0
  have m1 := abs_le_of_sub d1
  have n := abs_add_le (c1 * r) c0
  rw [show y - (S + C * (Real.pi * r)) = (y - (c1 * r + c0)) + ((c1 * r - C * (Real.pi * r)) + (c0 - S)) by ring]
  have a := abs_add_le (c1 * r - C * (Real.pi * r)) (c0 - S)
  refine (abs_add_le _ _).trans ?_
  linarith only [a, n, ey, d1, h0, m0, m1, hS0, hB0]

/-- The argument of `p0`, `ρ = r + r³·π²/3`: `πρ` is `tan(πr)` to `4·10^-9`. -/
theorem rho_realM {r K k r2 y φ : ℝ} (hr : |r| ≤ 1 / 256) (hφ : φ = Real.pi * r) (hK : |K - Real.pi ^ 2 / 3| ≤ 1 / 10 ^ 13)
    (ek : |k - r * K| ≤ 1 / 4503599627370496 * |r * K| + 1 / 2 ^ 200)
    (e2 : |r2 - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 200)
    (ey : |y - (k * r2 + r)| ≤ 1 / 4503599627370496 * |k * r2 + r| + 1 / 2 ^ 200) :
    |Real.pi * y * Real.cos φ - Real.sin φ| ≤ 4 / 10 ^ 9 * |φ| + 1 / 2 ^ 190 ∧
      |y| ≤ 1001 / 1000 * |r| + 1 / 2 ^ 195 := by
  have hr0 := abs_nonneg r
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpp : Real.pi ^ 2 ≤ 98697 / 10000 := (pow_le_pow_left₀ Real.pi_pos.le hp2.le 2).trans (by norm_num)
  have hK1 : |K| ≤ 33 / 10 := by
    have := abs_le_of_sub hK; rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 2 / 3)] at this
    linarith only [this, hpp]
  have hrr : |r * r| ≤ 1 / 65536 := (pm hr hr).trans (by norm_num)
  have hrK := pm (le_refl |r|) hK1
  have hk1 : |k| ≤ 34 / 10 * |r| + 1 / 2 ^ 199 := by have := abs_le_of_sub ek; linarith only [this, hrK, hr0]
  have h21 : |r2| ≤ 1 / 65000 := by have := abs_le_of_sub e2; linarith only [this, hrr]
  have hkr := pm hk1 h21
  have hs1 := abs_add_le (k * r2) r
  -- against `r + r³·π²/3`
  have d1 : |k * r2 - r * (Real.pi ^ 2 / 3) * (r * r)| ≤ 1 / 2 ^ 58 * |r| + 1 / 2 ^ 197 := by
    rw [show k * r2 - r * (Real.pi ^ 2 / 3) * (r * r) =
      (k - r * K) * r2 + r * K * (r2 - r * r) + r * (K - Real.pi ^ 2 / 3) * (r * r) by ring]
    have a1 := pm (show |k - r * K| ≤ 1 / 4503599627370496 * (|r| * (33 / 10)) + 1 / 2 ^ 200 by linarith only [ek, hrK]) h21
    have a2 := pm hrK (show |r2 - r * r| ≤ 1 / 4503599627370496 * (1 / 65536) + 1 / 2 ^ 200 by linarith only [e2, hrr])
    have a3 := pm (pm (le_refl |r|) hK) hrr
    have b1 := abs_add_le ((k - r * K) * r2) (r * K * (r2 - r * r))
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a3, b1, hr0]
  have hy : |y - (r + r * (Real.pi ^ 2 / 3) * (r * r))| ≤ 1 / 2 ^ 51 * |r| + 1 / 2 ^ 196 := by
    rw [show y - (r + r * (Real.pi ^ 2 / 3) * (r * r)) =
      (y - (k * r2 + r)) + (k * r2 - r * (Real.pi ^ 2 / 3) * (r * r)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ey, d1, hs1, hkr, hr0]
  refine ⟨?_, by have := abs_le_of_sub ey; linarith only [this, hs1, hkr, hr0]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = φ * φ := ⟨_, rfl⟩
  have hφa : |φ| = Real.pi * |r| := by rw [hφ, abs_mul, abs_of_pos Real.pi_pos]
  have hφ1 : |φ| ≤ 122719 / 10000000 := by
    rw [hφa]; exact (mul_le_mul hp2.le hr hr0 (by norm_num)).trans (by norm_num)
  have hφ0 := abs_nonneg φ
  have hY0 : 0 ≤ Y := hY ▸ mul_self_nonneg φ
  have hY1 : Y ≤ 1506 / 10000000 := by
    rw [hY, ← abs_mul_abs_self]; exact (mul_le_mul hφ1 hφ1 hφ0 (by norm_num)).trans (by norm_num)
  have ht := Mathri.Pi.tau_series hY (hφ1.trans (by norm_num))
  have hq : |φ * Y * tauP Y - φ * Y / 3| ≤ 31 / 10 ^ 10 * |φ| := by
    have g1 : Y * (62 / 2835) ≤ 1 / 1000 := by linarith only [hY1]
    have g2 : 2 / 15 + Y * (17 / 315 + Y * (62 / 2835)) ≤ 1335 / 10000 := by
      have := mul_le_mul hY1 (show 17 / 315 + Y * (62 / 2835) ≤ 1 by linarith only [g1]) (by positivity) (by norm_num)
      linarith only [this]
    have g3 := mul_le_mul (mul_le_mul hY1 hY1 hY0 (by norm_num)) g2 (by positivity) (by norm_num)
    rw [show φ * Y * tauP Y - φ * Y / 3 = φ * (Y * Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835)))) by
      unfold tauP; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y * Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835))))]
    have := mul_le_mul_of_nonneg_left g3 hφ0
    linarith only [this, hφ0]
  have hw : |Real.pi * y - Real.tan φ| ≤ 4 / 10 ^ 9 * |φ| + 1 / 2 ^ 190 := by
    rw [show Real.pi * y - Real.tan φ = Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r))) -
      (φ * Y * tauP Y - φ * Y / 3) - (Real.tan φ - (φ + φ * Y * tauP Y)) by rw [hY, hφ]; ring]
    have a1 := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
    have a2 : |Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r)))| ≤ 1 / 2 ^ 51 * |φ| + 4 / 2 ^ 196 := by
      rw [abs_mul, abs_of_pos Real.pi_pos, hφa]; linarith only [a1, hp2]
    have a3 := mul_le_mul_of_nonneg_left hY1 hφ0
    have b1 := abs_sub (Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r)))) (φ * Y * tauP Y - φ * Y / 3)
    refine (abs_sub _ _).trans ?_
    linarith only [a2, a3, b1, hq, ht, hφ0]
  have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by
    have := abs_le.1 hφ1; constructor <;> linarith only [this.1, this.2, hp1])
  rw [show Real.pi * y * Real.cos φ - Real.sin φ = (Real.pi * y - Real.tan φ) * Real.cos φ by
    rw [sub_mul, Real.tan_mul_cos hcp.ne'], abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans hw



end Mathri.Pi.AnyRow
