/-
The error of the `sinpi` and `cospi` kernel (`Mathri.Pi.F64.RowKernel`), on real numbers: each
hypothesis is one operation.
-/
module

public import Mathri.Real.PiBounds
import Mathri.F64.Err
import Mathri.Sin.F64.CR.QuickReal

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

set_option maxRecDepth 20000

/-! ## The polynomials -/

/-- `x ∈ [lo, hi]`, for powers of π through its enclosure. -/
theorem pi_pow_mem (k : ℕ) : (piLo : ℝ) ^ k ≤ Real.pi ^ k ∧ Real.pi ^ k ≤ (piHi : ℝ) ^ k := by
  have p0 : (0 : ℝ) ≤ piLo := by unfold piLo; push_cast; positivity
  exact ⟨pow_le_pow_left₀ p0 piLo_lt.le k, pow_le_pow_left₀ Real.pi_pos.le lt_piHi.le k⟩

/-- A coefficient `c` against `π^k·q`, from the two ends of the enclosure. -/
theorem coef_near {c q e : ℚ} (k : ℕ) (h : |c - piLo ^ k * q| ≤ e) (h' : |c - piHi ^ k * q| ≤ e) :
    |(c : ℝ) - Real.pi ^ k * q| ≤ e := by
  have h1 := (Rat.cast_le (K := ℝ)).2 h
  have h2 := (Rat.cast_le (K := ℝ)).2 h'
  push_cast at h1 h2
  obtain ⟨p1, p2⟩ := pi_pow_mem k
  rw [abs_le] at h1 h2 ⊢
  rcases le_total 0 (q : ℝ) with hq | hq
  · have a := mul_le_mul_of_nonneg_right p1 hq
    have b := mul_le_mul_of_nonneg_right p2 hq
    constructor <;> linarith only [a, b, h1, h2]
  · have a := mul_le_mul_of_nonpos_right p1 hq
    have b := mul_le_mul_of_nonpos_right p2 hq
    constructor <;> linarith only [a, b, h1, h2]

/-- The coefficients, exactly. -/
def kC0 : ℚ := -2778046668940015 / 2 ^ 49
def kC1 : ℚ := 1142425901249333 / 2 ^ 48
def kC2 : ℚ := -3006731759266357 / 2 ^ 51
def kD0 : ℚ := -7408124450506707 / 2 ^ 52
def kD1 : ℚ := 1827881442013467 / 2 ^ 51
def kD2 : ℚ := -6872558752291687 / 2 ^ 55

/-- `X·c ≈ cos(πt) - 1` and `πt·X·d ≈ sin(πt) - πt`, for `c`, `d` near the exact polynomials. -/
theorem rowPoly_real {t X c d : ℝ} (hX : X = t * t) (ht : |t| ≤ 1 / 256)
    (hc : |c - (X * (X * kC2 + kC1) + kC0)| ≤ 41 / 10 * (1 / 9007199254740992))
    (hd : |d - (X * (X * kD2 + kD1) + kD0)| ≤ 11 / 10 * (1 / 9007199254740992)) :
    |X * c - (Real.cos (t * Real.pi) - 1)| ≤ 77 / 10 * (1 / 9007199254740992) * X ∧
      |t * Real.pi * X * d - (Real.sin (t * Real.pi) - t * Real.pi)| ≤
        46 / 10 * (1 / 9007199254740992) * (|t * Real.pi| * X) ∧
      |c| ≤ 494 / 100 ∧ |d| ≤ 16462 / 10000 := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hπ2 : Real.pi ^ 2 ≤ 98697 / 10000 := by nlinarith only [hpi, hpi0]
  have hρX : (t * Real.pi) * (t * Real.pi) = Real.pi ^ 2 * X := by rw [hX]; ring
  have hρ1 : Real.pi ^ 2 * X ≤ 1 / 6561 := by
    have := mul_le_mul hπ2 hX1 hX0 (by norm_num); linarith only [this]
  have pc := qk_polyc hρX.symm hρ1
  have ps := qk_polys hρX.symm hρ1
  have XX : X * X ≤ 1 / 65536 * X := mul_le_mul_of_nonneg_right hX1 hX0
  have xa : |X| ≤ 1 / 65536 := by rwa [abs_of_nonneg hX0]
  have xxa : |X * X| ≤ 1 / 2 ^ 32 := by
    rw [abs_of_nonneg (mul_nonneg hX0 hX0)]; linarith only [XX, hX1]
  have c0 := coef_near (c := kC0) (q := -1 / 2) (e := 283 / 100 / 2 ^ 53) 2 (by decide +kernel) (by decide +kernel)
  have c1 := coef_near (c := kC1) (q := qkC4) (e := 4 / 2 ^ 53) 4 (by decide +kernel) (by decide +kernel)
  have c2 := coef_near (c := kC2) (q := qkC6) (e := 1 / 2 ^ 53) 6 (by decide +kernel) (by decide +kernel)
  have d0 := coef_near (c := kD0) (q := qkS3) (e := 1 / 2 ^ 53) 2 (by decide +kernel) (by decide +kernel)
  have d1 := coef_near (c := kD1) (q := qkS5) (e := 1 / 2 ^ 53) 4 (by decide +kernel) (by decide +kernel)
  have d2 := coef_near (c := kD2) (q := qkS7) (e := 1 / 2 ^ 53) 6 (by decide +kernel) (by decide +kernel)
  push_cast at c0 c1 c2 d0 d1 d2
  have near3 : ∀ {a0 a1 a2 b0 b1 b2 e0 : ℝ}, |a0 - b0| ≤ e0 → |a1 - b1| ≤ 4 / 2 ^ 53 →
      |a2 - b2| ≤ 1 / 2 ^ 53 →
      |(X * (X * a2 + a1) + a0) - (b0 + X * b1 + X * X * b2)| ≤ e0 + 1 / 2 ^ 66 := by
    intro a0 a1 a2 b0 b1 b2 e0 h0 h1 h2
    rw [show (X * (X * a2 + a1) + a0) - (b0 + X * b1 + X * X * b2) =
      (a0 - b0) + (X * (a1 - b1) + X * X * (a2 - b2)) by ring]
    have k1 := pm xa h1
    have k2 := pm xxa h2
    have := abs_add_le (X * (a1 - b1)) (X * X * (a2 - b2))
    refine (abs_add_le _ _).trans ?_
    linarith only [h0, k1, k2, this]
  have ec := near3 c0 c1 c2
  have ed := near3 d0 (d1.trans (by norm_num)) d2
  have hc' : |c - (Real.pi ^ 2 * (-1 / 2) + X * (Real.pi ^ 4 * qkC4) + X * X * (Real.pi ^ 6 * qkC6))| ≤
      694 / 100 * (1 / 9007199254740992) := by
    refine (abs_sub_le _ (X * (X * (kC2 : ℝ) + kC1) + kC0) _).trans ?_
    linarith only [hc, ec]
  have hd' : |d - (Real.pi ^ 2 * qkS3 + X * (Real.pi ^ 4 * qkS5) + X * X * (Real.pi ^ 6 * qkS7))| ≤
      211 / 100 * (1 / 9007199254740992) := by
    refine (abs_sub_le _ (X * (X * (kD2 : ℝ) + kD1) + kD0) _).trans ?_
    linarith only [hd, ed]
  have sz : ∀ {a0 a1 a2 e m : ℝ}, |a0| ≤ m → |a1| ≤ 5 → |a2| ≤ 5 → |e - (X * (X * a2 + a1) + a0)| ≤ 1 / 2 ^ 50 →
      |e| ≤ m + 1 / 10000 := by
    intro a0 a1 a2 e m h0 h1 h2 he
    have k2 := pm xa ((abs_add_le _ _).trans (add_le_add (pm xa h2) h1))
    have k3 := abs_le_of_sub he
    have k4 := abs_add_le (X * (X * a2 + a1)) a0
    linarith only [h0, k2, k3, k4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k := pm (le_of_eq (abs_of_nonneg hX0)) hc'
    rw [show X * c - (Real.cos (t * Real.pi) - 1) =
      X * (c - (Real.pi ^ 2 * (-1 / 2) + X * (Real.pi ^ 4 * qkC4) + X * X * (Real.pi ^ 6 * qkC6))) -
        (Real.cos (t * Real.pi) - 1 - Real.pi ^ 2 * X * (-1 / 2 + Real.pi ^ 2 * X * qkC4 +
          Real.pi ^ 2 * X * (Real.pi ^ 2 * X) * qkC6)) by ring]
    have h2 := mul_le_mul_of_nonneg_right hπ2 hX0
    refine (abs_sub _ _).trans ?_
    linarith only [k, pc, h2, hX0]
  · have hB : |t * Real.pi * X| = |t * Real.pi| * X := by rw [abs_mul, abs_of_nonneg hX0]
    have hB0 : 0 ≤ |t * Real.pi| * X := mul_nonneg (abs_nonneg _) hX0
    have k := pm (le_of_eq hB) hd'
    rw [show t * Real.pi * X * d - (Real.sin (t * Real.pi) - t * Real.pi) =
      t * Real.pi * X * (d - (Real.pi ^ 2 * qkS3 + X * (Real.pi ^ 4 * qkS5) + X * X * (Real.pi ^ 6 * qkS7))) -
        (Real.sin (t * Real.pi) - t * Real.pi - t * Real.pi * (Real.pi ^ 2 * X) *
          (qkS3 + Real.pi ^ 2 * X * (qkS5 + Real.pi ^ 2 * X * qkS7))) by ring]
    have h2 := mul_le_mul_of_nonneg_right hπ2 hB0
    refine (abs_sub _ _).trans ?_
    linarith only [k, ps, h2, hB0]
  · have := sz (m := 4935 / 1000) (by unfold kC0; push_cast; norm_num [abs_le]) (by unfold kC1; push_cast; norm_num [abs_le])
      (by unfold kC2; push_cast; norm_num [abs_le]) (hc.trans (by norm_num))
    linarith only [this]
  · have := sz (m := 16461 / 10000) (by unfold kD0; push_cast; norm_num [abs_le]) (by unfold kD1; push_cast; norm_num [abs_le])
      (by unfold kD2; push_cast; norm_num [abs_le]) (hd.trans (by norm_num))
    linarith only [this]

/-! ## The sum -/

end Mathri.Pi
