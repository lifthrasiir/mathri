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
private theorem pi_pow_mem (k : ℕ) : (piLo : ℝ) ^ k ≤ Real.pi ^ k ∧ Real.pi ^ k ≤ (piHi : ℝ) ^ k := by
  have p0 : (0 : ℝ) ≤ piLo := by unfold piLo; push_cast; positivity
  exact ⟨pow_le_pow_left₀ p0 piLo_lt.le k, pow_le_pow_left₀ Real.pi_pos.le lt_piHi.le k⟩

/-- A coefficient `c` against `π^k·q`, from the two ends of the enclosure. -/
private theorem coef_near {c q e : ℚ} (k : ℕ) (h : |c - piLo ^ k * q| ≤ e) (h' : |c - piHi ^ k * q| ≤ e) :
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

/-- **The kernel's error**, on real numbers: only the parts of size `X = t²` are rounded. -/
theorem rowKer_real {S P C ρ t X s c d sh sl ph pl u u' h h' g f m1 m2 m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (hX : X = t * t) (ht : |t| ≤ 1 / 256) (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hsl : |sl| ≤ 1 / 2 ^ 52 * |sh|) (tS : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (hpl : |pl| ≤ 1 / 2 ^ 51) (tP : |ph + pl - P| ≤ 1 / 2 ^ 97)
    (es : |s - t * t| ≤ 1 / 9007199254740992 * |t * t| + 1 / 2 ^ 200)
    (kc : |X * c - (Real.cos ρ - 1)| ≤ 77 / 10 * (1 / 9007199254740992) * X)
    (kd : |ρ * X * d - (Real.sin ρ - ρ)| ≤ 46 / 10 * (1 / 9007199254740992) * (|ρ| * X))
    (bc : |c| ≤ 494 / 100) (bd : |d| ≤ 16462 / 10000)
    (eu : |u - ph * t| ≤ 1 / 9007199254740992 * |ph * t| + 1 / 2 ^ 200) (eu' : u' = ph * t - u)
    (eh : |h - (sh + u)| ≤ 1 / 9007199254740992 * |sh + u| + 1 / 2 ^ 200) (eh' : h' = sh + u - h)
    (eg : |g - sh * c| ≤ 1 / 9007199254740992 * |sh * c| + 1 / 2 ^ 200)
    (ef : |f - (u * d + g)| ≤ 1 / 9007199254740992 * |u * d + g| + 1 / 2 ^ 200)
    (e1 : |m1 - (h' + sl)| ≤ 1 / 9007199254740992 * |h' + sl| + 1 / 2 ^ 200)
    (e2 : |m2 - (pl * t + u')| ≤ 1 / 9007199254740992 * |pl * t + u'| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 9007199254740992 * |m1 + m2| + 1 / 2 ^ 200)
    (el : |l - (s * f + m)| ≤ 1 / 9007199254740992 * |s * f + m| + 1 / 2 ^ 200) :
    |h + l - (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 9007199254740992 * (563 / 100 * (|S| * (ρ * ρ)) + 221 / 100 * (|ρ| * (ρ * ρ)) +
          41 / 10 * |(0 : ℝ)|) + 1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |l| ≤ 502 / 1000 * (|S| * (ρ * ρ)) + 168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |(0 : ℝ)| +
        1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  set U : ℝ := 1 / 9007199254740992 with hU
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d4
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have hTR : |t| ≤ 318311 / 1000000 * |ρ| := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi.le (abs_nonneg t); linarith only [this, abs_nonneg t]
  have hR1 : |ρ| ≤ 1 / 81 := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul ht hpi'.le Real.pi_pos.le (by norm_num)).trans (by norm_num)
  have hρX : 98695 / 10000 * X ≤ ρ * ρ := by
    have h1 : ρ * ρ = Real.pi ^ 2 * X := by rw [hρ, hX]; ring
    have h2 : 98695 / 10000 ≤ Real.pi ^ 2 := by nlinarith only [hpi]
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hX0
  -- `A = |S|·X`, `B = |ρ|·X`
  have hA := mul_le_mul_of_nonneg_left hρX hS0
  have hB := mul_le_mul_of_nonneg_left hρX hR0
  have hA0 : 0 ≤ |S| * X := mul_nonneg hS0 hX0
  have hB0 : 0 ≤ |ρ| * X := mul_nonneg hR0 hX0
  have hA1 : |S| * X ≤ |S| := by have := mul_le_mul_of_nonneg_left hX1 hS0; linarith only [this, hS0]
  have hB1 : |ρ| * X ≤ |ρ| := by have := mul_le_mul_of_nonneg_left hX1 hR0; linarith only [this, hR0]
  -- the row
  have bsh : |sh| ≤ (1 + 1 / 2 ^ 50) * |S| := by
    have h1 := abs_le_of_sub tS
    have h2 : |sh| ≤ |sh + sl| + |sl| := by have := abs_sub (sh + sl) sl; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, hsl, hS0, abs_nonneg sh]
  have dsh : |sh - S| ≤ 201 / 100 * U * |S| := by
    rw [show sh - S = (sh + sl - S) - sl by ring]
    refine (abs_sub _ _).trans ?_
    rw [hU]; linarith only [tS, hsl, bsh, hS0]
  have bph : |ph| ≤ 31417 / 10000 := by
    have h1 : |P| ≤ 31416 / 10000 := by
      rw [hP, abs_mul, abs_of_pos Real.pi_pos]
      exact (mul_le_mul hpi'.le hC (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := abs_le_of_sub tP
    have h3 : |ph| ≤ |ph + pl| + |pl| := by have := abs_sub (ph + pl) pl; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, h3, hpl]
  have bpt : |ph * t| ≤ 10001 / 10000 * |ρ| := by
    have := pm bph hTR; linarith only [this, hR0]
  have bplt : |pl * t| ≤ 13 / 10 * U * |ρ| := by
    have := pm hpl hTR; rw [hU]; linarith only [this, hR0]
  have bu : |u| ≤ 10002 / 10000 * |ρ| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eu; linarith only [this, bpt, hR0]
  have bu' : |u'| ≤ 1005 / 1000 * U * |ρ| + 1 / 2 ^ 200 := by
    rw [eu', abs_sub_comm]; rw [hU]; linarith only [eu, bpt, hR0]
  have dPt : |u - ρ * C| ≤ 24 / 10 * U * |ρ| + 1 / 2 ^ 200 := by
    have h1 := pm tP hTR
    rw [show u - ρ * C = (u - ph * t) - (pl * t - (ph + pl - P) * t) by rw [hP, hρ]; ring]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_sub (pl * t) ((ph + pl - P) * t)
    rw [hU] at bplt ⊢; linarith only [h1, h2, eu, bpt, bplt, hR0]
  -- `h`
  have bh' : |h'| ≤ 1007 / 1000 * U * (|S| + |ρ|) + 1 / 2 ^ 199 := by
    rw [eh', abs_sub_comm]
    have := abs_add_le sh u
    rw [hU]; linarith only [eh, this, bsh, bu, hS0, hR0]
  -- the products
  have bg0 : |sh * c| ≤ 4941 / 1000 * |S| := by have := pm bsh bc; linarith only [this, hS0]
  have bg : |g| ≤ 4942 / 1000 * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eg; rw [hU] at this; linarith only [this, bg0, hS0]
  have bud : |u * d| ≤ 1647 / 1000 * |ρ| + 1 / 2 ^ 199 := by have := pm bu bd; linarith only [this, hR0]
  have bfg : |u * d + g| ≤ 4942 / 1000 * |S| + 1647 / 1000 * |ρ| + 1 / 2 ^ 198 := by
    have := abs_add_le (u * d) g; linarith only [this, bud, bg]
  have df : |f - (u * d + sh * c)| ≤ U * (989 / 100 * |S| + 167 / 100 * |ρ|) + 1 / 2 ^ 198 := by
    rw [show f - (u * d + sh * c) = (f - (u * d + g)) + (g - sh * c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith only [ef, eg, bfg, bg0, hS0, hR0]
  have bf : |f| ≤ 4943 / 1000 * |S| + 1648 / 1000 * |ρ| + 1 / 2 ^ 197 := by
    have := abs_le_of_sub ef; rw [hU] at this; linarith only [this, bfg, hS0, hR0]
  have ds : |s - X| ≤ U * X + 1 / 2 ^ 200 := by rw [hX]; rwa [abs_of_nonneg (mul_self_nonneg t)] at es
  have bs : |s| ≤ (1 + 1 / 2 ^ 50) * X + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ds; rw [abs_of_nonneg hX0, hU] at this; linarith only [this, hX0]
  have bsf : |s * f| ≤ 4944 / 1000 * (|S| * X) + 1649 / 1000 * (|ρ| * X) + 1 / 2 ^ 190 := by
    have := pm bs bf; linarith only [this, hA0, hB0, hS, hR1, hX1]
  -- the tail
  have b1 : |h' + sl| ≤ U * (302 / 100 * |S| + 101 / 100 * |ρ|) + 1 / 2 ^ 199 := by
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith only [bh', hsl, bsh, hS0, hR0]
  have b2 : |pl * t + u'| ≤ U * (231 / 100 * |ρ|) + 1 / 2 ^ 200 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bplt, bu', hR0]
  have b3 : |m1 + m2| ≤ U * (303 / 100 * |S| + 334 / 100 * |ρ|) + 1 / 2 ^ 197 := by
    have h1 := abs_le_of_sub e1
    have h2 := abs_le_of_sub e2
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith only [b1, b2, h1, h2, hS0, hR0]
  have b4 : |m| ≤ U * (304 / 100 * |S| + 336 / 100 * |ρ|) + 1 / 2 ^ 196 := by
    have := abs_le_of_sub em
    rw [hU] at *; linarith only [b3, this, hS0, hR0]
  have dm : |m - (h' + sl + (pl * t + u'))| ≤ 1 / 2 ^ 103 * (|S| + |ρ|) + 1 / 2 ^ 195 := by
    rw [show m - (h' + sl + (pl * t + u')) =
      (m - (m1 + m2)) + ((m1 - (h' + sl)) + (m2 - (pl * t + u'))) by ring]
    have h1 := abs_add_le (m1 - (h' + sl)) (m2 - (pl * t + u'))
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith only [h1, em, e1, e2, b1, b2, b3, hS0, hR0]
  have bl0 : |s * f + m| ≤ 4944 / 1000 * (|S| * X) + 1649 / 1000 * (|ρ| * X) +
      U * (304 / 100 * |S| + 336 / 100 * |ρ|) + 1 / 2 ^ 189 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bsf, b4]
  have bl : |l| ≤ 4945 / 1000 * (|S| * X) + 1650 / 1000 * (|ρ| * X) +
      U * (305 / 100 * |S| + 337 / 100 * |ρ|) + 1 / 2 ^ 188 := by
    have := abs_le_of_sub el
    rw [hU] at *; linarith only [this, bl0, hA0, hB0, hS0, hR0]
  constructor
  · -- the parts of size `X`
    have hsf := pm bs df
    have hs1 := pm ds bg0
    have hs2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dsh) bc
    have hs3 := pm (le_refl |S|) kc
    have hp1 := pm ds bud
    have hp2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dPt) bd
    have hp3 := pm hC kd
    have hplt := pm tP hTR
    rw [show h + l - (S * Real.cos ρ + C * Real.sin ρ) =
      (sh + sl - S) + (ph + pl - P) * t + (l - (s * f + m)) + (m - (h' + sl + (pl * t + u'))) +
      s * (f - (u * d + sh * c)) + (s - X) * (sh * c) + X * (sh - S) * c +
      S * (X * c - (Real.cos ρ - 1)) + (s - X) * (u * d) + X * (u - ρ * C) * d +
      C * (ρ * X * d - (Real.sin ρ - ρ)) by rw [eh', eu', hP, hρ]; ring]
    have a1 := abs_add_le (sh + sl - S) ((ph + pl - P) * t)
    have a2 := abs_add_le (sh + sl - S + (ph + pl - P) * t) (l - (s * f + m))
    have a3 := abs_add_le (sh + sl - S + (ph + pl - P) * t + (l - (s * f + m)))
      (m - (h' + sl + (pl * t + u')))
    generalize sh + sl - S + (ph + pl - P) * t + (l - (s * f + m)) + (m - (h' + sl + (pl * t + u'))) = z1 at a3 ⊢
    have a4 := abs_add_le z1 (s * (f - (u * d + sh * c)))
    generalize z1 + s * (f - (u * d + sh * c)) = z2 at a4 ⊢
    have a5 := abs_add_le z2 ((s - X) * (sh * c))
    generalize z2 + (s - X) * (sh * c) = z3 at a5 ⊢
    have a6 := abs_add_le z3 (X * (sh - S) * c)
    generalize z3 + X * (sh - S) * c = z4 at a6 ⊢
    have a7 := abs_add_le z4 (S * (X * c - (Real.cos ρ - 1)))
    generalize z4 + S * (X * c - (Real.cos ρ - 1)) = z5 at a7 ⊢
    have a8 := abs_add_le z5 ((s - X) * (u * d))
    generalize z5 + (s - X) * (u * d) = z6 at a8 ⊢
    have a9 := abs_add_le z6 (X * (u - ρ * C) * d)
    generalize z6 + X * (u - ρ * C) * d = z7 at a9 ⊢
    refine (abs_add_le _ _).trans ?_
    rw [abs_zero]
    rw [hU] at *
    linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, hsf, hs1, hs2, hs3, hp1, hp2, hp3, hplt, tS, el, bl0,
      dm, hA, hB, hA0, hB0, hA1, hB1, hS0, hR0, hS, hR1, hX0, hX1]
  · rw [abs_zero]
    rw [hU] at *
    linarith only [bl, hA, hB, hA0, hB0, hS0, hR0]

end Mathri.Pi
