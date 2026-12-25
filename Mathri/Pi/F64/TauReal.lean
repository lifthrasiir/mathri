/-
The kernel of the binary64 `tanpi` (`Mathri.Pi.F64.TauKernel`), on real numbers: `τ = tan(πt)` in two
parts and to `2^-42` in one, and a side `A + B·τ` of the quotient on them. `U = 2^-53`.
-/
module

public import Mathri.Real.PiBounds
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Poly
import Mathri.Real.CosTaylor
import Mathri.Pi.F64.RowReal

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

set_option maxRecDepth 20000

private theorem cos_taylor8 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320)| ≤ |v| ^ 10 / 3628800 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 9
  rw [show 9 + 1 = 2 * 4 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- Four terms of `(tan r / r - 1)/r²`. -/
noncomputable def tauP (Y : ℝ) : ℝ := 1 / 3 + Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835)))

/-- **`tan r`** against its series, near zero. -/
theorem tau_series {r Y : ℝ} (hY : Y = r * r) (h1 : |r| ≤ 1 / 81) :
    |Real.tan r - (r + r * Y * tauP Y)| ≤ 1 / 2 ^ 54 * (|r| * Y) := by
  have h0 : 0 ≤ Y := hY ▸ mul_self_nonneg r
  have hr0 := abs_nonneg r
  have hY1 : Y ≤ 1 / 6561 := by
    rw [hY, ← abs_mul_abs_self]
    exact (mul_le_mul h1 h1 hr0 (by norm_num)).trans (by norm_num)
  have hc : 9999 / 10000 ≤ Real.cos r := by
    have := Real.one_sub_sq_div_two_le_cos (x := r)
    rw [sq, ← hY] at this; linarith only [this, hY1]
  have hT := sin_taylor7 r
  have hC := cos_taylor8 r
  have h9 : |r| ^ 9 = |r| * Y * (Y * Y * Y) := by
    rw [hY, show |r| ^ 9 = |r| * (|r| * |r|) ^ 4 by ring, abs_mul_abs_self]; ring
  have h10 : |r| ^ 10 = Y * (Y * Y * Y * Y) := by
    rw [hY, show |r| ^ 10 = (|r| * |r|) ^ 5 by ring, abs_mul_abs_self]; ring
  rw [h9] at hT; rw [h10] at hC
  have hB0 : 0 ≤ |r| * Y := mul_nonneg hr0 h0
  have y2 : Y * Y ≤ 1 / 6561 ^ 2 := (mul_le_mul hY1 hY1 h0 (by norm_num)).trans (by norm_num)
  have y3 : Y * Y * Y ≤ 1 / 6561 ^ 3 :=
    (mul_le_mul y2 hY1 h0 (by norm_num)).trans (by norm_num)
  have y4 : Y * Y * Y * Y ≤ 1 / 6561 ^ 4 :=
    (mul_le_mul y3 hY1 h0 (by norm_num)).trans (by norm_num)
  have y30 : 0 ≤ Y * Y * Y := by positivity
  have y40 : 0 ≤ Y * Y * Y * Y := by positivity
  have hP : |1 + Y * tauP Y| ≤ 2 := by
    unfold tauP
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [h0, hY1, y2, y3, y4]
  -- the polynomials' own difference
  have hD : |(1 - Y / 6 + Y ^ 2 / 120 - Y ^ 3 / 5040) - (1 + Y * tauP Y) *
      (1 - Y / 2 + Y ^ 2 / 24 - Y ^ 3 / 720 + Y ^ 4 / 40320)| ≤ Y * (Y * Y * Y) * (1 / 300000) := by
    have e : (1 - Y / 6 + Y ^ 2 / 120 - Y ^ 3 / 5040) - (1 + Y * tauP Y) *
      (1 - Y / 2 + Y ^ 2 / 24 - Y ^ 3 / 720 + Y ^ 4 / 40320) = Y * (Y * Y * Y) *
        (-1 / 362880 + Y * (16081 / 1814400 + Y * (-457 / 544320 + Y * (3319 / 114307200 - Y * (31 / 57153600))))) := by
      unfold tauP; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y * (Y * Y * Y))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;> nlinarith only [h0, hY1, y2, y3, y4, y30, y40, mul_nonneg h0 h0]
  have key : |Real.sin r - (r + r * Y * tauP Y) * Real.cos r| ≤ 1 / 2 ^ 55 * (|r| * Y) := by
    have e : Real.sin r - (r + r * Y * tauP Y) * Real.cos r =
        (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040)) -
          r * ((1 + Y * tauP Y) * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320))) +
          r * ((1 - Y / 6 + Y ^ 2 / 120 - Y ^ 3 / 5040) - (1 + Y * tauP Y) *
            (1 - Y / 2 + Y ^ 2 / 24 - Y ^ 3 / 720 + Y ^ 4 / 40320)) := by rw [hY]; ring
    rw [e]
    have k1 := pm (le_refl |r|) (pm hP hC)
    have k2 := pm (le_refl |r|) hD
    refine (abs_add_le _ _).trans ?_
    have k3 := abs_sub (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040))
      (r * ((1 + Y * tauP Y) * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320))))
    have j3 := mul_le_mul_of_nonneg_left y3 hB0
    have j4 := mul_le_mul_of_nonneg_left y4 hB0
    linarith only [hT, k1, k2, k3, j3, j4, hB0]
  have hc0 : 0 < Real.cos r := by linarith only [hc]
  have e2 : Real.tan r - (r + r * Y * tauP Y) = (Real.sin r - (r + r * Y * tauP Y) * Real.cos r) / Real.cos r := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [e2, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54) hB0)
  linarith only [this, hB0]

/-! ## `τ` -/

/-- **`τ` in two parts and roughly**: `rh + tl` and `ra` against `tan r`, for `r = πt`. -/
theorem tau_real {t X r Y rh rl s w p tl ra T a : ℝ} (hr : r = t * Real.pi) (hX : X = t * t) (hY : Y = r * r)
    (hT : T = Real.tan r) (h1 : |r| ≤ 12273 / 1000000)
    (hrl : |rl| ≤ 14 / 10 * (1 / 9007199254740992) * |rh| + 1 / 2 ^ 195)
    (hred : |rh + rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 135)
    (es : |s - t * t| ≤ 1 / 9007199254740992 * |t * t| + 1 / 2 ^ 200)
    (ew : |w - rh * s| ≤ 1 / 9007199254740992 * |rh * s| + 1 / 2 ^ 200)
    (ep : |p - Real.pi ^ 2 * tauP Y| ≤ 45 / 10 * (1 / 9007199254740992))
    (et : |tl - (w * p + rl)| ≤ 1 / 9007199254740992 * |w * p + rl| + 1 / 2 ^ 200)
    (ha : |a - Real.pi ^ 2 * (1 / 3 + Y * (2 / 15))| ≤ 1 / 10 ^ 14)
    (ea : |ra - (w * a + rh)| ≤ 1 / 9007199254740992 * |w * a + rh| + 1 / 2 ^ 200) :
    |tl - (T - rh)| ≤ 1 / 9007199254740992 * (25 / 10 * (|r| * Y)) + 1 / 2 ^ 101 * |r| + 1 / 2 ^ 134 ∧
      |tl| ≤ 3346 / 10000 * (|r| * Y) + 1 / 2 ^ 52 * |r| + 1 / 2 ^ 134 ∧
      |T - rh| ≤ 3345 / 10000 * (|r| * Y) + 1 / 2 ^ 52 * |r| + 1 / 2 ^ 134 ∧ |T| ≤ 10001 / 10000 * |r| ∧
      |ra - T| ≤ 195 / 10 ^ 15 * |r| + 1 / 2 ^ 134 := by
  have hR0 := abs_nonneg r
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hY0 : 0 ≤ Y := hY ▸ mul_self_nonneg r
  have hYX : Y = Real.pi ^ 2 * X := by rw [hY, hr, hX]; ring
  have hp1 : 98695 / 10000 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_d6]
  have hp2 : Real.pi ^ 2 ≤ 98697 / 10000 := by nlinarith only [Real.pi_lt_d4, Real.pi_pos]
  have hY1 : Y ≤ 1507 / 10000000 := by
    rw [hY, ← abs_mul_abs_self]
    exact (mul_le_mul h1 h1 hR0 (by norm_num)).trans (by norm_num)
  have hXY : X ≤ 10133 / 100000 * Y := by
    have := mul_le_mul_of_nonneg_right hp1 hX0; rw [← hYX] at this; linarith only [this, hX0]
  have hX1 : X ≤ 1 / 65000 := by linarith only [hXY, hY1]
  have hB0 : 0 ≤ |r| * Y := mul_nonneg hR0 hY0
  have hB1 : |r| * Y ≤ 1507 / 10000000 * |r| := by
    have := mul_le_mul_of_nonneg_left hY1 hR0; linarith only [this]
  have hBX : |r| * X ≤ 10133 / 100000 * (|r| * Y) := by
    have := mul_le_mul_of_nonneg_left hXY hR0; linarith only [this]
  have hBX0 : 0 ≤ |r| * X := mul_nonneg hR0 hX0
  have ht0 := tau_series hY (h1.trans (by norm_num))
  rw [← hT] at ht0
  have hP0 : 0 ≤ tauP Y := by unfold tauP; positivity
  have hP1 : tauP Y ≤ 33336 / 100000 := by
    have h2 : Y * (62 / 2835) ≤ 1 / 1000 := by linarith only [hY1]
    have h3 : Y * (17 / 315 + Y * (62 / 2835)) ≤ 1 / 1000 := by
      have := mul_le_mul hY1 (show 17 / 315 + Y * (62 / 2835) ≤ 1 by linarith only [h2]) (by positivity) (by norm_num)
      linarith only [this]
    have h4 : Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835))) ≤ 1507 / 10000000 * (1344 / 10000) :=
      mul_le_mul hY1 (by linarith only [h3]) (by positivity) (by norm_num)
    unfold tauP; linarith only [h4]
  have hPa : |tauP Y| ≤ 33336 / 100000 := by rwa [abs_of_nonneg hP0]
  -- the pieces
  have hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 134 := by
    have k1 := abs_le_of_sub hred
    have k2 : |rh| ≤ |rh + rl| + |rl| := by have := abs_sub (rh + rl) rl; rwa [add_sub_cancel_right] at this
    linarith only [k1, k2, hrl, hR0, abs_nonneg rh]
  have hrl' : |rl| ≤ 1401 / 1000 * (1 / 9007199254740992) * |r| + 1 / 2 ^ 180 := by
    linarith only [hrl, hrh, hR0]
  have hrd : |rh - r| ≤ 1402 / 1000 * (1 / 9007199254740992) * |r| + 11 / 10 / 2 ^ 135 := by
    rw [show rh - r = (rh + rl - r) - rl by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [hred, hrl', hR0]
  have ds : |s - X| ≤ 1 / 9007199254740992 * X + 1 / 2 ^ 200 := by
    rw [hX]; rwa [abs_of_nonneg (mul_self_nonneg t)] at es
  have bs : |s| ≤ (1 + 1 / 2 ^ 50) * X + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ds; rw [abs_of_nonneg hX0] at this; linarith only [this, hX0]
  have bws : |rh * s| ≤ (1 + 1 / 2 ^ 48) * (|r| * X) + 1 / 2 ^ 149 := by
    have := pm hrh bs; linarith only [this, hBX0, hX1, hX0, h1, hR0]
  have dw : |w - r * X| ≤ 3403 / 1000 * (1 / 9007199254740992) * (|r| * X) + 1 / 2 ^ 148 := by
    rw [show w - r * X = (w - rh * s) + (rh - r) * s + r * (s - X) by ring]
    have k1 := pm hrd bs
    have k2 := pm (le_refl |r|) ds
    have k3 := abs_add_le (w - rh * s) ((rh - r) * s)
    refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2, k3, ew, bws, hBX0, hX1, hX0, h1, hR0]
  have hrX : |r * X| ≤ |r| * X := by rw [abs_mul, abs_of_nonneg hX0]
  have bw : |w| ≤ (1 + 1 / 2 ^ 50) * (|r| * X) + 1 / 2 ^ 148 := by
    have := abs_le_of_sub dw; linarith only [this, hrX, hBX0]
  have hpP : |Real.pi ^ 2 * tauP Y| ≤ 32902 / 10000 := by
    have := pm (show |Real.pi ^ 2| ≤ 98697 / 10000 by rwa [abs_of_nonneg (by positivity)]) hPa
    linarith only [this]
  have bp : |p| ≤ 32903 / 10000 := by have := abs_le_of_sub ep; linarith only [this, hpP]
  have bwp : |w * p| ≤ 32904 / 10000 * (|r| * X) + 1 / 2 ^ 146 := by
    have := pm bw bp; linarith only [this, hBX0]
  -- the main term, `r·Y·P = r·X·(π²·P)`
  have dm : |w * p - r * Y * tauP Y| ≤
      1 / 9007199254740992 * (1 / 100 * (|r| * Y) + (3403 / 1000 * (32903 / 10000) + 45 / 10) * (|r| * X)) + 1 / 2 ^ 145 := by
    rw [hYX, show w * p - r * (Real.pi ^ 2 * X) * tauP (Real.pi ^ 2 * X) =
      (w - r * X) * p + r * X * (p - Real.pi ^ 2 * tauP (Real.pi ^ 2 * X)) by ring, ← hYX]
    have k1 := pm dw bp
    have k2 := pm hrX ep
    refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2, hBX0, hB0]
  have bT : |T - r| ≤ 33337 / 100000 * (|r| * Y) := by
    have k1 := pm (show |r * Y| ≤ |r| * Y by rw [abs_mul, abs_of_nonneg hY0]) hPa
    rw [show T - r = (T - (r + r * Y * tauP Y)) + r * Y * tauP Y by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [k1, ht0, hB0]
  have bwl : |w * p + rl| ≤ 33343 / 100000 * (|r| * Y) + 1401 / 1000 * (1 / 9007199254740992) * |r| + 1 / 2 ^ 145 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bwp, hrl', hBX, hB0, hBX0, hR0]
  have g1 : |tl - (T - rh)| ≤ 1 / 9007199254740992 * (25 / 10 * (|r| * Y)) + 1 / 2 ^ 101 * |r| + 1 / 2 ^ 134 := by
    rw [show tl - (T - rh) = (tl - (w * p + rl)) + (w * p - r * Y * tauP Y) + (rh + rl - r) -
      (T - (r + r * Y * tauP Y)) by ring]
    have k1 := abs_add_le (tl - (w * p + rl)) (w * p - r * Y * tauP Y)
    have k2 := abs_add_le (tl - (w * p + rl) + (w * p - r * Y * tauP Y)) (rh + rl - r)
    refine (abs_sub _ _).trans ?_
    linarith only [k1, k2, et, bwl, dm, hred, ht0, hBX, hB0, hR0]
  refine ⟨g1, ?_, ?_, ?_, ?_⟩
  · have := abs_le_of_sub et
    linarith only [this, bwl, hB0, hR0]
  · rw [show T - rh = (T - r) - (rh - r) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [bT, hrd, hB0, hR0]
  · have := abs_le_of_sub bT
    linarith only [this, hB1, hB0, hR0]
  · -- the rough one
    have q0 : |Y * (Y * (Y * (17 / 315 + Y * (62 / 2835))))| ≤ 1865 / 10 ^ 16 := by
      have h2 : Y * (62 / 2835) ≤ 1 / 100000 := by linarith only [hY1]
      have h3 : Y * (17 / 315 + Y * (62 / 2835)) ≤ 82 / 10000000 := by
        have := mul_le_mul hY1 (show 17 / 315 + Y * (62 / 2835) ≤ 54 / 1000 by linarith only [h2]) (by positivity) (by norm_num)
        linarith only [this]
      have h30 : 0 ≤ Y * (17 / 315 + Y * (62 / 2835)) := by positivity
      have k := mul_le_mul (mul_le_mul hY1 hY1 hY0 (by norm_num)) h3 h30 (by norm_num)
      rw [abs_of_nonneg (by positivity)]
      linarith only [k]
    have ba : |a| ≤ 33 / 10 := by
      have k := abs_le_of_sub ha
      rw [abs_of_nonneg (show 0 ≤ Real.pi ^ 2 * (1 / 3 + Y * (2 / 15)) by positivity)] at k
      have := mul_le_mul hp2 (show 1 / 3 + Y * (2 / 15) ≤ 33336 / 100000 by linarith only [hY1]) (by positivity) (by norm_num)
      linarith only [k, this]
    have dwa : |w * a - r * Y * (1 / 3 + Y * (2 / 15))| ≤ 1 / 10 ^ 16 * |r| + 1 / 2 ^ 146 := by
      rw [show w * a - r * Y * (1 / 3 + Y * (2 / 15)) =
        (w - r * X) * a + r * X * (a - Real.pi ^ 2 * (1 / 3 + Y * (2 / 15))) by rw [hYX]; ring]
      have k1 := pm dw ba
      have k2 := pm hrX ha
      refine (abs_add_le _ _).trans ?_
      linarith only [k1, k2, hBX, hB1, hBX0, hR0]
    have bwa : |w * a + rh| ≤ 11 / 10 * |r| + 1 / 2 ^ 133 := by
      have k1 := pm bw ba
      refine (abs_add_le _ _).trans ?_
      linarith only [k1, hrh, hBX, hB1, hR0]
    have hq := pm (le_refl |r|) q0
    rw [show ra - T = (ra - (w * a + rh)) + (w * a - r * Y * (1 / 3 + Y * (2 / 15))) + (rh - r) -
      (T - (r + r * Y * tauP Y)) -
      r * (Y * (Y * (Y * (17 / 315 + Y * (62 / 2835))))) by unfold tauP; ring]
    have k1 := abs_add_le (ra - (w * a + rh)) (w * a - r * Y * (1 / 3 + Y * (2 / 15)))
    have k2 := abs_add_le (ra - (w * a + rh) + (w * a - r * Y * (1 / 3 + Y * (2 / 15)))) (rh - r)
    have k3 := abs_sub (ra - (w * a + rh) + (w * a - r * Y * (1 / 3 + Y * (2 / 15))) + (rh - r)) (T - (r + r * Y * tauP Y))
    refine (abs_sub _ _).trans ?_
    linarith only [k1, k2, k3, ea, bwa, dwa, hrd, ht0, hq, hB1, hB0, hR0]

/-! ## A side -/

/-- **A side in two parts**, `h + l ≈ A + B·T`. -/
theorem tauSide_real {A B A0 A1 B0 B1 rh tl T R Y u u' h h' m1 m2 m l : ℝ} (hA1 : |A1| ≤ 1 / 2 ^ 52 * |A0|)
    (hB1 : |B1| ≤ 1 / 2 ^ 52 * |B0|) (tA : |A0 + A1 - A| ≤ 1 / 2 ^ 100 * |A|)
    (tB : |B0 + B1 - B| ≤ 1 / 2 ^ 100 * |B|) (hB : |B| ≤ 1) (hR0 : 0 ≤ R) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (brh : |rh| ≤ (1 + 1 / 2 ^ 50) * R + 1 / 2 ^ 134)
    (dt : |tl - (T - rh)| ≤ 1 / 9007199254740992 * (25 / 10 * (R * Y)) + 1 / 2 ^ 101 * R + 1 / 2 ^ 134)
    (bt : |tl| ≤ 3346 / 10000 * (R * Y) + 1 / 2 ^ 52 * R + 1 / 2 ^ 134)
    (bT : |T - rh| ≤ 3345 / 10000 * (R * Y) + 1 / 2 ^ 52 * R + 1 / 2 ^ 134)
    (eu : |u - B0 * rh| ≤ 1 / 9007199254740992 * |B0 * rh| + 1 / 2 ^ 200) (eu' : u' = B0 * rh - u)
    (eh : |h - (A0 + u)| ≤ 1 / 9007199254740992 * |A0 + u| + 1 / 2 ^ 200) (eh' : h' = A0 + u - h)
    (e1 : |m1 - (h' + A1)| ≤ 1 / 9007199254740992 * |h' + A1| + 1 / 2 ^ 200)
    (e2 : |m2 - (B1 * rh + u')| ≤ 1 / 9007199254740992 * |B1 * rh + u'| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 9007199254740992 * |m1 + m2| + 1 / 2 ^ 200)
    (el : |l - (B0 * tl + m)| ≤ 1 / 9007199254740992 * |B0 * tl + m| + 1 / 2 ^ 200) :
    |h + l - (A + B * T)| ≤ 1 / 9007199254740992 * (36 / 10 * (|B| * R * Y)) + 1 / 2 ^ 97 * (|A| + R) + 1 / 2 ^ 132 ∧
      |l| ≤ 3347 / 10000 * (|B| * R * Y) + 1 / 2 ^ 50 * (|A| + R) + 1 / 2 ^ 132 := by
  have hA0 := abs_nonneg A
  have hB0' := abs_nonneg B
  have hBR : |B| * R ≤ R := mul_le_of_le_one_left hR0 hB
  have hBR0 : 0 ≤ |B| * R := mul_nonneg hB0' hR0
  have hZ0 : 0 ≤ |B| * R * Y := mul_nonneg hBR0 hY0
  have hZ1 : |B| * R * Y ≤ 1507 / 10000000 * R := by
    have := mul_le_mul hBR hY1 hY0 hR0; linarith only [this]
  have hi : ∀ {a a' x : ℝ}, |a'| ≤ 1 / 2 ^ 52 * |a| → |a + a' - x| ≤ 1 / 2 ^ 100 * |x| →
      |a| ≤ (1 + 1 / 2 ^ 51) * |x| ∧ |a - x| ≤ 201 / 100 / 2 ^ 53 * |x| := by
    intro a a' x h1 h2
    have k1 := abs_le_of_sub h2
    have k2 : |a| ≤ |a + a'| + |a'| := by have := abs_sub (a + a') a'; rwa [add_sub_cancel_right] at this
    have k3 : |a| ≤ (1 + 1 / 2 ^ 51) * |x| := by linarith only [k1, k2, h1, abs_nonneg a, abs_nonneg x]
    refine ⟨k3, ?_⟩
    rw [show a - x = (a + a' - x) - a' by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [h2, h1, k3, abs_nonneg x]
  obtain ⟨bA, dA⟩ := hi hA1 tA
  obtain ⟨bB, dB⟩ := hi hB1 tB
  have bBr : |B0 * rh| ≤ (1 + 1 / 2 ^ 49) * (|B| * R) + 1 / 2 ^ 133 := by
    have := pm bB brh; linarith only [this, hBR0, hB]
  have bu : |u| ≤ (1 + 1 / 2 ^ 48) * (|B| * R) + 1 / 2 ^ 132 := by
    have := abs_le_of_sub eu; linarith only [this, bBr, hBR0]
  have bu' : |u'| ≤ 101 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 185 := by
    rw [eu', abs_sub_comm]; linarith only [eu, bBr, hBR0]
  have bh' : |h'| ≤ 101 / 100 / 2 ^ 53 * (|A| + |B| * R) + 1 / 2 ^ 184 := by
    rw [eh', abs_sub_comm]
    have := abs_add_le A0 u
    linarith only [eh, this, bA, bu, hA0, hBR0]
  have bA1 : |A1| ≤ 201 / 100 / 2 ^ 53 * |A| := by linarith only [hA1, bA, hA0]
  have bB1 : |B1 * rh| ≤ 201 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 184 := by
    have k : |B1| ≤ 2005 / 1000 / 2 ^ 53 * |B| := by linarith only [hB1, bB, hB0']
    have := pm k brh; linarith only [this, hBR0, hB]
  have b1 : |h' + A1| ≤ 303 / 100 / 2 ^ 53 * |A| + 101 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 184 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bh', bA1, hA0, hBR0]
  have b2 : |B1 * rh + u'| ≤ 303 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 183 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bB1, bu', hBR0]
  have b3 : |m1 + m2| ≤ 305 / 100 / 2 ^ 53 * |A| + 406 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 182 := by
    have h1 := abs_le_of_sub e1
    have h2 := abs_le_of_sub e2
    refine (abs_add_le _ _).trans ?_
    linarith only [b1, b2, h1, h2, hA0, hBR0]
  have b4 : |m| ≤ 307 / 100 / 2 ^ 53 * |A| + 408 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 181 := by
    have := abs_le_of_sub em; linarith only [this, b3, hA0, hBR0]
  have dm : |m - (h' + A1 + (B1 * rh + u'))| ≤ 9 / 2 ^ 106 * (|A| + |B| * R) + 1 / 2 ^ 198 := by
    rw [show m - (h' + A1 + (B1 * rh + u')) =
      (m - (m1 + m2)) + ((m1 - (h' + A1)) + (m2 - (B1 * rh + u'))) by ring]
    have h1 := abs_add_le (m1 - (h' + A1)) (m2 - (B1 * rh + u'))
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, em, e1, e2, b1, b2, b3, hA0, hBR0]
  have bBt : |B0 * tl| ≤ 33465 / 100000 * (|B| * R * Y) + 201 / 100 / 2 ^ 53 * (|B| * R) + 1 / 2 ^ 133 := by
    have := pm bB bt; linarith only [this, hZ0, hBR0, hB]
  have bl0 : |B0 * tl + m| ≤ 33465 / 100000 * (|B| * R * Y) + 7 / 2 ^ 53 * (|A| + |B| * R) + 101 / 100 / 2 ^ 133 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bBt, b4, hA0, hBR0]
  constructor
  · have k1 := pm bB dt
    have k2 := pm dB bT
    have k3 := pm tB brh
    rw [show h + l - (A + B * T) = (A0 + A1 - A) + (B0 + B1 - B) * rh + (l - (B0 * tl + m)) +
      (m - (h' + A1 + (B1 * rh + u'))) + B0 * (tl - (T - rh)) + (B0 - B) * (T - rh) by rw [eh', eu']; ring]
    have a1 := abs_add_le (A0 + A1 - A) ((B0 + B1 - B) * rh)
    have a2 := abs_add_le (A0 + A1 - A + (B0 + B1 - B) * rh) (l - (B0 * tl + m))
    generalize A0 + A1 - A + (B0 + B1 - B) * rh + (l - (B0 * tl + m)) = z1 at a2 ⊢
    have a3 := abs_add_le z1 (m - (h' + A1 + (B1 * rh + u')))
    generalize z1 + (m - (h' + A1 + (B1 * rh + u'))) = z2 at a3 ⊢
    have a4 := abs_add_le z2 (B0 * (tl - (T - rh)))
    generalize z2 + B0 * (tl - (T - rh)) = z3 at a4 ⊢
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a3, a4, k1, k2, k3, tA, el, bl0, dm, hZ0, hZ1, hBR, hBR0, hA0, hR0, hB]
  · have := abs_le_of_sub el
    linarith only [this, bl0, hZ0, hZ1, hBR, hBR0, hA0, hR0]

/-- **A side roughly**: `sA ≈ A + B·T`. -/
theorem tauApx_real {A B A0 B0 ra T R sA : ℝ} (dA : |A0 - A| ≤ 1 / 2 ^ 51 * |A|) (dB : |B0 - B| ≤ 1 / 2 ^ 51 * |B|)
    (hB : |B| ≤ 1) (hR0 : 0 ≤ R) (bT : |T| ≤ 10001 / 10000 * R)
    (da : |ra - T| ≤ 195 / 10 ^ 15 * R + 1 / 2 ^ 134)
    (es : |sA - (B0 * ra + A0)| ≤ 1 / 9007199254740992 * |B0 * ra + A0| + 1 / 2 ^ 200) :
    |sA - (A + B * T)| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |A| + 1 / 2 ^ 133 := by
  have hA0 := abs_nonneg A
  have bB : |B0| ≤ 1 + 1 / 2 ^ 51 := by have := abs_le_of_sub dB; linarith only [this, hB]
  have bA : |A0| ≤ (1 + 1 / 2 ^ 51) * |A| := by have := abs_le_of_sub dA; linarith only [this]
  have k1 := pm bB da
  have k2 := pm (dB.trans (mul_le_of_le_one_right (by norm_num) hB)) bT
  have k3 : |B0 * ra| ≤ 11 / 10 * R + 1 / 2 ^ 133 := by
    have h1 : |ra| ≤ 105 / 100 * R + 1 / 2 ^ 134 := by have := abs_le_of_sub da; linarith only [this, bT, hR0]
    have := pm bB h1; linarith only [this, hR0]
  have k4 := abs_add_le (B0 * ra) A0
  rw [show sA - (A + B * T) = (sA - (B0 * ra + A0)) + B0 * (ra - T) + (B0 - B) * T + (A0 - A) by ring]
  have a1 := abs_add_le (sA - (B0 * ra + A0)) (B0 * (ra - T))
  have a2 := abs_add_le (sA - (B0 * ra + A0) + B0 * (ra - T)) ((B0 - B) * T)
  refine (abs_add_le _ _).trans ?_
  linarith only [a1, a2, k1, k2, k3, k4, es, dA, bA, hR0, hA0]

end Mathri.Pi
