/-
The kernel of the binary64 `tanpi` in any rounding mode (`Mathri.Pi.F64.AnyMode.TauKernel`), on real numbers:
`τ = tan(πt)` in two parts and roughly in one, as in `Mathri.Pi.F64.TauReal`, with a unit of `2^-52`.
-/
module

public import Mathri.Real.PiBounds
public import Mathri.Pi.F64.TauReal
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Poly
import Mathri.Real.CosTaylor
import Mathri.Pi.F64.RowReal

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

set_option maxRecDepth 20000

/-- **`τ` roughly**: `ra` against `tan r`, for `r = πt`. -/
private theorem tauM_rough {t X r Y rh w ra T a : ℝ} (hr : r = t * Real.pi) (hX : X = t * t) (hY : Y = r * r)
    (hY1 : Y ≤ 1507 / 10000000) (hp2 : Real.pi ^ 2 ≤ 98697 / 10000) (hBX : |r| * X ≤ 10133 / 100000 * (|r| * Y))
    (hB1 : |r| * Y ≤ 1507 / 10000000 * |r|) (ht0 : |T - (r + r * Y * tauP Y)| ≤ 1 / 2 ^ 54 * (|r| * Y))
    (hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 134)
    (hrd : |rh - r| ≤ 219 / 100 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 180)
    (dw : |w - r * X| ≤ 621 / 100 * (1 / 4503599627370496) * (|r| * X) + 1 / 2 ^ 148)
    (bw : |w| ≤ (1 + 1 / 2 ^ 49) * (|r| * X) + 1 / 2 ^ 148)
    (ha : |a - Real.pi ^ 2 * (1 / 3 + Y * (2 / 15))| ≤ 1 / 10 ^ 14)
    (ea : |ra - (w * a + rh)| ≤ 1 / 4503599627370496 * |w * a + rh| + 1 / 2 ^ 200) :
    |ra - T| ≤ 195 / 10 ^ 15 * |r| + 1 / 2 ^ 134 := by
  have hR0 := abs_nonneg r
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hY0 : 0 ≤ Y := hY ▸ mul_self_nonneg r
  have hYX : Y = Real.pi ^ 2 * X := by rw [hY, hr, hX]; ring
  have hB0 : 0 ≤ |r| * Y := mul_nonneg hR0 hY0
  have hBX0 : 0 ≤ |r| * X := mul_nonneg hR0 hX0
  have hrX : |r * X| ≤ |r| * X := by rw [abs_mul, abs_of_nonneg hX0]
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

/-- **`τ` in two parts and roughly**: `rh + tl` and `ra` against `tan r`, for `r = πt`. -/
theorem tauM_real {t X r Y rh rl s w p tl ra T a : ℝ} (hr : r = t * Real.pi) (hX : X = t * t) (hY : Y = r * r)
    (hT : T = Real.tan r) (h1 : |r| ≤ 12273 / 1000000)
    (hrd : |rh - r| ≤ 219 / 100 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 180)
    (hred : |rh + rl - r| ≤ 1 / 2 ^ 96 * |r| + 1 / 2 ^ 180)
    (ds : |s - X| ≤ 301 / 100 * (1 / 4503599627370496) * X + 1 / 2 ^ 199)
    (ew : |w - rh * s| ≤ 1 / 4503599627370496 * |rh * s| + 1 / 2 ^ 200)
    (ep : |p - Real.pi ^ 2 * tauP Y| ≤ 6 * (1 / 4503599627370496))
    (et : |tl - (w * p + rl)| ≤ 1 / 4503599627370496 * |w * p + rl| + 1 / 2 ^ 200)
    (ha : |a - Real.pi ^ 2 * (1 / 3 + Y * (2 / 15))| ≤ 1 / 10 ^ 14)
    (ea : |ra - (w * a + rh)| ≤ 1 / 4503599627370496 * |w * a + rh| + 1 / 2 ^ 200) :
    |tl - (T - rh)| ≤ 1 / 4503599627370496 * (328 / 100 * (|r| * Y)) + 1 / 2 ^ 95 * |r| + 1 / 2 ^ 134 ∧
      |tl| ≤ 3346 / 10000 * (|r| * Y) + 1 / 2 ^ 50 * |r| + 1 / 2 ^ 134 ∧
      |T - rh| ≤ 3345 / 10000 * (|r| * Y) + 1 / 2 ^ 50 * |r| + 1 / 2 ^ 134 ∧ |T| ≤ 10001 / 10000 * |r| ∧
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
    have := abs_le_of_sub hrd
    linarith only [this, hR0]
  have hrl' : |rl| ≤ 220 / 100 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 179 := by
    rw [show rl = (rh + rl - r) - (rh - r) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [hred, hrd, hR0]
  have bs : |s| ≤ (1 + 1 / 2 ^ 50) * X + 1 / 2 ^ 199 := by
    have := abs_le_of_sub ds; rw [abs_of_nonneg hX0] at this; linarith only [this, hX0]
  have bws : |rh * s| ≤ (1 + 1 / 2 ^ 48) * (|r| * X) + 1 / 2 ^ 149 := by
    have := pm hrh bs; linarith only [this, hBX0, hX1, hX0, h1, hR0]
  have dw : |w - r * X| ≤ 621 / 100 * (1 / 4503599627370496) * (|r| * X) + 1 / 2 ^ 148 := by
    rw [show w - r * X = (w - rh * s) + (rh - r) * s + r * (s - X) by ring]
    have k1 := pm hrd bs
    have k2 := pm (le_refl |r|) ds
    have k3 := abs_add_le (w - rh * s) ((rh - r) * s)
    refine (abs_add_le _ _).trans ?_
    linarith only [k1, k2, k3, ew, bws, hBX0, hX1, hX0, h1, hR0]
  have hrX : |r * X| ≤ |r| * X := by rw [abs_mul, abs_of_nonneg hX0]
  have bw : |w| ≤ (1 + 1 / 2 ^ 49) * (|r| * X) + 1 / 2 ^ 148 := by
    have := abs_le_of_sub dw; linarith only [this, hrX, hBX0]
  have hpP : |Real.pi ^ 2 * tauP Y| ≤ 32902 / 10000 := by
    have := pm (show |Real.pi ^ 2| ≤ 98697 / 10000 by rwa [abs_of_nonneg (by positivity)]) hPa
    linarith only [this]
  have bp : |p| ≤ 32903 / 10000 := by have := abs_le_of_sub ep; linarith only [this, hpP]
  have bwp : |w * p| ≤ 32904 / 10000 * (|r| * X) + 1 / 2 ^ 146 := by
    have := pm bw bp; linarith only [this, hBX0]
  -- the main term, `r·Y·P = r·X·(π²·P)`
  have dm : |w * p - r * Y * tauP Y| ≤
      1 / 4503599627370496 * (1 / 100 * (|r| * Y) + (621 / 100 * (32903 / 10000) + 6) * (|r| * X)) + 1 / 2 ^ 145 := by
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
  have bwl : |w * p + rl| ≤ 33343 / 100000 * (|r| * Y) + 220 / 100 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 145 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bwp, hrl', hBX, hB0, hBX0, hR0]
  have g1 : |tl - (T - rh)| ≤ 1 / 4503599627370496 * (328 / 100 * (|r| * Y)) + 1 / 2 ^ 95 * |r| + 1 / 2 ^ 134 := by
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
  · exact tauM_rough hr hX hY hY1 hp2 hBX hB1 ht0 hrh hrd dw bw ha ea

end Mathri.Pi
