/-
The bound of the Taylor branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2T`), on
real numbers, in two ranges of `x = qh`:

* `x ≤ 23/6400` (`k2T_A`): each rounding within `u·|exact| + η`; the error is at most
  `2.17·u·x³ ≤ 0.93·2^-68·x`;
* `23/6400 ≤ x ≤ 129/32768` (`k2T_B`): each rounding within half the spacing of the binade below
  a power of two that bounds its exact value (`S < 2^-15`, `S·P < 2^-17`, the rest `< 2^-25`);
  the error is at most `0.96·2^-68·x`.

Both against `arctan(x + l) ≥ 0.9999·x` (`a64_atan_lb2`).
-/
module

public import Mathri.Atan.F64.CR.FastKerT

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000


private theorem a64_ηx {x : ℝ} (hx0 : 1 / 2 ^ 56 ≤ x) : η ≤ x / 2 ^ 1000 ∧ 0 ≤ η := by
  have := a64_η
  have : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 56 / 2 ^ 1000 := by norm_num
  exact ⟨by linarith only [this, hx0, a64_η], by positivity⟩

/-- `|x·v| ≤ x·B` from `|v| ≤ B`, `x ≥ 0`. -/
private theorem a64_xmul {x v B : ℝ} (hx : 0 ≤ x) (h : |v| ≤ B) : |x * v| ≤ x * B := by
  rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left h hx

/-- **The Taylor branch for `x ≤ 23/6400`.** -/
theorem k2T_A {x l S P m y z w L : ℝ} (hx0 : 1 / 2 ^ 56 ≤ x) (hxA : x ≤ 23 / 6400)
    (hl : |l| ≤ x / 2 ^ 50) (eS : |S - x * x| ≤ u * |x * x| + η)
    (eP : |P - a64P9 (x * x)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 66) (hP : |P| ≤ 33334 / 100000)
    (em : |m - S * P| ≤ u * |S * P| + η) (ey : |y - x * m| ≤ u * |x * m| + η)
    (ez : |z - S * l| ≤ u * |S * l| + η) (ew : |w - (y - z)| ≤ u * |y - z| + η)
    (eL : |L - (l + w)| ≤ u * |l + w| + η) :
    |x + L - Real.arctan (x + l)| ≤ Real.arctan (x + l) / 2 ^ 68 ∧ |L| ≤ x / 2 ^ 17 := by
  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  obtain ⟨hηx, hη0⟩ := a64_ηx hx0
  have hη1 : η ≤ 1 / 2 ^ 1000 := by have := a64_η; linarith only [this]
  have hx1 : x ≤ 129 / 32768 := by linarith only [hxA]
  have hlb := a64_atan_lb2 hxp hx1 hl
  have hs0 : 0 ≤ x * x := mul_self_nonneg x
  have hs1 : x * x ≤ 529 / 40960000 := by
    have := mul_le_mul hxA hxA hxp.le (by norm_num); linarith only [this]
  have hk := k2T_real hx0 hx1 hl eS (by rw [abs_of_nonneg hs0]; rw [u_eq]; linarith only [hs1, hη1])
    eP hP em ey ez ew eL
  rw [abs_of_nonneg hs0] at eS hk
  rw [u_eq] at eS em ey ez ew eL hk
  generalize η = e at hηx hη0 hη1 eS em ey ez ew eL hk
  have hS : |S| ≤ 100001 / 100000 * (529 / 40960000) := by
    have := abs_le_of_sub eS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1, hη1]
  have hSP : |S * P| ≤ 100001 / 100000 * (529 / 40960000) * (33334 / 100000) := pm hS hP
  have hm : |m| ≤ 333345 / 1000000 * (529 / 40960000) := by
    have := abs_le_of_sub em; linarith only [this, hSP, hη1]
  have hxm : |x * m| ≤ x * (333345 / 1000000 * (529 / 40960000)) := a64_xmul hxp.le hm
  have hy : |y| ≤ x * (333346 / 1000000 * (529 / 40960000)) := by
    have := abs_le_of_sub ey; linarith only [this, hxm, hηx, hxp]
  have hSl : |S * l| ≤ 100001 / 100000 * (529 / 40960000) * (x / 2 ^ 50) := pm hS hl
  have hz : |z| ≤ x * (1 / 1000000 * (529 / 40960000)) := by
    have := abs_le_of_sub ez; linarith only [this, hSl, hηx, hxp]
  have hyz : |y - z| ≤ x * (333347 / 1000000 * (529 / 40960000)) :=
    (abs_sub _ _).trans (by linarith only [hy, hz])
  have hw : |w| ≤ x * (333348 / 1000000 * (529 / 40960000)) := by
    have := abs_le_of_sub ew; linarith only [this, hyz, hηx, hxp]
  have hlw : |l + w| ≤ x / 2 ^ 50 + x * (333348 / 1000000 * (529 / 40960000)) :=
    (abs_add_le _ _).trans (by linarith only [hl, hw])
  have hL : |L| ≤ x / 2 ^ 17 := by
    have := abs_le_of_sub eL; linarith only [this, hlw, hηx, hxp]
  have hxe : x * e ≤ e := mul_le_of_le_one_left hη0 (by linarith only [hx1])
  have h1 : x * (1 / 9007199254740992 * |S * P| + e) ≤
      x * (1 / 9007199254740992 * (100001 / 100000 * (529 / 40960000) * (33334 / 100000))) + e := by
    have : x * (1 / 9007199254740992 * |S * P|) ≤
        x * (1 / 9007199254740992 * (100001 / 100000 * (529 / 40960000) * (33334 / 100000))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hSP]) hxp.le
    rw [mul_add]; linarith only [this, hxe]
  have h2 : x * ((1 / 9007199254740992 * (x * x) + e) * (33334 / 100000)) ≤
      x * (1 / 9007199254740992 * (529 / 40960000) * (33334 / 100000)) + e := by
    have : x * (1 / 9007199254740992 * (x * x) * (33334 / 100000)) ≤
        x * (1 / 9007199254740992 * (529 / 40960000) * (33334 / 100000)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs1]) hxp.le
    have h3 : x * (e * (33334 / 100000)) ≤ x * e :=
      mul_le_mul_of_nonneg_left (by linarith only [hη0]) hxp.le
    rw [add_mul, mul_add]; linarith only [this, h3, hxe]
  have h3 : x * (x * x * (1 / 2 ^ 54 + 1 / 2 ^ 66)) ≤
      x * ((529 / 40960000) * (1 / 2 ^ 54 + 1 / 2 ^ 66)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 (by norm_num)) hxp.le
  refine ⟨?_, hL⟩
  have hfin := hk.trans (by linarith only [h1, h2, h3, ey, hxm, ew, hyz, eL, hlw, hηx, hxp] :
    _ ≤ x * (1 / 9007199254740992 * (333345 / 1000000 * (529 / 40960000)) +
      1 / 9007199254740992 * (333347 / 1000000 * (529 / 40960000)) +
      1 / 9007199254740992 * (1 / 2 ^ 50 + 333348 / 1000000 * (529 / 40960000)) +
      1 / 9007199254740992 * (100001 / 100000 * (529 / 40960000) * (33334 / 100000)) +
      1 / 9007199254740992 * (529 / 40960000) * (33334 / 100000) +
      (529 / 40960000) * (1 / 2 ^ 54 + 1 / 2 ^ 66) + 1 / 2 ^ 77 + 8 / 2 ^ 1000))
  linarith only [hfin, hlb, hxp]

/-- **The Taylor branch for `23/6400 ≤ x ≤ 129/32768`**, from the binade bounds of the
roundings. -/
theorem k2T_B {x l S P m y z w L : ℝ} (hx0 : 23 / 6400 ≤ x) (hx1 : x ≤ 129 / 32768)
    (hl : |l| ≤ x / 2 ^ 50) (eS : |S - x * x| ≤ 1 / 2 ^ 69)
    (eP : |P - a64P9 (x * x)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 66) (hP : |P| ≤ 33334 / 100000)
    (em : |m - S * P| ≤ 1 / 2 ^ 71) (ey : |y - x * m| ≤ 1 / 2 ^ 79)
    (ez : |z - S * l| ≤ u * |S * l| + η) (ew : |w - (y - z)| ≤ 1 / 2 ^ 79)
    (eL : |L - (l + w)| ≤ 1 / 2 ^ 79) :
    |x + L - Real.arctan (x + l)| ≤ Real.arctan (x + l) / 2 ^ 68 := by
  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  have hlb := a64_atan_lb2 hxp hx1 hl
  have hs1 : x * x ≤ (16641 / 1073741824 : ℝ) := by
    have := mul_le_mul hx1 hx1 hxp.le (by norm_num); linarith only [this]
  have hk := k2T_real (le_trans (by norm_num) hx0) hx1 hl eS (by norm_num) eP hP em ey ez ew eL
  have hss : x * (x * x * (1 / 2 ^ 54 + 1 / 2 ^ 66)) ≤ x * ((16641 / 1073741824 : ℝ) * (1 / 2 ^ 54 + 1 / 2 ^ 66)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 (by norm_num)) hxp.le
  have h3 : (3 : ℝ) / 2 ^ 79 ≤ x * (3 / 2 ^ 79 * (6400 / 23)) := by
    have := mul_le_mul_of_nonneg_right hx0 (show (0 : ℝ) ≤ 3 / 2 ^ 79 * (6400 / 23) by norm_num)
    linarith only [this]
  have hfin := hk.trans (by linarith only [hss, h3] :
    _ ≤ x * (3 / 2 ^ 79 * (6400 / 23) + 1 / 2 ^ 71 + 1 / 2 ^ 69 * (33334 / 100000) +
      (16641 / 1073741824 : ℝ) * (1 / 2 ^ 54 + 1 / 2 ^ 66) + 1 / 2 ^ 77))
  linarith only [hfin, hlb, hxp]

/-- The size of `L` in the second range. -/
theorem k2T_BL {x l S P m y z w L : ℝ} (hx0 : 23 / 6400 ≤ x) (hx1 : x ≤ 129 / 32768)
    (hl : |l| ≤ x / 2 ^ 50) (eS : |S - x * x| ≤ 1 / 2 ^ 69) (hP : |P| ≤ 33334 / 100000)
    (em : |m - S * P| ≤ 1 / 2 ^ 71) (ey : |y - x * m| ≤ 1 / 2 ^ 79)
    (ez : |z - S * l| ≤ u * |S * l| + η) (ew : |w - (y - z)| ≤ 1 / 2 ^ 79)
    (eL : |L - (l + w)| ≤ 1 / 2 ^ 79) : |L| ≤ x / 2 ^ 17 := by
  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  have hs1 : x * x ≤ 16641 / 1073741824 := by
    have := mul_le_mul hx1 hx1 hxp.le (by norm_num); linarith only [this]
  have hS : |S| ≤ 16641 / 1073741824 + 1 / 2 ^ 69 := by
    have := abs_le_of_sub eS; rw [abs_of_nonneg (mul_self_nonneg x)] at this
    linarith only [this, hs1]
  have hm : |m| ≤ (16641 / 1073741824 + 1 / 2 ^ 69) * (33334 / 100000) + 1 / 2 ^ 71 := by
    have := abs_le_of_sub em; linarith only [this, pm hS hP]
  have hxm := a64_xmul hxp.le hm
  replace ez := weaken_η ez
  have hz : |z| ≤ 1 / 2 ^ 60 := by
    have := abs_le_of_sub ez
    have h2 := pm hS hl
    linarith only [this, h2, hx1]
  have h3 : (4 : ℝ) / 2 ^ 79 + 1 / 2 ^ 60 ≤ x * (1 / 2 ^ 30) := by
    have := mul_le_mul_of_nonneg_right hx0 (show (0 : ℝ) ≤ 1 / 2 ^ 30 by norm_num)
    linarith only [this]
  have := abs_le_of_sub eL
  have := abs_le_of_sub ew
  have := abs_le_of_sub ey
  have h4 := abs_add_le l w
  have h5 := abs_sub y z
  linarith
end Mathri.Atan
