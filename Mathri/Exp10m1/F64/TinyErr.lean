/-
The error of the tiny path of the binary64 `exp10m1`, `0 < |x| ≤ 2^-8`, on reals (the path itself:
`Mathri.Exp10m1.F64.Tiny`).

With `s = 2^200` below `2^-60` and `s = 1` above, `d = x·s` (exact), `xh = hi(d, 28)`, the
computed `Z = xh·C1H + ((d - xh)·C1H + d·S(x))` is within `2^-55·|F·s|` of `F·s`, `F = 10^x - 1`
(`tiny_core64`): `xh·C1H` and `d - xh` are exact, `x·(C1H + S(x))` is within `2^-59·|x|` of `F`
(`sPoly64_real`, the check `SPoly64OK` of the instance), and every other rounding is relative,
since the scaling keeps every product above `2^-900`. The result `RN(RN(Z)/s)` is then faithful:
in the normal range the division by `2^200` is exact, and below it the two roundings stay within
`2^-1074` (`scale_round`).
-/
module

public import Mathri.Exp10m1.F64.Fn
public import Mathri.Exp10m1.F32.Poly
import Mathri.Exp10m1.Real
import Mathri.F64.Mode
import Mathri.F64.Split
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Exp2m1.F64.Tiny

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (hi)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `lh + S` within `ε` of the Taylor polynomial of `(10^z - 1)/z` (degree 9, `log 10` from
below) on `|z| ≤ 2^-8`. -/
def SPoly64OK (lh : ℚ) (cS : List ℚ) (ε : ℚ) : Prop :=
  ∀ z ∈ Set.Icc (-(1 / 256 : ℝ)) (1 / 256), |(lh + hornerR z cS) - expT 10 (ln10Lo : ℝ) z| ≤ ε

/-- **`S` against `10^z - 1`.** -/
theorem sPoly64_real {lh : ℚ} {cS : List ℚ} {ε : ℚ} (h : SPoly64OK lh cS ε) {z : ℝ}
    (hz : |z| ≤ 1 / 256) :
    |z * (lh + hornerR z cS) - ((10 : ℝ) ^ z - 1)| ≤ (ε + 1 / 2 ^ 80) * |z| := by
  obtain ⟨l1, l2⟩ := ln10_mem
  have hL0 : (0 : ℝ) < (ln10Lo : ℝ) := by unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
  have hLh : (ln10Lo : ℝ) ≤ 2302586 / 1000000 := by
    unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
  have hδ : |Real.log 10 - ln10Lo| ≤ 1 / 2 ^ 253 := by
    have : (ln10Hi : ℝ) - ln10Lo = 8 / 2 ^ 256 := by unfold ln10Hi ln10Lo; push_cast; ring
    rw [abs_of_nonneg (by linarith only [l1])]; linarith only [l2, this]
  have hza := abs_le.1 hz
  have := expPoly_real (L := Real.log 10) (L0 := ln10Lo) (z := z) (P := lh + hornerR z cS)
    (R := 1 / 256) (δ := 1 / 2 ^ 253) (ε := ε) 10 hz hL0 (by linarith only [hLh]) (by norm_num) hδ
    (h z ⟨hza.1, hza.2⟩)
  rw [rpow10_eq]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hc : (1 / 256 * (ln10Lo : ℝ)) ^ 10 * ln10Lo * expRemC (10 + 1) ≤ 1 / 2 ^ 82 := by
    have h1 : (1 / 256 * (ln10Lo : ℝ)) ^ 10 ≤ (1 / 256 * (2302586 / 1000000)) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hLh]) 10
    have h2 : expRemC (10 + 1) = 12 / (39916800 * 11) := by
      unfold expRemC; simp [Nat.factorial]
    rw [h2]
    have h3 : (1 / 256 * (2302586 / 1000000 : ℝ)) ^ 10 * (2302586 / 1000000) *
        (12 / (39916800 * 11)) ≤ 1 / 2 ^ 82 := by norm_num
    have h4 : (1 / 256 * (ln10Lo : ℝ)) ^ 10 * ln10Lo ≤
        (1 / 256 * (2302586 / 1000000 : ℝ)) ^ 10 * (2302586 / 1000000) :=
      mul_le_mul h1 hLh hL0.le (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 12 / (39916800 * 11))
    linarith only [h5, h3]
  have : (4 : ℝ) * (1 / 2 ^ 253) + 1 / 2 ^ 82 ≤ 1 / 2 ^ 80 := by norm_num
  linarith only [hc, this]

/-- The data of the tiny path. -/
structure T64Inst (W : T64Words) (nC1H : ℕ) (cS : List ℚ) : Prop where
  decC1H : decodes W.wC1H ((nC1H : ℚ) / 2 ^ 26) = true
  nC1H_lt : nC1H < 2 ^ 28
  dec : List.Forall₂ (fun w c => decodes w c = true) W.S cS
  bnd : ∀ c ∈ cS, |c| ≤ 8
  ne : cS ≠ []
  hB : hornerB (1 / 256) cS ≤ 1 / 64
  hE : hornerE (1 / 256) cS ≤ 1 / 2 ^ 56
  poly : SPoly64OK ((nC1H : ℚ) / 2 ^ 26) cS (1 / 2 ^ 59)

/-! ## The last rounding, through `2^-200` -/

/-- **Two roundings through `2^-200`**: `RN(RN(Z)·2^-200)` is within an ulp of `F` when
`Z·2^-200` is within `2^-55·|F|` of it, on the subnormal grid included. -/
theorem scale_round {Z F : ℝ} (h : |Z * 2 ^ (-200 : ℤ) - F| ≤ |F| / 2 ^ 55) :
    |Model.roundAt fmt (Model.roundAt fmt Z * 2 ^ (-200 : ℤ)) - F| ≤ ulp F := by
  set W := Z * 2 ^ (-200 : ℤ) with hWd
  have h2p : (0 : ℝ) < 2 ^ (-200 : ℤ) := two_zpow_pos _
  have hZW : |Z| = |W| * 2 ^ (200 : ℤ) := by
    rw [hWd, abs_mul, abs_of_pos h2p, mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  by_cases hW : (2 : ℝ) ^ (-1022 : ℤ) ≤ |W|
  · have hZ : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Z| := by
      rw [hZW]
      have : (1 : ℝ) ≤ 2 ^ (200 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      nlinarith [two_zpow_pos (-1022)]
    rw [← roundAt_mul_two_zpow (-200) hZ hW, roundAt_of_onGrid (onGrid_roundAt _)]
    refine Exp2m1.faith54 (h.trans ?_)
    have : |F| / 2 ^ 55 ≤ |F| / 2 ^ 54 := div_le_div_of_nonneg_left (abs_nonneg F) (by norm_num)
        (by norm_num)
    exact this
  · push Not at hW
    have hW' : |W| < 1 / 2 ^ 1022 := by
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
      rw [← e]; exact hW
    have hF : |F| ≤ 1 / 2 ^ 1021 := by
      have := abs_sub_abs_le_abs_sub F W
      rw [abs_sub_comm] at h
      have k : |F| / 2 ^ 55 ≤ |F| / 2 := div_le_div_of_nonneg_left (abs_nonneg F) (by norm_num)
        (by norm_num)
      have e : (1 : ℝ) / 2 ^ 1021 = 2 * (1 / 2 ^ 1022) := by norm_num
      linarith only [this, h, hW', e, k]
    have h0 : OnGrid 0 := by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
    -- the first rounding
    have hZlt : |Z| < 2 ^ (-822 : ℤ) := by
      rw [hZW, show (-822 : ℤ) = -1022 + 200 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_lt_mul_of_pos_right hW (two_zpow_pos _)
    have hr : |Model.roundAt fmt Z - Z| ≤ 1 / 2 ^ 876 := by
      by_cases hZ0 : Z = 0
      · rw [hZ0, roundAt_of_onGrid h0]; norm_num
      · have hu := ulp_le_of_lt hZ0 (by norm_num) hZlt
        rw [show ((-822 : ℤ) - 53) = -875 by norm_num,
          show (2 : ℝ) ^ (-875 : ℤ) = 1 / 2 ^ 875 by norm_num] at hu
        have := Model.abs_roundAt_sub_le fmt Z
        have : |Model.roundAt fmt Z - Z| ≤ ulp Z / 2 := this
        have e : (1 : ℝ) / 2 ^ 875 / 2 = 1 / 2 ^ 876 := by norm_num
        linarith only [this, hu, e]
    set w := Model.roundAt fmt Z * 2 ^ (-200 : ℤ) with hwd
    have hwW : |w - W| ≤ 1 / 2 ^ 1076 := by
      rw [hwd, hWd, ← sub_mul, abs_mul, abs_of_pos h2p]
      have e : (1 : ℝ) / 2 ^ 876 * 2 ^ (-200 : ℤ) = 1 / 2 ^ 1076 := by norm_num
      rw [← e]; exact mul_le_mul_of_nonneg_right hr h2p.le
    have hw : |w| < 2 ^ (-1021 : ℤ) := by
      have := abs_sub_abs_le_abs_sub w W
      have e : (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1022 + 1 / 2 ^ 1022 := by norm_num
      have k : (1 : ℝ) / 2 ^ 1076 < 1 / 2 ^ 1022 := by norm_num
      rw [e]; linarith only [this, hwW, hW', k]
    -- the second rounding
    have hr2 : |Model.roundAt fmt w - w| ≤ 1 / 2 ^ 1075 := by
      by_cases hw0 : w = 0
      · rw [hw0, roundAt_of_onGrid h0]; norm_num
      · have hu := ulp_le_of_lt hw0 (by norm_num) hw
        rw [show ((-1021 : ℤ) - 53) = -1074 by norm_num,
          show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at hu
        have := Model.abs_roundAt_sub_le fmt w
        have : |Model.roundAt fmt w - w| ≤ ulp w / 2 := this
        have e : (1 : ℝ) / 2 ^ 1074 / 2 = 1 / 2 ^ 1075 := by norm_num
        linarith only [this, hu, e]
    have hWF : |W - F| ≤ 1 / 2 ^ 1076 := by
      refine h.trans ?_
      have e : (1 : ℝ) / 2 ^ 1021 / 2 ^ 55 = 1 / 2 ^ 1076 := by norm_num
      rw [← e]; exact div_le_div_of_nonneg_right hF (by norm_num)
    have hu := ulp64_ge_min F
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at hu
    have e : (1 : ℝ) / 2 ^ 1074 = 1 / 2 ^ 1075 + 1 / 2 ^ 1076 + 1 / 2 ^ 1076 := by norm_num
    have t := abs_sub_le (Model.roundAt fmt w) w F
    have t2 := abs_sub_le w W F
    linarith only [t, t2, hr2, hwW, hWF, hu, e]

/-! ## The core, on reals -/

/-- **The tiny path on reals**: `xh·c + t` within `2^-55·|F|` of `F`, for `d = xh + xl`,
`|xl| ≤ 2^-24·|d|`, `d·(c + SR)` within `(2^-59 + 2^-80)·|d|` of `F`, `|F| ≥ 2|d|`, the computed
`S` within `2^-56` of `SR`, and `m1 ≈ d·S`, `a1 ≈ xl·c`, `t ≈ a1 + m1` (each rounded within
`2^-52` relatively and `2^-1074` absolutely). -/
theorem tiny_core64 {d F xh xl c S SR m1 a1 t : ℝ} (hF : 2 * |d| ≤ |F|) (hd : 1 / 2 ^ 900 ≤ |d|)
    (hpoly : |d * (c + SR) - F| ≤ (1 / 2 ^ 59 + 1 / 2 ^ 80) * |d|) (hS : |S - SR| ≤ 1 / 2 ^ 56)
    (hSb : |S| ≤ 1 / 32) (hm1 : |m1 - d * S| ≤ 1 / 2 ^ 52 * |d * S| + 1 / 2 ^ 1074)
    (hs : xh + xl = d) (hxl : |xl| ≤ |d| / 2 ^ 24) (hc : |c| ≤ 4)
    (ha1 : |a1 - xl * c| ≤ 1 / 2 ^ 52 * |xl * c| + 1 / 2 ^ 1074)
    (ht : |t - (a1 + m1)| ≤ 1 / 2 ^ 52 * |a1 + m1| + 1 / 2 ^ 1074) :
    |xh * c + t - F| ≤ |F| / 2 ^ 55 := by
  set D := |d| with hDd
  have hD0 : 0 ≤ D := abs_nonneg d
  have hη : (1 : ℝ) / 2 ^ 1074 ≤ D / 2 ^ 170 := by
    have : (1 : ℝ) / 2 ^ 900 / 2 ^ 170 ≤ D / 2 ^ 170 := div_le_div_of_nonneg_right hd (by norm_num)
    have e : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 900 / 2 ^ 170 := by norm_num
    linarith only [this, e]
  -- d·S
  have hdS : |d * S| ≤ D / 32 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hSb hD0; linarith only [this]
  have hdSR : |d * S - d * SR| ≤ D / 2 ^ 56 := by
    rw [← mul_sub, abs_mul]; have := mul_le_mul_of_nonneg_left hS hD0; linarith only [this]
  have hm1' : |m1 - d * S| ≤ D / 2 ^ 57 + D / 2 ^ 170 := by
    have : 1 / 2 ^ 52 * |d * S| ≤ 1 / 2 ^ 52 * (D / 32) := mul_le_mul_of_nonneg_left hdS (by norm_num)
    linarith only [hm1, this, hη]
  -- the core d·c + m1
  have ecore : d * c + m1 - F = (d * (c + SR) - F) + (d * S - d * SR) + (m1 - d * S) := by ring
  have hcore : |d * c + m1 - F| ≤ D / 2 ^ 59 + D / 2 ^ 80 + D / 2 ^ 56 + D / 2 ^ 57 + D / 2 ^ 170 := by
    rw [ecore]
    have t1 := abs_add_le ((d * (c + SR) - F) + (d * S - d * SR)) (m1 - d * S)
    have t2 := abs_add_le (d * (c + SR) - F) (d * S - d * SR)
    have e : (1 / 2 ^ 59 + 1 / 2 ^ 80) * D = D / 2 ^ 59 + D / 2 ^ 80 := by ring
    linarith only [t1, t2, hpoly, hdSR, hm1', e]
  have hm1b : |m1| ≤ D / 16 := by
    have := abs_sub_abs_le_abs_sub m1 (d * S)
    have k : D / 2 ^ 57 + D / 2 ^ 170 ≤ D / 32 := by
      have : D / 2 ^ 57 + D / 2 ^ 170 = D * (1 / 2 ^ 57 + 1 / 2 ^ 170) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hD0
    linarith only [this, hm1', hdS, k]
  -- a1 ≈ xl·c
  have hxc : |xl * c| ≤ D / 2 ^ 22 := by
    rw [abs_mul]
    have := mul_le_mul hxl hc (abs_nonneg _) (by positivity)
    have e : D / 2 ^ 24 * 4 ≤ D / 2 ^ 22 := by
      have : D / 2 ^ 24 * 4 = D * (4 / 2 ^ 24) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hD0
    linarith only [this, e]
  have ha1' : |a1 - xl * c| ≤ D / 2 ^ 74 + D / 2 ^ 170 := by
    have : 1 / 2 ^ 52 * |xl * c| ≤ 1 / 2 ^ 52 * (D / 2 ^ 22) :=
      mul_le_mul_of_nonneg_left hxc (by norm_num)
    have e : 1 / 2 ^ 52 * (D / 2 ^ 22) = D / 2 ^ 74 := by ring
    linarith only [ha1, this, hη, e]
  have ha1b : |a1| ≤ D / 2 ^ 21 := by
    have := abs_sub_abs_le_abs_sub a1 (xl * c)
    have k : D / 2 ^ 22 + D / 2 ^ 74 + D / 2 ^ 170 ≤ D / 2 ^ 21 := by
      have : D / 2 ^ 22 + D / 2 ^ 74 + D / 2 ^ 170 = D * (1 / 2 ^ 22 + 1 / 2 ^ 74 + 1 / 2 ^ 170) := by
        ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hD0
    linarith only [this, ha1', hxc, k]
  -- t ≈ a1 + m1
  have hsum : |a1 + m1| ≤ D / 8 := by
    have := abs_add_le a1 m1
    have k : D / 2 ^ 21 + D / 16 ≤ D / 8 := by
      have : D / 2 ^ 21 + D / 16 = D * (1 / 2 ^ 21 + 1 / 16) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hD0
    linarith only [this, ha1b, hm1b, k]
  have ht' : |t - (a1 + m1)| ≤ D / 2 ^ 55 + D / 2 ^ 170 := by
    have : 1 / 2 ^ 52 * |a1 + m1| ≤ 1 / 2 ^ 52 * (D / 8) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    have e : 1 / 2 ^ 52 * (D / 8) = D / 2 ^ 55 := by ring
    linarith only [ht, this, hη, e]
  -- the total
  have e : xh * c + t - F = (d * c + m1 - F) + (t - (a1 + m1)) + (a1 - xl * c) := by
    rw [← hs]; ring
  rw [e]
  have t1 := abs_add_le ((d * c + m1 - F) + (t - (a1 + m1))) (a1 - xl * c)
  have t2 := abs_add_le (d * c + m1 - F) (t - (a1 + m1))
  have k : D / 2 ^ 59 + D / 2 ^ 80 + D / 2 ^ 56 + D / 2 ^ 57 + D / 2 ^ 170 +
      (D / 2 ^ 55 + D / 2 ^ 170) + (D / 2 ^ 74 + D / 2 ^ 170) ≤ 2 * D / 2 ^ 55 := by
    have : D / 2 ^ 59 + D / 2 ^ 80 + D / 2 ^ 56 + D / 2 ^ 57 + D / 2 ^ 170 +
        (D / 2 ^ 55 + D / 2 ^ 170) + (D / 2 ^ 74 + D / 2 ^ 170) =
        D * (1 / 2 ^ 59 + 1 / 2 ^ 80 + 1 / 2 ^ 56 + 1 / 2 ^ 57 + 1 / 2 ^ 170 + 1 / 2 ^ 55 +
          1 / 2 ^ 170 + 1 / 2 ^ 74 + 1 / 2 ^ 170) := by ring
    rw [this, show 2 * D / 2 ^ 55 = D * (2 / 2 ^ 55) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hD0
  have k2 : 2 * D / 2 ^ 55 ≤ |F| / 2 ^ 55 := div_le_div_of_nonneg_right hF (by norm_num)
  linarith only [t1, t2, hcore, ht', ha1', k, k2]

end Mathri.Exp10m1
