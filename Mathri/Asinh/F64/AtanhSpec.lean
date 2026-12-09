/-
**The binary64 `atanh_p0` is faithful** (`atanh64F_faithful`), with no axiom, given the kernel
data of the binary64 `log2` (`Mathri.Log2.L64Inst`):

* `|x| < 2^-26`: `x`, within `|artanh x|/2^53` of `artanh x` (`atanh_tiny_real`);
* `2^-26 ≤ a < 1`: `log(q + ql)·0.5` (`lnDD_spec` on `atanhT_spec`): `log(q + ql)` is within
  `log t/2^54` of `log t = 2·artanh a` before its last rounding (`atanh_mid_real`), and the halving
  is exact;

the sign of `x` put back (`Mathri.Atan.sp64_odd`). `±1` give `±∞`, every other input outside
`(-1, 1)` a NaN.
-/
import Mathri.Asinh.F64.AtanhFn
import Mathri.Asinh.F64.AtanhRedSpec
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.Spec

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_absW sp64_abs sp64_odd sp64_bits sp64_le sp64_abs_le_of sp64_zero
  sp64_fin_lt sp64_wa_as sp64_wa_one sp64_wa_one1 sp64_dom sp64_isNaN_nan)

set_option exponentiation.threshold 2000

/-- **Tiny inputs**, of either sign. -/
theorem atanh_tiny_abs {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) :
    |x - Real.artanh x| ≤ |Real.artanh x| / 2 ^ 53 := by
  rcases le_total 0 x with h0 | h0
  · exact atanh_tiny_real h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := atanh_tiny_real (v := -x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rwa [artanh_odd, abs_neg, show -x - -Real.artanh x = -(x - Real.artanh x) by ring,
      abs_neg] at this

/-- The word of `0.5`. -/
theorem atanh_half_spec : Fin64 (d64 wHalfAt) ∧ val (d64 wHalfAt) = 2 ^ (-1 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalfAt) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The last steps**: `RN(v)·0.5`, exact, is within an ulp of `artanh a = log t/2`. -/
theorem atanh_half_ulp {y : Binary64} (fy : Fin64 y) {v T : ℝ} (hy : val y = Model.roundAt fmt v)
    (hTL : 1 / 2 ^ 26 ≤ Real.log T) (hT : Real.log T ≤ 2 ^ 54)
    (hv : |v - Real.log T| ≤ Real.log T / 2 ^ 54) :
    Fin64 (y * d64 wHalfAt) ∧
      |val (y * d64 wHalfAt) - Real.log T / 2| ≤ ulp (Real.log T / 2) := by
  obtain ⟨fh, vh⟩ := atanh_half_spec
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have g1 : OnGrid ((1 : ℤ) * (2 : ℝ) ^ (-27 : ℤ)) :=
    onGrid_of_int 1 (-27) (by norm_num) (by norm_num)
  have g2 : OnGrid ((1 : ℤ) * (2 : ℝ) ^ (55 : ℤ)) := onGrid_of_int 1 55 (by norm_num) (by norm_num)
  have y1 : (2 : ℝ) ^ (-27 : ℤ) ≤ val y := by
    have := Model.roundAt_mono fmt (show ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) ≤ v by
      norm_num; linarith only [v1, hTL])
    rwa [roundAt_of_onGrid g1, ← hy, Int.cast_one, one_mul] at this
  have y2 : val y ≤ 2 ^ (55 : ℤ) := by
    have := Model.roundAt_mono fmt (show v ≤ ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (55 : ℤ) by
      norm_num; linarith only [v2, hT, hTL])
    rwa [roundAt_of_onGrid g2, ← hy, Int.cast_one, one_mul] at this
  have p27 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-28 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e28 : (2 : ℝ) ^ (-27 : ℤ) * 2 ^ (-1 : ℤ) = 2 ^ (-28 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have hy0 : 0 < val y := lt_of_lt_of_le (zpow_pos (by norm_num) _) y1
  have hyh : (2 : ℝ) ^ (-28 : ℤ) ≤ |val y * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (mul_pos hy0 (zpow_pos (by norm_num) _)), ← e28]
    exact mul_le_mul_of_nonneg_right y1 (zpow_pos (by norm_num) _).le
  have hy1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| := by
    rw [abs_of_pos hy0]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) y1
  have fm : Fin64 (y * d64 wHalfAt) := mul_fin fy fh (by
    rw [vh, abs_of_pos (mul_pos hy0 (zpow_pos (by norm_num) _))]
    have : (2 : ℝ) ^ (55 : ℤ) * 2 ^ (-1 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right y2 (zpow_pos (by norm_num) _).le) this)
  have vm : val (y * d64 wHalfAt) = val y / 2 := by
    rw [mul_val fm, vh, roundAt_mul_two_zpow (-1) hy1 (p27.trans hyh),
      roundAt_of_onGrid (onGrid_val fy), zpow_neg_one, div_eq_mul_inv]
  refine ⟨fm, ?_⟩
  have hL0 : 0 ≤ Real.log T := le_trans (by norm_num) hTL
  have hf := rn_faithful hL0 hv
  rw [← hy] at hf
  have hL1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.log T / 2| := by
    rw [abs_of_nonneg (by linarith only [hL0])]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hTL]
  have hu := ulp_mul_two_zpow (v := Real.log T / 2) 1 hL1 (by
    rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine le_trans hL1 ?_
    rw [abs_of_nonneg (by linarith only [hL0]), abs_of_nonneg hL0]; linarith only [hL0])
  rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu
  rw [hu] at hf
  rw [vm, show val y / 2 - Real.log T / 2 = (val y - Real.log T) / 2 by ring, abs_div,
    abs_two]
  linarith only [hf]

set_option maxRecDepth 8000 in
/-- **`atanh a`** on a finite `2^-26 ≤ a ≤ 1 - 2^-53`. -/
theorem atanhKF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atanhKF W a) ∧
      |val (atanhKF W a) - Real.artanh (val a)| ≤ ulp (Real.artanh (val a)) := by
  obtain ⟨fq, fql, hQ1, -, hQL, ht⟩ := atanhT_spec fa ha0 ha1
  obtain ⟨fy, v, hv, ev⟩ := lnDD_spec hI fq fql hQ1 hQL
  set A := val a
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hA1 : A < 1 := by linarith only [ha1]
  have hD : 0 < 1 - A := by linarith only [hA1]
  have hT1 : 1 ≤ (1 + A) / (1 - A) := by rw [one_le_div hD]; linarith only [hA0]
  have hTL : 1 / 2 ^ 26 ≤ Real.log ((1 + A) / (1 - A)) := ha0.trans (log_atanhT_ge hA0 hA1)
  have hT : Real.log ((1 + A) / (1 - A)) ≤ 2 ^ 54 := by
    have k := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hT1)
    have : (1 + A) / (1 - A) ≤ 2 ^ 54 := by
      rw [div_le_iff₀ hD]; linarith only [ha1]
    linarith only [k, this]
  have key := atanh_mid_real hT1 hTL hQ1 hQL ht ev
  rw [artanh_half hA0 hA1]
  exact atanh_half_ulp fy hv hTL hT key

theorem atanh_wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by
  unfold wordAbs; norm_num

set_option maxRecDepth 8000 in
/-- `atanh` at `±1`, off `[-1, 1]` and on `±0`. -/
theorem atanh64F_ends (W : L64Words) : AtanhEnds64 (atanh64F W) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanh64F; rfl
  · unfold atanh64F; rfl
  · unfold atanh64F
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Atan.wOne64 + 1 :=
      fun h => hx (sp64_dom h)
    unfold Mathri.Atan.wOne64 at h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    unfold atanh64F; rw [sp64_absW, h]; norm_num

set_option maxRecDepth 8000 in
/-- **`atanh_p0` is faithful**, with no axiom. -/
theorem atanh64F_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : AtanhSpec64 (atanh64F W) 0 := by
  refine ⟨fun x hx hx1 => ?_, atanh64F_ends W⟩
  unfold atanh64F
  rw [sp64_absW]
  split_ifs with h1 h2 h3
  · -- tiny: `x`
    refine ⟨hx, rel_ulp64 ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact atanh_tiny_abs this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hm := atanhKF_spec (W := W) hI fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← atanh_wa_lt1]; exact sp64_le hn (by omega))
    rw [va] at hm
    exact sp64_odd artanh_odd hx hn hm.1 hm.2
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = Mathri.Atan.wOne64 := by
      unfold Mathri.Atan.wOne64; omega
    rw [he, sp64_wa_one] at hv
    exact absurd hx1 (by rw [hv]; norm_num)
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := Mathri.Atan.wOne64 + 1) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by unfold Mathri.Atan.wOne64; norm_num) (by unfold Mathri.Atan.wOne64; omega)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1.le)

end Mathri.Asinh
