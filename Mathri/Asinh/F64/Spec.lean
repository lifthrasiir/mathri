/-
**The binary64 `asinh_p0` is faithful** (`asinh64F_faithful`), with no axiom, given the kernel
data of the binary64 `log2` (`Mathri.Log2.L64Inst`):

* `|x| < 2^-26`: `x`, within `|arsinh x|/2^53` of `arsinh x` (`asinh_tiny_real`);
* `2^-26 ≤ a < 2^25`: `log(th + tl)` (`lnDD_spec` on `asinhT_spec`), within `arsinh a/2^54` before
  the last rounding (`asinh_mid_real`);
* `a ≥ 2^25`: `log a + RN(log 2)` (`lnAdd_spec`), within `arsinh a/2^54` before the last rounding
  (`asinh_big_real`);

the sign of `x` put back (`Mathri.Atan.sp64_odd`). `±∞` and NaN return `x`.
-/
import Mathri.Asinh.F64.Fn
import Mathri.Asinh.F64.RedSpec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.Spec
import Mathri.Atan.F64.SpecWord

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_absW sp64_abs sp64_odd sp64_bits sp64_le sp64_lt sp64_abs_le_of sp64_inf_val
  sp64_ninf_val sp64_nan_word sp64_zero sp64_fin_lt sp64_sgn sp64_wa_as)

set_option exponentiation.threshold 2000

/-- Within `2^-53` relative: within an ulp. -/
theorem rel_ulp64 {z f : ℝ} (h : |z - f| ≤ |f| / 2 ^ 53) : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [zpow_zero, one_mul]; linarith only [this, h]

/-- Within `2^-54` relative before the last rounding: faithful. -/
theorem rn_faithful {v L : ℝ} (hL : 0 ≤ L) (h : |v - L| ≤ L / 2 ^ 54) :
    |Model.roundAt fmt v - L| ≤ ulp L := by
  refine faithful (h.trans ?_)
  have := ulp_ge L
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg hL] at this
  linarith only [this]

set_option maxRecDepth 8000 in
/-- **`asinh a`** on a finite `a ≥ 2^-26`, given the branch the word test takes. -/
theorem asinhKF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a)
    (hs : (Mathri.Atan.bits64 a).toNat < wBig.toNat → val a ≤ 2 ^ 25)
    (hb : ¬ (Mathri.Atan.bits64 a).toNat < wBig.toNat → 2 ^ 25 ≤ val a) :
    Fin64 (asinhKF W a) ∧ |val (asinhKF W a) - Real.arsinh (val a)| ≤ ulp (Real.arsinh (val a)) := by
  have hL := arsinh_ge ha0
  have hL0 : 0 ≤ Real.arsinh (val a) := le_trans (by norm_num) hL
  unfold asinhKF asinhArg
  by_cases h : (Mathri.Atan.bits64 a).toNat < wBig.toNat
  · simp only [h, ↓reduceIte]
    obtain ⟨fth, ftl, h1, -, htl, ht⟩ := asinhT_spec fa ha0 (hs h)
    obtain ⟨fy, v, hv, ev⟩ := lnDD_spec hI fth ftl h1 htl
    refine ⟨fy, ?_⟩
    show |val (lnDD W (asinhT a).1 (asinhT a).2) - _| ≤ _
    rw [hv]
    exact rn_faithful hL0 (asinh_mid_real ha0 h1 htl ht ev)
  · simp only [h, ↓reduceIte]
    have hA := hb h
    obtain ⟨fH, -, hHL, hLL, hH1, hH2⟩ := lnw64_spec
    have hLH : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
      have := abs_sub (val (d64 wLnH) + val (d64 wLnL) - Real.log 2) (val (d64 wLnL))
      rw [show val (d64 wLnH) + val (d64 wLnL) - Real.log 2 - val (d64 wLnL) =
        val (d64 wLnH) - Real.log 2 by ring] at this
      linarith only [this, hHL, hLL]
    obtain ⟨fy, v, hv, ev⟩ := lnAdd_spec hI fa (le_trans (by norm_num) hA) fH
      (by rw [abs_of_nonneg (by linarith only [hH1])]; linarith only [hH2])
    refine ⟨fy, ?_⟩
    rw [hv]
    exact rn_faithful hL0 (asinh_big_real hA hLH (by linarith only [hH1]) hH2 ev)

theorem wTiny_toNat : wTiny.toNat = 0x3e50000000000000 := rfl

theorem wBig_toNat : wBig.toNat = 0x4180000000000000 := rfl

theorem wa_big : wordAbs 0x4180000000000000 = 2 ^ 25 := by unfold wordAbs; norm_num

set_option maxRecDepth 8000 in
/-- `asinh` on NaN, `±∞` and `±0`. -/
theorem asinh64F_ends (W : L64Words) : AsinhEnds64 (asinh64F W) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinh64F Mathri.Exp2.inf64
    rw [sp64_absW, sp64_inf_val]; norm_num
  · unfold asinh64F Mathri.Exp2.ninf64
    rw [sp64_absW, sp64_ninf_val]; norm_num
  · have h := sp64_nan_word hx
    unfold asinh64F
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hx
  · have h := sp64_zero hx h0
    unfold asinh64F
    rw [sp64_absW, h, wTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **`asinh_p0` is faithful**, with no axiom. -/
theorem asinh64F_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : AsinhSpec64 (asinh64F W) 0 := by
  refine ⟨fun x hx => ?_, asinh64F_ends W⟩
  have hfl := sp64_fin_lt hx
  unfold asinh64F
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), wTiny_toNat]
  split_ifs with h2
  · -- tiny: `x`
    refine ⟨hx, rel_ulp64 ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact asinh_tiny_real this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (Mathri.Atan.bits64 (Mathri.Atan.d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hm := asinhKF_spec (W := W) hI fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le hn h.le)
      (fun h => by
        rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
    rw [va] at hm
    exact sp64_odd Real.arsinh_neg hx hn hm.1 hm.2

end Mathri.Asinh
