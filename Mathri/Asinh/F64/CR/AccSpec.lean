/-
**The accurate path of the binary64 `asinh_cr` rounds right** (`asAcc_spec`): on a finite `x` with
`|x| ≥ 2^-26`, the word `asAcc DA D w` is `RN(asinh x)` under the axiom `Mathri.TMD.asinh_tmd`.

`log2 u` (`u = (|x| + √(1 + x²))²`, `log2 u = 2·asinh |x|/log 2`) is within `2^-144·log2 u` of
`log2 (V/2^376) + 2·ea` (`asV_word`), which the kernel computes within `2^-123·log2 (V/2^376)`
(`asLogV_err`); together `2^-122·log2 u` (`asS_comb`). Then `T'` is within `(2^-120 + 2^-180)·asinh |x|`
(`asTo_err`), and `log2`'s output (`Mathri.Log2.l64OutT_spec`) rounds a value within
`2^-119·|asinh x|` of `asinh x`.
-/
module

import Mathri.Asinh.F64.CR.AccLogV
public import Mathri.Asinh.F64.CR.AccWord
import Mathri.Asinh.F64.CR.AccOut
import Mathri.Asinh.F64.CR.TMD
import Mathri.Asinh.F64.Core
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Sin FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The two errors together: `S1 - S2` within `2^-122·L·2^256` of `L·2^256`. -/
theorem asS_comb {D lv K L : ℝ} (hK0 : 0 ≤ K)
    (h1 : |D - (K + lv) * 2 ^ 256| ≤ lv * 2 ^ 256 / 2 ^ 123) (h2 : |lv + K - L| ≤ L / 2 ^ 144) :
    |D - L * 2 ^ 256| ≤ L * 2 ^ 256 / 2 ^ 122 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hL : 0 ≤ L := by
    have := abs_nonneg (lv + K - L); linarith only [this, h2]
  have hlvL : lv ≤ L + L / 2 ^ 144 := by linarith only [b2, hK0]
  have k1 : lv * 2 ^ 256 / 2 ^ 123 ≤ (L + L / 2 ^ 144) * 2 ^ 256 / 2 ^ 123 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlvL (by positivity)) (by positivity)
  have k2 : (L + L / 2 ^ 144) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 144 * 2 ^ 256 ≤ L * 2 ^ 256 / 2 ^ 122 := by
    have : (L + L / 2 ^ 144) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 144 * 2 ^ 256 =
        L * (2 ^ 133 + 2 ^ 112 / 2 ^ 123 + 2 ^ 112) := by ring
    rw [this, show L * 2 ^ 256 / 2 ^ 122 = L * 2 ^ 134 by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hL
  have k3 : |(lv + K - L) * 2 ^ 256| ≤ L / 2 ^ 144 * 2 ^ 256 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : D - L * 2 ^ 256 = (D - (K + lv) * 2 ^ 256) + (lv + K - L) * 2 ^ 256 := by ring
  rw [e]
  calc _ ≤ |D - (K + lv) * 2 ^ 256| + |(lv + K - L) * 2 ^ 256| := abs_add_le _ _
    _ ≤ lv * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 144 * 2 ^ 256 := add_le_add h1 k3
    _ ≤ (L + L / 2 ^ 144) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 144 * 2 ^ 256 := by linarith only [k1]
    _ ≤ _ := k2

/-- `log2 u = 2·asinh a/log 2`. -/
private theorem asL_eq (a : ℝ) :
    Real.logb 2 ((a + √(1 + a ^ 2)) ^ 2) = 2 * Real.arsinh a / Real.log 2 := by
  rw [Mathri.Real.logb2_eq, Real.log_pow, Real.arsinh]; push_cast; ring

/-- `|x| ≤ 2^1024` bounds `log2 (V/2^376) + 2·ea`, hence `asinh |x| ≤ 1100`. -/
theorem asY_le {lv K L Y : ℝ} (hlv : lv ≤ 45) (hK : K ≤ 2048) (h2 : |lv + K - L| ≤ L / 2 ^ 144)
    (hL : L = 2 * Y / Real.log 2) (hY : 0 ≤ Y) : Y ≤ 1100 := by
  have hL0 := Mathri.Real.log2_pos
  have hLl := Mathri.Real.log2_lt
  have b := (abs_le.1 h2).1
  have hLle : L ≤ 2200 := by
    have : 0 ≤ L := by rw [hL]; positivity
    nlinarith only [b, hlv, hK, this]
  have e : Y = L * Real.log 2 / 2 := by rw [hL]; field_simp
  rw [e]
  have : 0 ≤ L := by rw [hL]; positivity
  nlinarith only [hLle, hLl, this, hL0]

/-- **`T'` against `asinh |x|·2^256`**, with `S2 ≤ S1` and `asinh |x| ≤ 1100`, on every finite `x` with
`|x| ≥ 2^-26`. -/
theorem asTo_core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    (asLogV D (2 * asEa (ExecFloat.Binary.toNatBits x)) (asV DA (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (2 * asEa (ExecFloat.Binary.toNatBits x)) (asV DA (ExecFloat.Binary.toNatBits x))).1 ∧
      |(asTo DA D (ExecFloat.Binary.toNatBits x) : ℝ) - Real.arsinh |val x| * 2 ^ 256| ≤
        Real.arsinh |val x| * 2 ^ 256 / 2 ^ 120 + Real.arsinh |val x| * 2 ^ 256 / 2 ^ 180 ∧
      Real.arsinh |val x| ≤ 1100 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨r1, r2, hlog⟩ := asV_word hDA hx hlo
  rw [← hw] at r1 r2 hlog
  set V := asV DA w with hVd
  set ea := asEa w with head
  have hK := asLogV_err hI hD (2 * ea) (by omega : 2 ^ 376 ≤ V) r2 (Or.inr r1)
  set S := asLogV D (2 * ea) V with hSd
  set a := |val x| with had
  set lv := Real.logb 2 ((V : ℝ) / 2 ^ 376) with hlvd
  have hv1 : 1 ≤ (V : ℝ) / 2 ^ 376 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast (by omega : 2 ^ 376 ≤ V)
  have hlv0 : 0 ≤ lv := Real.logb_nonneg (by norm_num) hv1
  have hlv45 : lv ≤ 45 := by
    have h1 := (Mathri.Real.log_bounds (lt_of_lt_of_le one_pos hv1)).2
    have h2 : (V : ℝ) / 2 ^ 376 < 32 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (V : ℝ) < 2 ^ 381 := by exact_mod_cast r2
      norm_num at this ⊢; linarith only [this]
    rw [hlvd, Mathri.Real.logb2_eq, div_le_iff₀ Mathri.Real.log2_pos]
    nlinarith only [h1, h2, Mathri.Real.log2_gt]
  have hK' : |(S.1 : ℝ) - S.2 - ((2 * ea : ℝ) + lv) * 2 ^ 256| ≤ lv * 2 ^ 256 / 2 ^ 123 := by
    have := hK; push_cast at this; exact this
  rw [asL_eq] at hlog
  have hc := asS_comb (by positivity) hK' (by
    rw [show lv + 2 * (ea : ℝ) = lv + 2 * ea from rfl]; exact hlog)
  -- the output
  set Y := Real.arsinh a with hYd
  have hY27 : 1 / 2 ^ 27 ≤ Y := arsinh_ge hlo
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  obtain ⟨hS21, hT⟩ := asTo_err hY27 hc
  have hea : (ea : ℝ) ≤ 1024 := by
    have hE : arcE w < 2048 := by
      unfold arcE; have := Nat.mod_lt w (show 0 < 2 ^ 63 by norm_num); omega
    have : ea ≤ 1024 := by rw [head]; unfold asEa; omega
    exact_mod_cast this
  have hY1 : Y ≤ 1100 := asY_le hlv45 (by linarith only [hea]) hlog rfl hY0
  have hTo : asTo DA D w = (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257 := rfl
  exact ⟨hS21, by rw [hTo]; exact hT, hY1⟩

/-- **The accurate path is `RN(asinh x)`** (axiom `Mathri.TMD.asinh_tmd`), on every finite `x` with
`|x| ≥ 2^-26`. -/
theorem asAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (ExecFloat.Binary.ofNatBits (asAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (asAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arsinh (val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, hT, hY1⟩ := asTo_core hI hD hDA hx hlo
  rw [← hw] at hT
  set a := |val x| with had
  set Y := Real.arsinh a with hYd
  have hY27 : 1 / 2 ^ 27 ≤ Y := arsinh_ge hlo
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  -- the sign
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 26).trans hlo)
  rw [← hw, ← had] at hsgn
  set σ : ℝ := if arcS w then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY' : Real.arsinh (val x) = σ * Y := by
    rw [hsgn, hσd, hYd]; split_ifs <;> simp [Real.arsinh_neg]
  have hYa : |Real.arsinh (val x)| = Y := by rw [hY', abs_mul, hσ, one_mul, abs_of_nonneg hY0]
  have hDo : |σ * (asTo DA D w : ℝ) - Real.arsinh (val x) * 2 ^ 256| ≤
      |Real.arsinh (val x)| * 2 ^ 256 / 2 ^ 120 + |Real.arsinh (val x)| * 2 ^ 256 / 2 ^ 180 := by
    rw [hYa, hY', show σ * (asTo DA D w : ℝ) - σ * Y * 2 ^ 256 = σ * ((asTo DA D w : ℝ) - Y * 2 ^ 256)
      by ring, abs_mul, hσ, one_mul]
    exact hT
  obtain ⟨hf, v, hv, hval⟩ := l64OutT_spec (by rw [hYa]; exact hY1)
    (Or.inr (by rw [hYa]; exact le_trans (by norm_num) hY27)) hDo
  refine ⟨hf, ?_⟩
  unfold asAcc
  rw [hval]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.asinhB; positivity) (Mathri.TMD.asinh_tmd x hx hlo) ?_
  unfold Mathri.TMD.asinhB
  refine hv.trans ?_
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)

end Mathri.Asinh
