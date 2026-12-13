/-
**The accurate path of the binary64 `acosh_cr` rounds right** (`acCRAcc_spec`): on a finite
`x ≥ 1 + 2^-52`, the word `acCRAcc DA D w` is `RN(acosh x)` under the axiom `Mathri.TMD.acosh_tmd`.

As `asinh`'s (`Mathri.Asinh.asAcc_spec`): `log2 u` (`u = (x + √(x² - 1))²`, `log2 u = 2·acosh x/log 2`)
is within `2^-144·log2 u` of `log2 (V/2^376) + 2·ea` (`acCRV_word`), which the kernel computes within
`2^-123·log2 (V/2^376)` (`asLogV_err`); together `2^-122·log2 u` (`asS_comb`). Then `T'` is within
`(2^-120 + 2^-180)·acosh x` (`asTo_err`), and `log2`'s output rounds a value within
`2^-119·acosh x` of `acosh x`.
-/
module

public import Mathri.Asinh.F64.CR.AcoshWord
import Mathri.Asinh.F64.CR.AcoshTMD
import Mathri.Asinh.F64.CR.AccSpec
import Mathri.Asinh.F64.AcoshCore
public import Mathri.Asinh.F64.CR.AccLogV
import Mathri.Asinh.F64.CR.AccOut
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Sin FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `log2 u = 2·acosh a/log 2`. -/
private theorem acCRL_eq (a : ℝ) :
    Real.logb 2 ((a + √(a ^ 2 - 1)) ^ 2) = 2 * Real.arcosh a / Real.log 2 := by
  rw [Mathri.Real.logb2_eq, Real.log_pow, Real.arcosh]; push_cast; ring

/-- **`T'` against `acosh x·2^256`**, with `S2 ≤ S1` and `acosh x ≤ 1100`, on every finite
`x ≥ 1 + 2^-52`. -/
theorem acCRTo_core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 + 1 / 2 ^ 52 ≤ val x) :
    (asLogV D (2 * asEa (ExecFloat.Binary.toNatBits x)) (acCRV DA (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (2 * asEa (ExecFloat.Binary.toNatBits x))
          (acCRV DA (ExecFloat.Binary.toNatBits x))).1 ∧
      |(acCRTo DA D (ExecFloat.Binary.toNatBits x) : ℝ) - Real.arcosh (val x) * 2 ^ 256| ≤
        Real.arcosh (val x) * 2 ^ 256 / 2 ^ 120 + Real.arcosh (val x) * 2 ^ 256 / 2 ^ 180 ∧
      Real.arcosh (val x) ≤ 1100 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, -, r1, r2, hlog⟩ := acCRV_word hDA hx h1
  rw [← hw] at r1 r2 hlog
  set V := acCRV DA w with hVd
  set ea := asEa w with head
  have hK := asLogV_err hI hD (2 * ea) (by omega : 2 ^ 376 ≤ V) r2 (Or.inr r1)
  set S := asLogV D (2 * ea) V with hSd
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
  rw [acCRL_eq] at hlog
  have hc := asS_comb (by positivity) hK' (by
    rw [show lv + 2 * (ea : ℝ) = lv + 2 * ea from rfl]; exact hlog)
  set Y := Real.arcosh (val x) with hYd
  have hY26 : 1 / 2 ^ 26 ≤ Y := arcosh_ge h1
  have hY27 : 1 / 2 ^ 27 ≤ Y := le_trans (by norm_num) hY26
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  obtain ⟨hS21, hT⟩ := asTo_err hY27 hc
  have hea : (ea : ℝ) ≤ 1024 := by
    have hE : arcE w < 2048 := by
      unfold arcE; have := Nat.mod_lt w (show 0 < 2 ^ 63 by norm_num); omega
    have : ea ≤ 1024 := by rw [head]; unfold asEa; omega
    exact_mod_cast this
  have hY1 : Y ≤ 1100 := asY_le hlv45 (by linarith only [hea]) hlog rfl hY0
  have hTo : acCRTo DA D w = (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257 := rfl
  exact ⟨hS21, by rw [hTo]; exact hT, hY1⟩

/-- `x > 0` has a clear sign bit. -/
private theorem acCR_sign {x : Binary64} (hx : Fin64 x) (h1 : 1 ≤ val x) :
    arcS (ExecFloat.Binary.toNatBits x) = false := by
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx (by rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h1])
  rcases Bool.eq_false_or_eq_true (arcS (ExecFloat.Binary.toNatBits x)) with h | h
  · rw [h, Mathri.IR.Lin.ite_t rfl] at hsgn
    have := abs_nonneg (val x)
    linarith only [hsgn, this, h1]
  · exact h

/-- **The accurate path is `RN(acosh x)`** (axiom `Mathri.TMD.acosh_tmd`), on every finite
`x ≥ 1 + 2^-52`. -/
theorem acCRAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 + 1 / 2 ^ 52 ≤ val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (acCRAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (acCRAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arcosh (val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, hT, hY1⟩ := acCRTo_core hI hD hDA hx h1
  rw [← hw] at hT
  set Y := Real.arcosh (val x) with hYd
  have hY26 : 1 / 2 ^ 26 ≤ Y := arcosh_ge h1
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY26
  have hs := acCR_sign hx (by linarith only [h1])
  rw [← hw] at hs
  have hYa : |Y| = Y := abs_of_nonneg hY0
  have hDo : |(if arcS w then -1 else 1) * (acCRTo DA D w : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [hs, Mathri.IR.Lin.ite_f (by decide), one_mul, hYa]; exact hT
  obtain ⟨hf, v, hv, hval⟩ := l64OutT_spec (by rw [hYa]; exact hY1)
    (Or.inr (by rw [hYa]; exact le_trans (by norm_num) hY26)) hDo
  refine ⟨hf, ?_⟩
  unfold acCRAcc
  rw [hval]
  have h1' : 1 < val x := by linarith only [h1, (by norm_num : (0 : ℝ) < 1 / 2 ^ 52)]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.acoshB; positivity)
    (Mathri.TMD.acosh_tmd x hx h1') ?_
  unfold Mathri.TMD.acoshB
  refine hv.trans ?_
  rw [hYa]
  exact div_le_div_of_nonneg_left hY0 (by norm_num) (by norm_num)

end Mathri.Asinh
