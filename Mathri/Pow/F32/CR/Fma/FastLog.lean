/-
The logarithm of the fast path of `powf_cr`: `Mathri.Pow.F32.Fast.fkLog` on the values of `fkIn` is
within `1.4·2^-46·|log2 x|` of `log2 x` (`fkLog_spec`).
-/
module

public import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.CR.Fma.FastPoly
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

/-- The inner polynomial. -/
private noncomputable def inn (w : ℝ) : ℝ :=
  w * w * (w * (5197926580339579 / 18014398509481984) + -3248701200132921 / 9007199254740992) +
    (w * (8663094464479187 / 18014398509481984) + -6497320848403259 / 9007199254740992)

private theorem ideal (xs : List Binary64) (w : ℝ) :
    (SL.irun fkOps xs [w]).getD 0 0 = inn w ∧ (SL.irun fkOps xs [w]).getD 3 0 = w * w := by
  obtain ⟨ps, h⟩ := SL.irun_eq fkOps xs [w]
  rw [h]
  simp only [fkOps, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd2777c9763c37b (5197926580339579 / 18014398509481984) (by decide +kernel),
    cw 0xbfd7155a6207d672 (-3248701200132921 / 9007199254740992) (by decide +kernel),
    cw 0x3fdec709dc35ffd3 (8663094464479187 / 18014398509481984) (by decide +kernel),
    cw 0xbfe7154765292b3b (-6497320848403259 / 9007199254740992) (by decide +kernel)]
  unfold inn
  push_cast
  exact ⟨by ring, trivial⟩

private def aW : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 52⟩
private def cfg : SL.Cfg := ⟨2 ^ 248, 52⟩

private theorem k0 : SL.chk cfg fkOps [aW] 0 0 (3 * 2 ^ 254) 0 (2 ^ 204) = true := by decide +kernel
private theorem k3 : SL.chk cfg fkOps [aW] 3 2 (2 ^ 256) 0 (2 ^ 204) = true := by decide +kernel

/-- The real-number part. -/
private theorem real {L ell w kt W2 c p g : ℝ} (hw : |w| ≤ 1 / 256) (wL : |w| ≤ 11 / 10 * |L|)
    (L0 : 1 / 2 ^ 24 ≤ |L|) (hk : |kt + ell - L| ≤ 31 / 10 / 2 ^ 53 * |L|)
    (hP : |polyL w - ell| ≤ 115 / 100 / 2 ^ 46 * |w|) (hW : |W2 - w * w| ≤ 1 / 2 ^ 52 * |w| ^ 2)
    (hc : |c - inn w| ≤ 1 / 2 ^ 52) (hC : |inn w| ≤ 3 / 4)
    (hp : |p - (w * (3248660424278399 / 2251799813685248) + kt)| ≤
      1 / 9007199254740992 * |w * (3248660424278399 / 2251799813685248) + kt| + 1 / 2 ^ 200)
    (hg : |g - (W2 * c + p)| ≤ 1 / 9007199254740992 * |W2 * c + p| + 1 / 2 ^ 200) :
    |g - L| ≤ 14 / 10 / 2 ^ 46 * |L| := by
  have h0 := abs_nonneg w
  have hsq : |w| ^ 2 ≤ 1 / 256 * |w| := by rw [sq]; exact mul_le_mul_of_nonneg_right hw h0
  have hww : |w * w| ≤ 1 / 256 * |w| := by rw [abs_mul, ← sq]; exact hsq
  have hc1 : |c| ≤ 1 := by have := abs_le_of_sub hc; linarith only [this, hC]
  have m1 := err_mul hW hc hww hc1
  have m2 := pm hww hC
  have eP : polyL w = w * (3248660424278399 / 2251799813685248) + w * w * inn w := by
    unfold polyL inn; ring
  -- the last FMA but one
  set q := w * (3248660424278399 / 2251799813685248) + kt with hq
  have e1 : q = L + ((kt + ell - L) + (polyL w - ell) - w * w * inn w) := by rw [eP, hq]; ring
  have a1 := abs_add_le L ((kt + ell - L) + (polyL w - ell) - w * w * inn w)
  rw [← e1] at a1
  have a2 := abs_sub ((kt + ell - L) + (polyL w - ell)) (w * w * inn w)
  have a3 := abs_add_le (kt + ell - L) (polyL w - ell)
  -- the last
  have b1 := abs_add_le (W2 * c + p - L) L
  rw [sub_add_cancel] at b1
  have e2 : W2 * c + p - L = (W2 * c - w * w * inn w) + (p - q) + ((kt + ell - L) + (polyL w - ell)) := by
    rw [eP, hq]; ring
  have b2 := abs_add_le ((W2 * c - w * w * inn w) + (p - q)) ((kt + ell - L) + (polyL w - ell))
  rw [← e2] at b2
  have b3 := abs_add_le (W2 * c - w * w * inn w) (p - q)
  have b4 := abs_add_le (g - (W2 * c + p)) (W2 * c + p - L)
  rw [sub_add_sub_cancel] at b4
  have B : |W2 * c + p - L| ≤ 137 / 100 / 2 ^ 46 * |L| := by
    linarith only [b2, b3, a1, a2, a3, m1, m2, hk, hP, hp, wL, L0, hsq, h0]
  linarith only [B, b1, b4, hg, L0]

/-- **The logarithm.** -/
theorem fkLog_spec {X : ℝ} {w kt : Binary64} (H : In X w kt) (hX : |Real.logb 2 X| ≤ 128) :
    Fin64 (fkLog w kt) ∧ |val (fkLog w kt) - Real.logb 2 X| ≤ 14 / 10 / 2 ^ 46 * |Real.logb 2 X| := by
  obtain ⟨fw, fk, hw, ⟨n, hn⟩, wL, kL, L0, herr⟩ := H
  have hw0 := abs_nonneg (val w)
  have ok : cfg.Ok |val w| := by
    refine ⟨hw0, hw.trans (by norm_num), ?_, ?_⟩
    · rw [SL.S_eq]; unfold cfg; push_cast
      calc |val w| * 2 ^ 256 ≤ 1 / 256 * 2 ^ 256 := mul_le_mul_of_nonneg_right hw (by positivity)
        _ ≤ _ := le_of_eq (by norm_num)
    · unfold cfg
      rcases eq_or_ne n 0 with h | h
      · left; rw [hn, h]; simp
      · right
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
        rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), div_mul_cancel₀ _ (by positivity)]
        exact h1
  have G : SL.Goods |val w| [aW] [w] [val w] :=
    ⟨SL.good_exact fw (by push_cast; norm_num) (by push_cast; norm_num) hw0
      (fun _ => ⟨n, by rw [hn]; field_simp⟩), trivial⟩
  obtain ⟨fc, c1, -, c2⟩ := SL.chk_spec ok G k0
  obtain ⟨fW, W1, -, W2⟩ := SL.chk_spec ok G k3
  obtain ⟨i0, i3⟩ := ideal [w] (val w)
  rw [i0] at c1 c2; rw [i3] at W1 W2
  have c2' : |val ((SL.run fkOps [w]).getD 0 (SL.word 0)) - inn (val w)| ≤ 1 / 2 ^ 52 :=
    c2.trans (by rw [pow_zero]; norm_num)
  have c1' : |inn (val w)| ≤ 3 / 4 := c1.trans (by rw [pow_zero]; norm_num)
  have W2' : |val ((SL.run fkOps [w]).getD 3 (SL.word 0)) - val w * val w| ≤ 1 / 2 ^ 52 * |val w| ^ 2 :=
    W2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hsq : |val w| ^ 2 ≤ 1 / 256 * |val w| := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hw hw0
  have hww : |val w * val w| ≤ 1 / 256 * |val w| := by rw [abs_mul, ← sq]; exact hsq
  obtain ⟨fC, vC⟩ := of_decodes (w := wC1) (q := 3248660424278399 / 2251799813685248)
    (by decide +kernel)
  push_cast at vC
  obtain ⟨fp, ep, bp⟩ := rn_fma (A := 1) (B := 2) (C := 384) fw fC fk (hw.trans (by norm_num))
    (by rw [vC, abs_of_pos (by norm_num)]; norm_num) (kL.trans (by linarith only [hX])) (by norm_num)
  have ep := weaken_η ep
  rw [vC] at ep
  obtain ⟨fg, eg, -⟩ := rn_fma (A := 1) (B := 1) (C := 773) fW fc fp
    (by have := abs_le_of_sub W2'; linarith only [this, hww, hsq, hw])
    (by have := abs_le_of_sub c2'; linarith only [this, c1'])
    (bp.trans (by norm_num)) (by norm_num)
  exact ⟨fg, real hw wL L0 herr (polyL_spec hw) W2' c2' c1' ep (weaken_η eg)⟩

end Mathri.Pow.F32.Fast
