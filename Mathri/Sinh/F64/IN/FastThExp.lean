/-
The exp fast path of the binary64 `tanh_in` on `1/8 ≤ a ≤ 20` (`thExpInK`): the numerator and
denominator of `mathri_tanh_cr`'s (`Mathri.Sinh.thExpNDK`, `N/D` within `2^-61` of `tanh a ≥ 1/9`),
the pair `(q0, ql)` of the quotient with the remainder `rem nh dh q0` (`thDivPIn`), then the last
step of `Mathri.Sinh.zStepTh_ok`. `ThDivPairGood rem`: the pair is within `2^-57·T` of `T`,
`|ql| ≤ 2^-6·T`, as `Mathri.Sinh.ThDivCRGood` asks of `cr`'s quotient; with FMA, the remainder
`fma(-q0, dh, nh)` (`fmaRemIn_good`, the proof of `Mathri.Sinh.thDivCR_spec`, on `Mathri.Sinh.thCR_ql`).
-/
module

public import Mathri.Sinh.F64.IN.FastThPoly
public import Mathri.Sinh.F64.TanhKernel
import Mathri.Sinh.F64.TanhDiv
import Mathri.Sinh.F64.CR.TanhZiv
import Mathri.Exp2.F64.CR.Fast
import Mathri.Sinh.F64.CR.TanhFastExp

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The remainder `nh - q0·dh` with FMA. -/
def fmaRemIn (nh dh q0 : Binary64) : Binary64 := ExecFloat.Binary.fma (-q0) dh nh

/-- The quotient `(nh + nl)/(dh + dl)` as the pair `(q0, ql)`, with the remainder `rem`. -/
noncomputable def thDivPIn (rem : Binary64 → Binary64 → Binary64 → Binary64) (nh nl dh dl : Binary64) :
    Binary64 × Binary64 :=
  (nh / dh, (rem nh dh (nh / dh) + (nl - nh / dh * dl)) / dh)

/-- What the exp fast path needs of its remainder: on what the numerator and denominator satisfy
(`ThND`), the pair is within `2^-57·T` of `T`, its low part below `2^-6·T`. -/
def ThDivPairGood (rem : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (nh nl dh dl : Binary64) (T : ℝ), ThND nh nl dh dl T → T ≤ 1 →
    Fin64 (thDivPIn rem nh nl dh dl).1 ∧ Fin64 (thDivPIn rem nh nl dh dl).2 ∧
      |val (thDivPIn rem nh nl dh dl).1 + val (thDivPIn rem nh nl dh dl).2 - T| ≤ T / 2 ^ 57 ∧
      |val (thDivPIn rem nh nl dh dl).2| ≤ T / 2 ^ 6

/-- **The quotient with FMA keeps the pair's bounds.** -/
theorem fmaRemIn_good : ThDivPairGood fmaRemIn := by
  intro nh nl dh dl T hND _
  simp only [thDivPIn, fmaRemIn]
  obtain ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, hnl, hdl, hT, hT9⟩ := hND
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg hnh0]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  obtain ⟨fq, eq, aq⟩ := Mathri.F64.rn_div fnh fdh ann hdh1 (by norm_num)
  have fnq := neg_fin fq
  have aq3 : |val (-(nh / dh))| ≤ 3 := by rw [val_neg fq, abs_neg]; linarith only [aq]
  obtain ⟨fr, er, ar⟩ := rn_fma fnq fdh fnh aq3 adh ann (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul fq fdl aq hdl (by norm_num)
  obtain ⟨fk, ek, ak⟩ := rn_sub fnl fm hnl am (by norm_num)
  obtain ⟨fs, es, as2⟩ := rn_add fr fk ar ak (by norm_num)
  obtain ⟨fql, eql, -⟩ := Mathri.F64.rn_div fs fdh as2 hdh1 (by norm_num)
  rw [val_neg fq] at er
  have key := thDiv_real hdh1 hdh2 hnh0 hnh1 hnl hdl (weaken_η eq) (weaken_η er) (weaken_η em)
    (weaken_η ek) (weaken_η es) (weaken_η eql)
  have hql := thCR_ql hdh1 hdh2 hnh0 hnh1 hnl hdl (weaken_η eq) key
  refine ⟨fq, fql, ?_, by linarith only [hql, hT9]⟩
  have := abs_sub_le (val (nh / dh) + val ((ExecFloat.Binary.fma (-(nh / dh)) dh nh +
    (nl - nh / dh * dl)) / dh)) ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hT, hT9]

/-- The exp fast path of `tanh_in` around any kernel and remainder, on `a`. -/
noncomputable def thExpInK (ker : Ker64) (rem : Binary64 → Binary64 → Binary64 → Binary64)
    (a : Binary64) : Binary64 :=
  let nd := thExpNDK ker a
  let p := thDivPIn rem nd.1 nd.2.1 nd.2.2.1 nd.2.2.2
  zStepW (p.1 * d64 wE56) p.1 p.2

/-- **The exp fast path of `tanh_in`** on `1/8 ≤ a ≤ 20`, given the kernel's promise on `-2a`: a
strict truncation of `tanh a`, or not finite. -/
theorem thExpInK_spec {ker : Ker64} {rem : Binary64 → Binary64 → Binary64 → Binary64}
    (hrem : ThDivPairGood rem) {a : Binary64} (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20)
    (hK : E64KerOK (-(2 * val a) / Real.log 2) (ker (-(a + a)))) :
    ¬ Fin64 (thExpInK ker rem a) ∨ TruncOK (thExpInK ker rem a) (Real.tanh (val a)) := by
  have hND := thExpNDK_spec h0 h1 hK
  have hT9 := hND.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f1, f2, k1, k2⟩ := hrem _ _ _ _ _ hND (Real.tanh_lt_one _).le
  exact zStepTh_ok f1 f2 k1 k2 (le_trans (by norm_num) hT9) (Real.tanh_lt_one _).le

end Mathri.Sinh
