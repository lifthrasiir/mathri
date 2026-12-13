/-
The exp fast path of the correctly rounded binary64 `tanh` on `1/8 ≤ a < 0x40330fc1931f09ca`: `p0`'s
exp path (`Mathri.Sinh.thExpF`) with its last addition left out, the pair `(q0, ql)` of the
quotient, then Ziv's test (`Mathri.Sinh.thCR_ziv`).

`N/D` is within `2^-61` of `tanh a ≥ 1/9` (`Mathri.Sinh.thExpND_spec`) and `q0 + ql` within `2^-95`
of `N/D` (`Mathri.Sinh.thDiv_real`), so within `2^-57·tanh a`; `ql` is below `2^-48` (`thCR_ql`).
On failure the accurate path runs on the word of `-2a = -(a + a)`, the kernel's argument.
-/
module

public import Mathri.Sinh.F64.TanhKernel
public import Mathri.Sinh.F64.CR.FastFn
import Mathri.Sinh.F64.CR.TanhZiv
import Mathri.Exp2.F64.CR.Fast

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The quotient `(nh + nl)/(dh + dl)` as the pair `(q0, ql)`, then Ziv's test; on failure, the
accurate path on the word `w`. -/
def thDivCRF (acc : BitVec 64 → Binary64) (w : BitVec 64) (nh nl dh dl : Binary64) : Binary64 :=
  let q0 := nh / dh
  let r := ExecFloat.Binary.fma (-q0) dh nh
  chZivF id acc w q0 ((r + (nl - q0 * dl)) / dh)

/-- The exp fast path on `a`, with the accurate path `acc` on the word of `-2a`. -/
def thExpCRF (E : E64eWords) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  thDivCRF acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) (thExpND E a).1
    (thExpND E a).2.1 (thExpND E a).2.2.1 (thExpND E a).2.2.2

/-- The low part of the quotient is small. -/
private theorem thCR_ql {nh nl dh dl q0 ql : ℝ} (hdh1 : 1 / 2 ≤ dh) (hdh2 : dh ≤ 1) (hnh0 : 0 ≤ nh)
    (hnh1 : nh ≤ 1 / 2) (hnl : |nl| ≤ 1 / 2 ^ 52) (hdl : |dl| ≤ 1 / 2 ^ 52)
    (hq0 : |q0 - nh / dh| ≤ 1 / 9007199254740992 * |nh / dh| + 1 / 2 ^ 200)
    (key : |q0 + ql - (nh + nl) / (dh + dl)| ≤ 1 / 2 ^ 95) : |ql| ≤ 1 / 2 ^ 48 := by
  have hd0 : 0 < dh := by linarith only [hdh1]
  have hdl' := abs_le.1 hdl
  have hD : 1 / 4 ≤ dh + dl := by linarith only [hdh1, hdl'.1]
  have hq : nh / dh ≤ 1 := by rw [div_le_one hd0]; linarith only [hnh1, hdh1]
  have hq' : 0 ≤ nh / dh := div_nonneg hnh0 hd0.le
  have e : (nh + nl) / (dh + dl) - nh / dh = (nl * dh - nh * dl) / ((dh + dl) * dh) := by
    field_simp; ring
  have k1 : |nl * dh| ≤ 1 / 2 ^ 52 * 1 := pm hnl (by rw [abs_of_pos hd0]; exact hdh2)
  have k2 : |nh * dl| ≤ 1 / 2 * (1 / 2 ^ 52) := pm (by rw [abs_of_nonneg hnh0]; exact hnh1) hdl
  have hP : 1 / 8 ≤ (dh + dl) * dh := by nlinarith only [hD, hdh1]
  have k3 : |(nh + nl) / (dh + dl) - nh / dh| ≤ 12 / 2 ^ 52 := by
    have hP0 : 0 < (dh + dl) * dh := by linarith only [hP]
    rw [e, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    have := abs_sub (nl * dh) (nh * dl)
    have k4 : 12 / 2 ^ 52 * (1 / 8) ≤ 12 / 2 ^ 52 * ((dh + dl) * dh) :=
      mul_le_mul_of_nonneg_left hP (by norm_num)
    linarith only [this, k1, k2, k4]
  rw [abs_of_nonneg hq'] at hq0
  have t := abs_sub_le ql (q0 + ql - (nh + nl) / (dh + dl)) 0
  have e2 : ql - (q0 + ql - (nh + nl) / (dh + dl)) = (nh + nl) / (dh + dl) - nh / dh + (nh / dh - q0) := by
    ring
  have t1 : |ql - (q0 + ql - (nh + nl) / (dh + dl))| ≤ 12 / 2 ^ 52 + (1 / 2 ^ 53 + 1 / 2 ^ 200) := by
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add k3 ?_)
    rw [abs_sub_comm]; linarith only [hq0, hq]
  rw [sub_zero, sub_zero] at t
  linarith only [t, t1, key]

/-- **The quotient's fast path**: for `N/D` within `2^-61` of `T ≥ 1/9`, `T ≤ 1`, the accurate
path or `RN(T)`. -/
private theorem thDivCR_spec {acc : BitVec 64 → Binary64} {w : BitVec 64} {nh nl dh dl : Binary64} {T : ℝ}
    (hND : ThND nh nl dh dl T) (hT1 : T ≤ 1) :
    thDivCRF acc w nh nl dh dl = acc w ∨
      (Fin64 (thDivCRF acc w nh nl dh dl) ∧ val (thDivCRF acc w nh nl dh dl) = Model.roundAt fmt T) := by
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
  unfold thDivCRF chZivF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
  obtain ⟨fE, vE⟩ := wE56_spec
  have hy : |val (nh / dh) + val ((ExecFloat.Binary.fma (-(nh / dh)) dh nh + (nl - nh / dh * dl)) / dh) -
      T| ≤ T / 2 ^ 57 := by
    have := abs_sub_le (val (nh / dh) + val ((ExecFloat.Binary.fma (-(nh / dh)) dh nh +
      (nl - nh / dh * dl)) / dh)) ((val nh + val nl) / (val dh + val dl)) T
    linarith only [this, key, hT, hT9]
  exact thCR_ziv fq fql fE vE hy le_rfl (by linarith only [hql, hT9]) (by linarith only [hT9]) hT1
    (by rw [eq_of_xor hb])

/-- What the exp fast path needs of its quotient: the accurate path, or `RN(T)`, on what the
numerator and denominator satisfy (`ThND`). -/
def ThDivCRGood (dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 → Binary64 → Binary64 →
    Binary64 → Binary64) : Prop :=
  ∀ (acc : BitVec 64 → Binary64) (w : BitVec 64) (nh nl dh dl : Binary64) (T : ℝ),
    ThND nh nl dh dl T → T ≤ 1 →
    dv acc w nh nl dh dl = acc w ∨
      (Fin64 (dv acc w nh nl dh dl) ∧ val (dv acc w nh nl dh dl) = Model.roundAt fmt T)

theorem thDivCRF_good : ThDivCRGood thDivCRF := fun _ _ _ _ _ _ _ hND hT1 => thDivCR_spec hND hT1

/-- The exp fast path around any kernel and quotient: `thExpCRF E` is
`thExpCRK (efKer64 E) thDivCRF`. -/
def thExpCRK (ker : Ker64) (dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 → Binary64 →
    Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  dv acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) (thExpNDK ker a).1
    (thExpNDK ker a).2.1 (thExpNDK ker a).2.2.1 (thExpNDK ker a).2.2.2

theorem thExpCRF_eq (E : E64eWords) : thExpCRF E = thExpCRK (efKer64 E) thDivCRF := rfl

/-- **The exp fast path** on `1/8 ≤ a ≤ 20`, around any kernel and quotient. -/
theorem thExpCRK_spec {ker : Ker64} {dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 →
    Binary64 → Binary64 → Binary64 → Binary64} (hdv : ThDivCRGood dv)
    {acc : BitVec 64 → Binary64} {a : Binary64}
    (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20)
    (hK : E64KerOK (-(2 * val a) / Real.log 2) (ker (-(a + a)))) :
    thExpCRK ker dv acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) ∨
      (Fin64 (thExpCRK ker dv acc a) ∧
        val (thExpCRK ker dv acc a) = Model.roundAt fmt (Real.tanh (val a))) :=
  hdv _ _ _ _ _ _ _ (thExpNDK_spec h0 h1 hK) (Real.tanh_lt_one _).le

/-- **The exp fast path** on `1/8 ≤ a ≤ 20`, given the kernel's promise on `-2a`. -/
theorem thExpCR_spec {E : E64eWords} {acc : BitVec 64 → Binary64} {a : Binary64}
    (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20)
    (hK : E64KerOK (-(2 * val a) / Real.log 2) (efKer64 E (-(a + a)))) :
    thExpCRF E acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) ∨
      (Fin64 (thExpCRF E acc a) ∧ val (thExpCRF E acc a) = Model.roundAt fmt (Real.tanh (val a))) := by
  rw [thExpCRF_eq]
  exact thExpCRK_spec thDivCRF_good h0 h1 hK

end Mathri.Sinh
