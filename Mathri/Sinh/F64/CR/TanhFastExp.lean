/-
The exp fast path of the correctly rounded binary64 `tanh` on `1/8 ≤ a < 0x40330fc1931f09ca`: `p0`'s
exp path (`Mathri.Sinh.thExpF`) with its last addition left out, the pair `(q0, ql)` of the
quotient, then Ziv's test (`Mathri.Sinh.thCR_ziv`).

`N/D` is within `2^-61` of `tanh a ≥ 1/9` (`Mathri.Sinh.thExpND_spec`) and `q0 + ql` within `2^-95`
of `N/D` (`Mathri.Sinh.thDiv_real`), so within `2^-57·tanh a`; `ql` is below `2^-48` (`thCR_ql`).
On failure the accurate path runs on the word of `-2a = -(a + a)`, the kernel's argument.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.TanhKernel
public import Mathri.Sinh.F64.CR.FastFn
import Mathri.Sinh.F64.P0.TanhDiv
import Mathri.Exp2.F64.CR.Fast

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The quotient `(nh + nl)/(dh + dl)` with one division as the pair `(q0, ql)`, then Ziv's test
with constant width `2^-64`; on failure, the accurate path on the word `w`. -/
def thDivCRF (acc : BitVec 64 → Binary64) (w : BitVec 64) (nh nl dh dl : Binary64) : Binary64 :=
  let inv := d64 wOne64 / dh
  let q0 := nh * inv
  let ql := (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * inv
  zivEF id acc w q0 ql (d64 wE64)

/-- The exp fast path on `a`, with the accurate path `acc` on the word of `-2a`. -/
def thExpCRF (E : E64eWords) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  thDivCRF acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) (thExpND E a).1
    (thExpND E a).2.1 (thExpND E a).2.2.1 (thExpND E a).2.2.2

/-- **The one-division pair `(q0, ql)`**: finite, within `63·2^-70` of `T`, with `|ql| ≤ 2^-44`
and `|q0| ≤ 3`. Shared by `tanh_cr` and `tanh_in`. -/
theorem thDiv1Pair_spec {nh nl dh dl : Binary64} {T : ℝ} (hND : ThND nh nl dh dl T) :
    let inv := d64 wOne64 / dh
    let q0 := nh * inv
    let ql := (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * inv
    Fin64 q0 ∧ Fin64 ql ∧ |val q0 + val ql - T| ≤ 63 / 2 ^ 70 ∧ |val ql| ≤ 1 / 2 ^ 44 ∧
      |val q0| ≤ 3 := by
  intro inv q0 ql
  obtain ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩ := hND
  have h1s : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨f1, v1⟩ := h1s
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg hnh0]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  obtain ⟨fi, ei, ai⟩ := Mathri.F64.rn_div f1 fdh (A := 1) (by rw [v1]; norm_num) hdh1 (by norm_num)
  rw [v1] at ei
  have hdh0 : 0 < val dh := by linarith only [hdh1]
  have a1d : |1 / val dh| ≤ 2 := by
    rw [abs_div, abs_one, abs_of_pos hdh0, div_le_iff₀ hdh0]; linarith only [hdh1]
  have hinv : |val inv * (val dh + val dl) - 1| ≤ 1 / 2 ^ 49 := by
    have e' := abs_le.1 (weaken_η ei)
    have h1 : val inv * (val dh + val dl) - 1 =
        (val inv - 1 / val dh) * val dh + val inv * val dl := by
      field_simp; ring
    have h2 : |(val inv - 1 / val dh) * val dh| ≤
        (1 / 9007199254740992 * 2 + 1 / 2 ^ 200) * 1 := by
      refine pm ?_ adh
      rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, a1d]
    have h3 : |val inv * val dl| ≤ 5 * (1 / 2 ^ 52) := pm (ai.trans (by norm_num)) adl
    rw [h1]
    have := abs_add_le ((val inv - 1 / val dh) * val dh) (val inv * val dl)
    linarith only [this, h2, h3]
  have ainv : |val inv| ≤ 5 := ai.trans (by norm_num)
  have ainv2 : |val inv| ≤ 3 := by
    have := abs_le_of_sub (weaken_η ei); linarith only [this, a1d]
  obtain ⟨fq, eq, aq⟩ := rn_mul fnh fi ann ainv (by norm_num)
  have fnq := neg_fin fq
  have aq3 : |val q0| ≤ 3 := by
    have := abs_le_of_sub (weaken_η eq)
    have := pm ann ainv2
    linarith only [‹|val q0| ≤ _›, this]
  have anq : |val (-q0)| ≤ 2 * (1 / 2 * 5) + 1 := by rw [val_neg fq, abs_neg]; exact aq
  obtain ⟨fr, er, ar⟩ := rn_fma fnq fdh fnh anq adh ann (by norm_num)
  obtain ⟨fk, ek, ak⟩ := rn_fma fnq fdl fnl anq adl anl (by norm_num)
  obtain ⟨fs, es, as⟩ := rn_add fr fk ar ak (by norm_num)
  obtain ⟨fql, eql, -⟩ := rn_mul fs fi as ainv (by norm_num)
  rw [val_neg fq] at er ek
  have key := thDiv1_real hdh1 hdh2 hnh0 hnh1 anl adl (e := 1 / 2 ^ 49) (by norm_num) (by norm_num)
    hinv (weaken_η eq) (weaken_η er) (weaken_η ek) (weaken_η es)
  set Q := (val nh + val nl) / (val dh + val dl) with hQd
  have hQ : |Q| ≤ 2 := by
    have hdl' := abs_le.1 adl
    have hD0 : 0 < val dh + val dl := by linarith only [hdh1, hdl'.1]
    rw [hQd, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have : |val nh + val nl| ≤ 1 / 2 + 1 / 2 ^ 52 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hnh0]; linarith only [hnh1, anl])
    linarith only [this, hdh1, hdl'.1]
  have hQe : |Q| * (1 / 2 ^ 49 * (1 / 2 ^ 49 + 1 / 2 ^ 52)) ≤
      2 * (1 / 2 ^ 49 * (1 / 2 ^ 49 + 1 / 2 ^ 52)) :=
    mul_le_mul_of_nonneg_right hQ (by norm_num)
  have hsiQ : |val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv +
      val q0 - Q| ≤ 3 / 2 ^ 72 := by linarith only [key, hQe]
  -- Bound `|Q - q0|` to bound `|s * inv|`
  have hD0 : 0 < val dh + val dl := by linarith only [hdh1, (abs_le.1 adl).1]
  have hniQ : |val nh * val inv - Q| ≤ 1 / 2 ^ 47 := by
    have e1 : (val nh * val inv - Q) * (val dh + val dl) =
        Q * (val inv * (val dh + val dl) - 1) * (val dh + val dl) -
        val nl * (1 + (val inv * (val dh + val dl) - 1)) := by
      rw [hQd]; field_simp; ring
    have k1 : |Q * (val inv * (val dh + val dl) - 1) * (val dh + val dl)| ≤
        2 * (1 / 2 ^ 49) * (val dh + val dl) := by
      rw [abs_mul, abs_of_pos hD0]
      exact mul_le_mul_of_nonneg_right (pm hQ hinv) hD0.le
    have h1e : |1 + (val inv * (val dh + val dl) - 1)| ≤ 1 + 1 / 2 ^ 49 :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hinv])
    have k2 : |val nl * (1 + (val inv * (val dh + val dl) - 1))| ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 49) :=
      pm anl h1e
    have hD4 : 1 / 4 ≤ val dh + val dl := by linarith only [hdh1, (abs_le.1 adl).1]
    have hprod : |val nh * val inv - Q| * (val dh + val dl) ≤ 1 / 2 ^ 47 * (val dh + val dl) := by
      rw [← abs_of_pos hD0, ← abs_mul, abs_of_pos hD0, e1]
      have := abs_sub (Q * (val inv * (val dh + val dl) - 1) * (val dh + val dl))
        (val nl * (1 + (val inv * (val dh + val dl) - 1)))
      linarith only [this, k1, k2, hD4]
    exact le_of_mul_le_mul_right hprod hD0
  have hQq : |Q - val q0| ≤ 1 / 2 ^ 46 := by
    have eq' := weaken_η eq
    have ani : |val nh * val inv| ≤ 2 := by have := pm ann ainv2; linarith only [this]
    have := abs_sub_le Q (val nh * val inv) (val q0)
    rw [abs_sub_comm (val nh * val inv) (val q0), abs_sub_comm Q (val nh * val inv)] at this
    linarith only [this, hniQ, eq', ani]
  have asi : |val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv| ≤
      1 / 2 ^ 45 := by
    have e2 : val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv =
        (val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv +
          val q0 - Q) + (Q - val q0) := by ring
    rw [e2]
    have := abs_add_le (val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) *
      val inv + val q0 - Q) (Q - val q0)
    linarith only [this, hsiQ, hQq]
  have eql' : |val ql - val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) *
      val inv| ≤ 1 / 2 ^ 97 := by
    have := weaken_η eql; linarith only [this, asi]
  have hql : |val ql| ≤ 1 / 2 ^ 44 := by
    have := abs_le_of_sub eql'; linarith only [this, asi]
  have hqT : |val q0 + val ql - T| ≤ 63 / 2 ^ 70 := by
    have e3 : val q0 + val ql - T =
        (val ql - val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv) +
        (val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv +
          val q0 - Q) + (Q - T) := by ring
    rw [e3]
    have := abs_add_three
      (val ql - val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv)
      (val (ExecFloat.Binary.fma (-q0) dh nh + ExecFloat.Binary.fma (-q0) dl nl) * val inv +
        val q0 - Q)
      (Q - T)
    linarith only [this, eql', hsiQ, hR]
  exact ⟨fq, fql, hqT, hql, aq3⟩

/-- **The quotient's fast path**: for `N/D` within `31·2^-69` of `T ≥ 1/9`, `T ≤ 1`, the accurate
path or `RN(T)`. -/
private theorem thDivCR_spec {acc : BitVec 64 → Binary64} {w : BitVec 64} {nh nl dh dl : Binary64} {T : ℝ}
    (hND : ThND nh nl dh dl T) (_ : T ≤ 1) :
    thDivCRF acc w nh nl dh dl = acc w ∨
      (Fin64 (thDivCRF acc w nh nl dh dl) ∧ val (thDivCRF acc w nh nl dh dl) = Model.roundAt fmt T) := by
  obtain ⟨fq, fql, hqT, hql, aq3⟩ := thDiv1Pair_spec hND
  unfold thDivCRF zivEF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
  obtain ⟨fE, vE⟩ := wE64_spec
  exact ziv_e fq fql fE hqT (by rw [vE]; norm_num) (by rw [vE]; norm_num)
    (hql.trans (by norm_num)) (aq3.trans (by norm_num))
    (by rw [vE]; linarith only [hql]) (by rw [eq_of_xor hb])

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
`thExpCRK (efKer64F E) thDivCRF`. -/
def thExpCRK (ker : Ker64) (dv : (BitVec 64 → Binary64) → BitVec 64 → Binary64 → Binary64 →
    Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  dv acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) (thExpNDK ker a).1
    (thExpNDK ker a).2.1 (thExpNDK ker a).2.2.1 (thExpNDK ker a).2.2.2

theorem thExpCRF_eq (E : E64eWords) : thExpCRF E = thExpCRK (efKer64F E) thDivCRF := rfl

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
    (hK : E64KerOK (-(2 * val a) / Real.log 2) (efKer64F E (-(a + a)))) :
    thExpCRF E acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) ∨
      (Fin64 (thExpCRF E acc a) ∧ val (thExpCRF E acc a) = Model.roundAt fmt (Real.tanh (val a))) := by
  rw [thExpCRF_eq]
  exact thExpCRK_spec thDivCRF_good h0 h1 hK

end Mathri.Sinh
