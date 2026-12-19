/-
The binary32 `atan2f` programs `_pN` keep their promise (`atan2f_spec`): around a tier whose
polynomial is within `eT` of `arctan` (`A2Tier.Approx`) and whose four quadrants are covered by
checked pieces, `atan2f(y, x)` is within `2^N` ulp of `atan2(y, x)` on finite `x ≠ 0`, `y ≠ 0`.

With `a ≤ b` the magnitudes and `Q = a/b`, `q = RN(Q)` lies in `[0, 1]`; the magnitude of the result
is `a2fG xpos inv Q` (`Mathri.Atan2.a2fG_eq`), which is within `Tier.err` of the ideal sum of the
quadrant on the piece of `q` (`quad_err`: the polynomial's error, `arctan Q` against `arctan q`, the
constants). Where `x > 0`, `|y| ≤ |x|` and `q < 2^-12` the program returns `q`, within 4 ulp of
`arctan Q` (`tiny_close`).
-/
module

public import Mathri.Atan2.F32.Pn.Tier
public import Mathri.Atan2.F32.Pn.Fn
public import Mathri.Atan2.F32.Spec
import Mathri.Atan.F32.P1.Err
import Mathri.Atan.F32.P1.Shell
import Mathri.Atan.F32.Pn.Shell
import Mathri.Atan.F32.AsinRed
import Mathri.Atan.F32.AnyMode.Tiny
import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan2.Pn

set_option exponentiation.threshold 2000

open Mathri.Atan.P1 Mathri.Atan.Pn Mathri.Atan.F32.P1.Data FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 val ulp wordOf fmt fmt_ieee big_le_posMax wordAbs32 word_cmp32 ax_toNat
  OnGrid)
open Mathri.Sinh (hb)

/-- The polynomial of a tier within `eT` of `arctan`. -/
def A2Tier.Approx (T : A2Tier) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 → |Real.arctan q - q * hb T.L (q ^ 2)| ≤ (T.eT : ℝ) * q

/-- The quadrant of `xpos`, `inv`. -/
def quadOf (xpos inv : Bool) : Quad :=
  if xpos then (if inv then .posHi else .posLo) else (if inv then .negHi else .negLo)

/-- The node `d` of a tier as the model's `dF`. -/
noncomputable abbrev A2Tier.dF (T : A2Tier) (q k C D : Binary32) : Binary32 :=
  T.d.evF (env5 q (d32 wZero32) k C D)

theorem sum_quad (T : A2Tier) (xpos inv : Bool) (q : Binary32) :
    ExecFloat.Binary.fma (kSel xpos inv) q (cSel xpos inv) +
      T.dF q (kSel xpos inv) (cSel xpos inv) (dSel xpos inv) = T.sum (quadOf xpos inv) q := by
  cases xpos <;> cases inv <;> rfl

/-! ## The ideal sums -/

variable {T : A2Tier}

/-- `arctan Q` against `q·T(q²)` for `q = RN(Q)` on a piece holding `q`. -/
theorem at_err (hT : T.Approx) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {q : ℝ}
    (hq : q = Model.roundAt fmt Q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {p : Piece}
    (hp1 : (p.lo : ℝ) ≤ q) (hp2 : q ≤ p.hi) :
    |Real.arctan Q - q * hb T.L (q ^ 2)| ≤
      (T.eT : ℝ) * p.hi + (eQ p : ℝ) /
        (1 + ((max (p.lo - eQ p) 0 : ℚ) : ℝ) * ((max (p.lo - eQ p) 0 : ℚ) : ℝ)) := by
  have hA := hT q hq0 hq1
  have he : (0 : ℝ) ≤ T.eT := by
    have := (abs_nonneg _).trans (hT 1 (by norm_num) le_rfl)
    nlinarith only [this]
  have hyq : |Q - q| ≤ (eQ p : ℝ) := by
    have hM : |Q| ≤ ((min 1 ((p.hi + 1 / 2 ^ 150) * (1 + 1 / 2 ^ 23)) : ℚ) : ℝ) := by
      rw [abs_of_nonneg hQ0]; push_cast
      refine le_min hQ1 ((inv_le hQ0).trans ?_)
      rw [← hq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp2]) (by norm_num)
    have := rb_sound hM
    rw [← hq, abs_sub_comm] at this
    exact this
  set m := ((max (p.lo - eQ p) 0 : ℚ) : ℝ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; exact_mod_cast le_max_right _ _
  have hmq : m ≤ q := by
    rw [hm]; push_cast
    have : (0 : ℝ) ≤ eQ p := (abs_nonneg _).trans hyq
    exact max_le (by linarith only [hp1, this]) hq0
  have hmy : m ≤ Q := by
    rw [hm]; push_cast
    exact max_le (by linarith only [hp1, (abs_le.1 hyq).1]) hQ0
  have hL := atan_lip hm0 hmy hmq
  have hL' : |Real.arctan Q - Real.arctan q| ≤ (eQ p : ℝ) / (1 + m * m) := by
    refine hL.trans ?_
    rw [← sq]; exact div_le_div_of_nonneg_right hyq (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hp2 he
  rw [abs_le] at hA hL' ⊢
  constructor <;> linarith only [hA.1, hA.2, hL'.1, hL'.2, hmul]

/-- **The magnitude against the ideal sum of its quadrant.** -/
theorem quad_err (hT : T.Approx) (xpos inv : Bool) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {q : ℝ}
    (hq : q = Model.roundAt fmt Q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {p : Piece}
    (hp1 : (p.lo : ℝ) ≤ q) (hp2 : q ≤ p.hi) :
    |a2fG xpos inv Q - (((quadOf xpos inv).kcd.2.1.q : ℝ) + (quadOf xpos inv).kcd.2.2.q +
        (quadOf xpos inv).kcd.1.q * (q * hb T.L (q ^ 2)))| ≤ (T.err (quadOf xpos inv) p : ℝ) := by
  have h := at_err hT hQ0 hQ1 hq hq0 hq1 hp1 hp2
  have h2 := pi2_err
  have h1 := pi_err
  unfold A2Tier.err
  cases xpos <;> cases inv <;>
    simp only [quadOf, a2fG, Quad.kcd, Quad.res, cOne, cMOne, cZero, cPI2h, cPI2l, cPIh, cPIl,
      qOne32, qMOne32, qZero32, Bool.false_eq_true, ite_true, ite_false] <;>
    push_cast at h h1 h2 ⊢ <;> rw [abs_le] at h h1 h2 ⊢ <;> constructor <;>
    linarith only [h.1, h.2, h1.1, h1.2, h2.1, h2.2]

/-! ## The tiny branch -/

/-- `q = RN(Q)` below `2^-12` is within 4 ulp of `arctan Q`. -/
theorem tiny_close {Q : ℝ} (hQ0 : 0 < Q) {q : ℝ} (hq : q = Model.roundAt fmt Q)
    (hq12 : q < 1 / 2 ^ 12) :
    |q - Real.arctan Q| ≤ 2 ^ (2 : ℤ) * ulp (Real.arctan Q) := by
  have g12 : OnGrid (1 / 2 ^ 12) := ⟨1, -12, by norm_num, by norm_num, by norm_num⟩
  have hQ12 : Q ≤ 1 / 2 ^ 12 := by
    by_contra hc
    have := rn_ge g12 (not_le.1 hc).le
    rw [← hq] at this
    linarith only [this, hq12]
  have h1 := Mathri.Atan.tiny_atan_real hQ0.le hQ12
  have h2 := (Model.abs_roundAt_sub_le fmt Q).trans (F32.halfUlp_le Q)
  rw [F32.u_eq, F32.η_eq, abs_of_pos hQ0, ← hq] at h2
  have hF0 : 0 < Real.arctan Q := Real.arctan_pos.2 hQ0
  have hu := F32.ulp_ge (Real.arctan Q)
  rw [abs_of_pos hF0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  obtain ⟨c, hc, hce, -⟩ := F32.ulp_spec (Real.arctan Q)
  have hu2 : (1 / 2 ^ 149 : ℝ) ≤ ulp (Real.arctan Q) := by
    rw [hce, show (1 / 2 ^ 149 : ℝ) = 2 ^ (-149 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hu, hu2, hF0]

/-! ## The general case -/

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

private theorem wa_tiny : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold wordAbs32; norm_num

/-- The word of `|z|`. -/
private theorem word_abs (z : Binary32) :
    wordOf z &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs z)) := by
  rw [F32.toNatBits_abs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The general case of `atan2f`** on finite `x ≠ 0`, `y ≠ 0`. -/
theorem gen_spec (hT : T.Approx) (hN : 2 ≤ T.N) {ps : Quad → List Piece}
    (hps : ∀ k, T.allOK k (ps k) = true) {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y)
    (hx0 : val x ≠ 0) (hy0 : val y ≠ 0) :
    ∃ z : Binary32, Fin32 z ∧
      |val z - a2fF (val y) (val x)| ≤ 2 ^ (T.N : ℤ) * ulp (a2fF (val y) (val x)) ∧
      genF T.dF (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  set ax := wordOf x &&& 0x7fffffff#32 with hax
  set ay := wordOf y &&& 0x7fffffff#32 with hay
  set inv := decide (ax.toNat < ay.toNat) with hinv
  set xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat) with hxp
  obtain ⟨fX, vX⟩ := aOf_ax hx
  obtain ⟨fY, vY⟩ := aOf_ax hy
  set a : Binary32 := ExecFloat.Binary.ofNatBits (if inv then ax else ay).toNat with ha
  set b : Binary32 := ExecFloat.Binary.ofNatBits (if inv then ay else ax).toNat with hb'
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := ax_toNat x
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 := ax_toNat y
  have hfacts : Fin32 a ∧ Fin32 b ∧ val a = (if inv then |val x| else |val y|) ∧
      val b = (if inv then |val y| else |val x|) ∧ val a ≤ val b := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [ha, hb', hi, Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, vY, vX, by rw [vY, vX]; exact Mathri.Atan2.abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [ha, hb', hi, ite_true]
      exact ⟨fX, fY, vX, vY, by rw [vX, vY]; exact Mathri.Atan2.abs_mono32 hx hy hle⟩
  obtain ⟨fA, fB, vA, vB, hAB⟩ := hfacts
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hA0 : 0 < val a := by rw [vA]; split_ifs <;> assumption
  have hB0 : 0 < val b := lt_of_lt_of_le hA0 hAB
  have hxpos : xpos = true ↔ 0 < val x := by
    rw [hxp, decide_eq_true_iff]; constructor
    · intro h; exact lt_of_le_of_ne (Mathri.Atan.sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra hc; have := Mathri.Atan.sign_nonpos hc; linarith only [this, h]
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← vA, ← vB] at hG
  set Q := val a / val b with hQ
  have hQ0 : 0 < Q := div_pos hA0 hB0
  have hQ1 : Q ≤ 1 := (div_le_one hB0).2 hAB
  have fq : Fin32 (a / b) := div_fin32 fA fB hB0.ne' (by
    rw [abs_of_pos hQ0]; exact hQ1.trans (by norm_num))
  have vq : val (a / b) = Model.roundAt fmt Q := div_val32 fB fq
  have hq0 : 0 ≤ val (a / b) := by
    rw [vq]; exact rn_ge ⟨0, 0, by simp, by norm_num, by norm_num⟩ hQ0.le
  have hq1 : val (a / b) ≤ 1 := by
    rw [vq]; exact rn_le ⟨1, 0, by simp, by norm_num, by norm_num⟩ hQ1
  set q := a / b with hqdef
  have hwq : (wordOf q &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits q % 2 ^ 31 :=
    ax_toNat q
  -- the result before `abs`
  set tiny := decide ((if xpos then (if inv then 0xffffffff#32 else wordOf q &&& 0x7fffffff#32)
    else 0xffffffff#32).toNat < (0x39800000#32).toNat) with htiny
  have hz : ∃ z : Binary32, Fin32 z ∧
      |val z - a2fF (val y) (val x)| ≤ 2 ^ (T.N : ℤ) * ulp (a2fF (val y) (val x)) ∧
      z = (if tiny then q else T.sum (quadOf xpos inv) q) := by
    cases ht : tiny
    · -- the tiers
      have hL : ((quadOf xpos inv).lo : ℝ) ≤ val q := by
        cases hp : xpos <;> cases hi : inv <;> simp only [quadOf, Quad.lo, Bool.false_eq_true,
          ite_true, ite_false] <;> try (push_cast; exact hq0)
        have : ¬ (ExecFloat.Binary.toNatBits q % 2 ^ 31 < 0x39800000) := by
          have h := ht
          rw [htiny, hp, hi] at h
          simp only [ite_true, Bool.false_eq_true, ite_false, decide_eq_false_iff_not] at h
          rw [hwq] at h; exact h
        have hc := word_cmp32 fq (c := 0x39800000) (by norm_num)
        rw [wa_tiny] at hc
        rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits q % 2 ^ 31) with h' | h'
        · have := hc.2.2 h'; rw [abs_of_nonneg hq0] at this; push_cast; linarith only [this]
        · have := hc.2.1 (by omega); rw [abs_of_nonneg hq0] at this; push_cast; linarith only [this]
      obtain ⟨f, e⟩ := A2Tier.core (hps (quadOf xpos inv)) fq hL hq1 (F := a2fG xpos inv Q)
        (fun p hp1 hp2 => quad_err hT xpos inv hQ0.le hQ1 vq hq0 hq1 hp1 hp2)
      rw [hG] at e
      exact ⟨_, f, e, by simp⟩
    · -- the tiny branch
      have hc : xpos = true ∧ inv = false ∧
          ExecFloat.Binary.toNatBits q % 2 ^ 31 < 0x39800000 := by
        have h := ht
        rw [htiny] at h
        cases hp : xpos <;> cases hi : inv <;> simp [hp, hi] at h
        exact ⟨rfl, rfl, by rw [← hwq]; exact h⟩
      obtain ⟨hp, hi, hw⟩ := hc
      have h12 : val q < 1 / 2 ^ 12 := by
        have := (word_cmp32 fq (c := 0x39800000) (by norm_num)).1 hw
        rw [wa_tiny, abs_of_nonneg hq0] at this; exact this
      have hF : a2fG xpos inv Q = Real.arctan Q := by simp [a2fG, hp, hi]
      rw [hF] at hG
      have e := tiny_close hQ0 vq h12
      rw [hG] at e
      refine ⟨q, fq, e.trans ?_, by simp⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hN))
        (ulp_nonneg32 _)
  obtain ⟨z, zf, ze, hzd⟩ := hz
  have hF0 : 0 ≤ a2fF (val y) (val x) := (a2fF_bnd _ _).1
  obtain ⟨f', e'⟩ := abs_kerN zf hF0 ze
  refine ⟨_, f', e', ?_⟩
  rw [← word_abs, hzd]
  unfold genF
  dsimp only
  rw [sum_quad]

/-- **`atan2f` around a tier**: within `2^N` ulp, with the special values of Annex F. -/
theorem atan2f_spec (hT : T.Approx) (hN : 2 ≤ T.N) {ps : Quad → List Piece}
    (hps : ∀ k, T.allOK k (ps k) = true) : Atan2Spec32 (atan2fG (genF T.dF)) T.N := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨z, zf, ze, hz⟩ := gen_spec hT hN hps hx hy hx0 hy0
  obtain ⟨f, e, hu⟩ := shell_close _ hy hx hy0 hx0 zf hz
  exact ⟨f, by rw [e, hu]; exact ze⟩

end Mathri.Atan2.Pn
