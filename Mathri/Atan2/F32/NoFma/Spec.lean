/-
The FMA-free binary32 `atan2f` programs of round-to-nearest keep their promise (`atan2fN_spec`):
around a polynomial of `Mathri.Atan.AtPolyOK` whose kernel `t` is within `B·q + 2^-189` of
`arctan q` (`Mathri.Atan.atNT_abs`, `B = ε + C + L/2^53`), with `3/2·(B + 2^-48) ≤ c` and
`1/2 + 2^25·c ≤ 2^p`, the general case of `Mathri.Atan2.genFN` is within `2^p` ulp of
`atan2(y, x)` on finite `x ≠ 0`, `y ≠ 0`.

With `Q = a/b ≤ 1` and `q = RN(Q)`, the errors of `Mathri.Atan2.F32.NoFma.Err` are relative above
`Q = 2^-130` in the first octant and below an ulp under it; in the other quadrants `G ≥ π/4`.
-/
module

public import Mathri.Atan2.F32.NoFma.Fn
import Mathri.Atan2.F32.NoFma.Err
public import Mathri.Atan2.F32.Spec
import Mathri.Atan.F32.Arc
import Mathri.Atan.F32.P1.Err
import Mathri.Atan.F32.P1.Shell
import Mathri.Atan.F32.Pn.Shell
import Mathri.Atan.F32.AsinRed
import Mathri.Atan.F32.NoFma.AtApprox
import Mathri.F32.LastRnd
import Mathri.F32.NearClose
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan2.NoFma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (AtPolyOK atNT atNT_abs rn_unit wPI2 wPI wPI2_spec wPI_spec ofW_spec)
open Mathri.F32 (ofW wordOf)

/-! ## The general case -/

private theorem word_abs (z : Binary32) :
    wordOf z &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs z)) := by
  rw [F32.toNatBits_abs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `r` below `2^-129` rounded to binary32: within `2^-153 + 2^-150` of `r`. -/
private theorem small_close {r : Binary64} (fr : Fin64 r) {F : ℝ}
    (hr : |val r| ≤ 1 / 2 ^ 129) :
    F32.Fin32 (F64.rndF r) ∧
      |F32.val (F64.rndF r) - F| ≤ 1 / 2 ^ 153 + 1 / 2 ^ 150 + |val r - F| := by
  obtain ⟨f, e⟩ := F32.rndF_near fr (by rw [F32.posMax_eq]; refine hr.trans ?_; norm_num)
  refine ⟨f, ?_⟩
  have h2 := (Model.abs_roundAt_sub_le F32.fmt (val r)).trans (F32.halfUlp_le (val r))
  rw [F32.u_eq, F32.η_eq] at h2
  have tri := abs_sub_le (F32.val (F64.rndF r)) (val r) F
  have k : 1 / 2 ^ 24 * |val r| ≤ 1 / 2 ^ 24 * (1 / 2 ^ 129) :=
    mul_le_mul_of_nonneg_left hr (by norm_num)
  linarith only [tri, e, h2, k]

/-- The general case after the choice of `a`, `b`: `q` within `2^-53·Q + 2^-200` of
`Q = a/b ∈ (0, 1]`, rounded to binary32 within `2^p` ulp of `G = a2fG xpos inv Q`. -/
private theorem quad_close {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C c : ℝ} {p : ℤ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hε : 0 ≤ ε)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C) (hC0 : 0 ≤ C)
    (hc : 3 / 2 * (ε + C + L / 2 ^ 53 + 1 / 2 ^ 48) ≤ c) (hc4 : c ≤ 1 / 4)
    (hp0 : 0 ≤ p) (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p)
    {q : Binary64} (fq : Fin64 q) (hq0 : 0 ≤ val q) (hq1 : val q ≤ 1) {Q : ℝ} (hQ0 : 0 < Q)
    (hQ1 : Q ≤ 1) (hqQ : |val q - Q| ≤ 1 / 9007199254740992 * Q + 1 / 2 ^ 200) (xpos inv : Bool) :
    ∃ z : Binary32, F32.Fin32 z ∧
      |F32.val z - a2fG xpos inv Q| ≤ 2 ^ p * F32.ulp (a2fG xpos inv Q) ∧
      z = F64.rndF (a2fRN pe xpos inv q) := by
  set B := ε + C + L / 2 ^ 53 with hBd
  have hB0 : 0 ≤ B := by
    have : 0 ≤ L / 2 ^ 53 := div_nonneg hL0 (by norm_num)
    linarith only [this, hε, hC0, hBd]
  have hB : B ≤ 1 / 6 := by linarith only [hc, hc4]
  have hc0 : 0 ≤ c := by linarith only [hc, hB0]
  have hF04 : 0 ≤ a2fG xpos inv Q ∧ a2fG xpos inv Q ≤ 4 := by
    have hA0 := Real.arctan_nonneg.2 hQ0.le
    have hA1 : Real.arctan Q ≤ Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hQ1
    have hp3 := Real.pi_gt_three
    have hp4 := Real.pi_lt_four
    unfold a2fG
    split_ifs <;> constructor <;> linarith only [hA0, hA1, hp3, hp4]
  obtain ⟨hF0, hF4⟩ := hF04
  -- the relative case
  have rel : Fin64 (a2fRN pe xpos inv q) →
      |val (a2fRN pe xpos inv q) - a2fG xpos inv Q| ≤
        c * a2fG xpos inv Q →
      ∃ z : Binary32, F32.Fin32 z ∧
        |F32.val z - a2fG xpos inv Q| ≤
          2 ^ p * F32.ulp (a2fG xpos inv Q) ∧
        z = F64.rndF (a2fRN pe xpos inv q) := fun fr er => by
    have hr4 : |val (a2fRN pe xpos inv q)| ≤ 16777215 * 2 ^ (104 : ℤ) := by
      have := abs_le_of_sub er
      have k := mul_le_mul_of_nonneg_right hc4 hF0
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
      rw [abs_of_nonneg hF0] at this; linarith only [this, k, hF4]
    have er' : |val (a2fRN pe xpos inv q) - a2fG xpos inv Q| ≤
        c * |a2fG xpos inv Q| := by rwa [abs_of_nonneg hF0]
    obtain ⟨f, e⟩ := F32.NearLast.close F32.rndF_near fr hr4 er' hc0 hp
    exact ⟨_, f, e, rfl⟩
  by_cases hk : xpos = true ∧ inv = false
  · obtain ⟨hp', hi⟩ := hk
    have er : Fin64 (a2fRN pe xpos inv q) ∧
        |val (a2fRN pe xpos inv q) - a2fG xpos inv Q| ≤
          (B + 1 / 2 ^ 52) * Q + 1 / 2 ^ 188 := by
      simp only [a2fRN, a2fG, hp', hi, Bool.false_eq_true, ite_true, ite_false]
      exact lo_err h hMP hL0 hL hC hB0 hB fq hq0 hq1 hQ0.le hqQ
    obtain ⟨fr, er⟩ := er
    have hFQ : a2fG xpos inv Q = Real.arctan Q := by
      simp [a2fG, hp', hi]
    rcases le_or_gt (1 / 2 ^ 130) Q with hQs | hQs
    · refine rel fr (er.trans ?_)
      rw [hFQ]
      have hg := Mathri.Atan.arctan_ge hQ0.le hQ1
      have k1 : (B + 1 / 2 ^ 52) * Q + 1 / 2 ^ 188 ≤ (B + 1 / 2 ^ 51) * Q := by
        linarith only [hQs]
      have k2 := mul_le_mul_of_nonneg_left hg (by linarith only [hB0] : (0 : ℝ) ≤ B + 1 / 2 ^ 51)
      have k3 := mul_le_mul_of_nonneg_right (by linarith only [hc] :
        3 / 2 * (B + 1 / 2 ^ 51) ≤ c) (Real.arctan_nonneg.2 hQ0.le)
      linarith only [k1, k2, k3]
    · -- below `2^-130`: within an ulp
      have hA1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0.le
      have hA0 := Real.arctan_nonneg.2 hQ0.le
      rw [hFQ] at er hF0 ⊢
      have k : (B + 1 / 2 ^ 52) * Q ≤ 1 / 2 * (1 / 2 ^ 130) := by
        have := mul_le_mul_of_nonneg_left hQs.le (by linarith only [hB0] :
          (0 : ℝ) ≤ B + 1 / 2 ^ 52)
        linarith only [this, hB]
      have hr : |val (a2fRN pe xpos inv q)| ≤ 1 / 2 ^ 129 := by
        have := abs_le.1 er; rw [abs_le]; constructor <;> linarith only [this, k, hA0, hA1, hQs]
      obtain ⟨f, e⟩ := small_close fr (F := Real.arctan Q) hr
      refine ⟨_, f, e.trans ?_, rfl⟩
      obtain ⟨ce, hce, hue, -⟩ := F32.ulp_spec (Real.arctan Q)
      have hu : (1 / 2 ^ 149 : ℝ) ≤ F32.ulp (Real.arctan Q) := by
        rw [hue, show (1 / 2 ^ 149 : ℝ) = 2 ^ (-149 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) hce
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp0
      have hU := mul_le_mul_of_nonneg_left hu (by linarith only [h1] : (0 : ℝ) ≤ 2 ^ p)
      have kB : B * Q ≤ 2 / 3 * c * (1 / 2 ^ 130) :=
        mul_le_mul (by linarith only [hc]) hQs.le hQ0.le (by linarith only [hc0])
      have kQ : 1 / 2 ^ 52 * Q ≤ 1 / 2 ^ 52 * (1 / 2 ^ 130) :=
        mul_le_mul_of_nonneg_left hQs.le (by norm_num)
      have ee : |val (a2fRN pe xpos inv q) - Real.arctan Q| ≤
          B * Q + 1 / 2 ^ 52 * Q + 1 / 2 ^ 188 := by linarith only [er]
      linarith only [ee, kB, kQ, hp, hU, h1]
  · obtain ⟨fr, er⟩ := hi_err h hMP hL0 hL hC hB0 hB fq hq0 hq1 hQ0.le hQ1 hqQ xpos inv hk
    refine rel fr (er.trans ?_)
    have hp3 := Real.pi_gt_three
    have hF : 3 / 4 ≤ a2fG xpos inv Q := by
      have hA0 := Real.arctan_nonneg.2 hQ0.le
      have hA1 : Real.arctan Q ≤ Real.pi / 4 := by
        rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hQ1
      cases hxv : xpos <;> cases hiv : inv <;>
        simp only [a2fG, Bool.false_eq_true, ite_true, ite_false]
      · linarith only [hA1, hp3]
      · linarith only [hA0, hp3]
      · exact absurd ⟨hxv, hiv⟩ hk
      · linarith only [hA1, hp3]
    have k := mul_le_mul_of_nonneg_left hF hc0
    linarith only [k, hc, hBd, hB0]

/-- **The general case** on finite `x ≠ 0`, `y ≠ 0`. -/
theorem genN_spec {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C c : ℝ} {p : ℤ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hε : 0 ≤ ε)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C) (hC0 : 0 ≤ C)
    (hc : 3 / 2 * (ε + C + L / 2 ^ 53 + 1 / 2 ^ 48) ≤ c) (hc4 : c ≤ 1 / 4)
    (hp0 : 0 ≤ p) (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p)
    {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hx0 : F32.val x ≠ 0) (hy0 : F32.val y ≠ 0) :
    ∃ z : Binary32, F32.Fin32 z ∧
      |F32.val z - a2fF (F32.val y) (F32.val x)| ≤ 2 ^ p * F32.ulp (a2fF (F32.val y) (F32.val x)) ∧
      genFN pe (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  set ax := wordOf x &&& 0x7fffffff#32 with hax
  set ay := wordOf y &&& 0x7fffffff#32 with hay
  set inv := decide (ax.toNat < ay.toNat) with hinv
  set xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat) with hxp
  obtain ⟨fX, vX⟩ := ofW_spec hx
  obtain ⟨fY, vY⟩ := ofW_spec hy
  have hwx : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have hwy : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 := F32.ax_toNat y
  have hfacts : Fin64 (ofW (if inv then ax else ay)) ∧ Fin64 (ofW (if inv then ay else ax)) ∧
      val (ofW (if inv then ax else ay)) = (if inv then |F32.val x| else |F32.val y|) ∧
      val (ofW (if inv then ay else ax)) = (if inv then |F32.val y| else |F32.val x|) ∧
      val (ofW (if inv then ax else ay)) ≤ val (ofW (if inv then ay else ax)) := by
    cases hi : inv
    · have hle : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        have : ¬ ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨fY, fX, vY, vX, by rw [vY, vX]; exact Mathri.Atan2.abs_mono32 hy hx hle⟩
    · have hle : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
        have : ax.toNat < ay.toNat := by simpa [hinv] using hi
        omega
      simp only [ite_true]
      exact ⟨fX, fY, vX, vY, by rw [vX, vY]; exact Mathri.Atan2.abs_mono32 hx hy hle⟩
  set a := ofW (if inv then ax else ay) with ha
  set b := ofW (if inv then ay else ax) with hb'
  obtain ⟨fA, fB, vA, vB, hAB⟩ := hfacts
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have hA0 : 0 < val a := by rw [vA]; split_ifs <;> assumption
  have hB0' : 0 < val b := lt_of_lt_of_le hA0 hAB
  have hxpos : xpos = true ↔ 0 < F32.val x := by
    rw [hxp, decide_eq_true_iff]; constructor
    · intro h; exact lt_of_le_of_ne (Mathri.Atan.sign_nonneg h) (Ne.symm hx0)
    · intro h; by_contra hc; have := Mathri.Atan.sign_nonpos hc; linarith only [this, h]
  have hG := a2fG_eq hx0 hy0 xpos inv hxpos
  rw [← vA, ← vB] at hG
  set Q := val a / val b with hQ
  have hQ0 : 0 < Q := div_pos hA0 hB0'
  have hQ1 : Q ≤ 1 := (div_le_one hB0').2 hAB
  have fq : Fin64 (a / b) := div_fin fA fB hB0'.ne' (by
    rw [abs_of_pos hQ0]; exact hQ1.trans (by norm_num))
  have vq : val (a / b) = Model.roundAt fmt Q := div_val fB fq
  have hqQ : |val (a / b) - Q| ≤ 1 / 9007199254740992 * Q + 1 / 2 ^ 200 := by
    have := weaken_η (show |val (a / b) - Q| ≤ u * |Q| + η by rw [vq]; exact roundAt_err Q)
    rwa [abs_of_pos hQ0] at this
  obtain ⟨hq0, hq1⟩ := rn_unit hQ0.le hQ1
  rw [← vq] at hq0 hq1
  set q := a / b with hqd
  have hF0 : 0 ≤ a2fF (F32.val y) (F32.val x) := (a2fF_bnd _ _).1
  -- the result before `abs`
  obtain ⟨z, zf, ze, hzd⟩ := quad_close h hMP hL0 hL hε hC hC0 hc hc4 hp0 hp fq hq0 hq1 hQ0 hQ1
    hqQ xpos inv
  rw [hG] at ze
  obtain ⟨f', e'⟩ := Mathri.Atan.Pn.abs_kerN zf hF0 ze
  refine ⟨_, f', e', ?_⟩
  rw [← word_abs, hzd]
  rfl

/-- **An FMA-free `atan2f` is within `2^p` ulp** in round-to-nearest. -/
theorem atan2fN_spec {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C c : ℝ} {p : ℤ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hε : 0 ≤ ε)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C) (hC0 : 0 ≤ C)
    (hc : 3 / 2 * (ε + C + L / 2 ^ 53 + 1 / 2 ^ 48) ≤ c) (hc4 : c ≤ 1 / 4)
    (hp0 : 0 ≤ p) (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p) :
    Atan2Spec32 (atan2fG (genFN pe)) p := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨z, zf, ze, hz⟩ := genN_spec h hMP hL0 hL hε hC hC0 hc hc4 hp0 hp hx hy hx0 hy0
  obtain ⟨f, e, hu⟩ := shell_close _ hy hx hy0 hx0 zf hz
  exact ⟨f, by rw [e, hu]; exact ze⟩

end Mathri.Atan2.NoFma
