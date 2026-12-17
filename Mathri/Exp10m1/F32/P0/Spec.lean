/-
`mathri_exp10m1f_p0` (`Mathri.Exp10m1.x1P0Fn`) in every rounding mode: faithful (`Exp10m1Spec32 _ 0`)
with no axiom. The kernel (`x1Ker_spec`, within `2^-49` relatively) is rounded on its words
(`Mathri.F32.rndBF`): a finite binary32 at least as close as `RN`, so within an ulp. Below `-8` the
result is `-1`, within `10^-8 < 2^-24` of `10^x - 1`; from `0x1.344136p5` on it is `+∞`.
-/
module

public import Mathri.Exp10m1.F32.Kernel
public import Mathri.Exp10m1.F32.Range
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.F32.CR.Shell
import Mathri.F32.RndB
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.Exp2.F32.Spec

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-- The checks of one instance of `mathri_exp10m1f_p0`. -/
structure X1P0OK (W : X1Words) (nLH : ℕ) (cS : List ℚ) (n : ℕ) (il : ℚ) (L : List (BitVec 64))
    (cQ : List ℚ) : Prop where
  small : X1SmallInst W nLH cS
  red : X1RedInst W n il
  tab : X1TabInst W L cQ
  zeros : ∀ m : Mode, x1P0F m W (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    x1P0F m W (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

private theorem xhi_spec' : F32.Fin32 (ExecFloat.Binary.ofNatBits wXHI : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXHI : Binary32) = 10100891 / 262144 := by
  have := Mathri.F32.of_decodes (w := wXHI) (q := 10100891 / 262144) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem xlo_spec' : F32.Fin32 (ExecFloat.Binary.ofNatBits wXLO : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wXLO : Binary32) = -8 := by
  have := Mathri.F32.of_decodes (w := wXLO) (q := -8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem mone_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat : Binary32) = -1 := by
  have := Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  have e : (0xbf800000#32).toNat = 0xbf800000 := rfl
  rw [e]
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **Every finite input below the overflow threshold**: within an ulp, in any mode. -/
theorem x1P0F_close {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} (h : X1P0OK W nLH cS n0 il L cQ) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlt : e10m1 (F32.val x) < 2 ^ 128) :
    F32.Fin32 (x1P0F m W x) ∧
      |F32.val (x1P0F m W x) - e10m1 (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (e10m1 (F32.val x)) := by
  rw [zpow_zero, one_mul]
  by_cases h0 : F32.val x = 0
  · rcases zero_cases hx h0 with rfl | rfl
    · rw [(h.zeros m).1, h0]
      refine ⟨hx, ?_⟩
      unfold e10m1; rw [Real.rpow_zero, sub_self, sub_zero, abs_zero]; exact le_trans (by positivity) (F32.ulp_ge _)
    · rw [(h.zeros m).2, h0]
      refine ⟨hx, ?_⟩
      unfold e10m1; rw [Real.rpow_zero, sub_self, sub_zero, abs_zero]; exact le_trans (by positivity) (F32.ulp_ge _)
  have hfin := Mathri.Exp2.e2_finlt hx
  obtain ⟨hHf, hHv⟩ := xhi_spec'
  obtain ⟨hLf, hLv⟩ := xlo_spec'
  have hb : F32.val x < 10100891 / 262144 := by
    by_contra hc
    have := x1_above (x := x) (not_lt.1 hc)
    unfold e10m1 at hlt; linarith only [hlt, this]
  unfold x1P0F
  dsimp only
  rw [ite_eq_left hfin, ite_eq_left ((F32.lt_iff hx hHf).2 (by rw [hHv]; exact hb))]
  unfold e10m1
  by_cases h2 : F32.val x < -8
  · rw [ite_eq_left ((F32.lt_iff hx hLf).2 (by rw [hLv]; exact h2))]
    obtain ⟨mf, mv⟩ := mone_spec
    refine ⟨mf, ?_⟩
    obtain ⟨hneg, h1, h3⟩ := x1_below8 h2
    rw [mv]
    have hu := F32.ulp_ge ((10 : ℝ) ^ F32.val x - 1)
    have hd : |(-1 : ℝ) - ((10 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 25 := by
      rw [abs_le]; constructor <;> [skip; skip] <;>
        · rw [abs_of_neg hneg] at h1 h3; linarith only [h1, h3]
    have hq : (1 : ℝ) / 2 ^ 25 ≤ 2 ^ (-24 : ℤ) * |(10 : ℝ) ^ F32.val x - 1| := by
      have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e]
      have : (1 : ℝ) / 2 ^ 24 * (1 - 1 / 2 ^ 25) ≤ 1 / 2 ^ 24 * |(10 : ℝ) ^ F32.val x - 1| :=
        mul_le_mul_of_nonneg_left h1.le (by norm_num)
      have : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 ^ 24 * (1 - 1 / 2 ^ 25) := by norm_num
      linarith
    exact hd.trans (hq.trans hu)
  · rw [ite_eq_right (fun h' => h2 (by have := (F32.lt_iff hx hLf).1 h'; rwa [hLv] at this))]
    obtain ⟨hyf, hyF⟩ := x1Ker_spec m h.small h.red h.tab hx h0 (not_lt.1 h2) (by linarith only [hb])
    set F := (10 : ℝ) ^ F32.val x - 1
    set y := x1KerM m W x
    have hB1 : x1B (F32.val x) ≤ 1 / 2 ^ 49 := by unfold x1B; split_ifs <;> norm_num
    have hyF' : |val y - F| ≤ 2 ^ (-25 : ℤ) * |F| := by
      have := mul_le_mul_of_nonneg_right hB1 (abs_nonneg F)
      have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
      rw [e]
      have : 1 / 2 ^ 49 * |F| ≤ 1 / 2 ^ 25 * |F| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith
    have hF := x1_below hx hb
    have hF1 : -1 < F := by
      have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (F32.val x); linarith only [this]
    have hmax : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
      rw [F32.posMax_eq]
      have hFa : |F| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
        rw [abs_le]; constructor <;> linarith only [hF1, hF]
      have := abs_sub_abs_le_abs_sub (val y) F
      have h3 : 1 / 2 ^ 49 * |F| ≤ 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) :=
        mul_le_mul_of_nonneg_left hFa (by norm_num)
      have : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) + 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) ≤
          16777215 * 2 ^ (104 : ℤ) := by norm_num
      have := mul_le_mul_of_nonneg_right hB1 (abs_nonneg F)
      linarith
    obtain ⟨rf, rv⟩ := F32.rndBF_spec m hyf hmax
    exact ⟨rf, F32.faithful_of_le rv (hyF'.trans (F32.half_ulp_rel F))⟩

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `-1`. -/
theorem x1P0F_special (m : Mode) (W : X1Words) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (x1P0F m W x) = true) ∧
    x1P0F m W inf32 = inf32 ∧ x1P0F m W ninf32 = mone32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold x1P0F
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold x1P0F inf32; simp +decide only [ite_true, ite_false]
  · unfold x1P0F ninf32 mone32; simp +decide only [ite_true, ite_false]

/-- **`mathri_exp10m1f_p0` in every mode.** -/
theorem x1P0Fn_spec {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} (h : X1P0OK W nLH cS n0 il L cQ) (name : String)
    (m : Mode) : Exp10m1Spec32 ((x1P0Fn W name).runM m) 0 := by
  rw [show (x1P0Fn W name).runM m = x1P0F m W from funext (x1P0Fn_runM m W name)]
  obtain ⟨s1, s2, s3⟩ := x1P0F_special m W
  refine ⟨fun x hx hlt => x1P0F_close h m hx hlt, fun x hx hge => ?_, s1, s2, s3, fun x hx h0 => ?_⟩
  · have hfin := Mathri.Exp2.e2_finlt hx
    obtain ⟨hHf, hHv⟩ := xhi_spec'
    have hb : ¬ F32.val x < 10100891 / 262144 := by
      intro hb
      have := x1_below hx hb
      unfold e10m1 at hge
      have : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) < 2 ^ 128 := by norm_num
      linarith
    unfold x1P0F
    dsimp only
    rw [ite_eq_left hfin, ite_eq_right (fun h' => hb (by
      have := (F32.lt_iff hx hHf).1 h'; rwa [hHv] at this))]
    rfl
  · rcases zero_cases hx h0 with rfl | rfl
    · exact (h.zeros m).1
    · exact (h.zeros m).2

/-- Round to nearest: the plain promise. -/
theorem x1P0Fn_spec_rn {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} (h : X1P0OK W nLH cS n0 il L cQ) (name : String) :
    Exp10m1Spec32 (x1P0Fn W name).run 0 := by
  have := x1P0Fn_spec h name .nearest
  rwa [show (x1P0Fn W name).runM .nearest = (x1P0Fn W name).run from
    funext (Mathri.IR.Fn1.runM_nearest _)] at this

end Mathri.Exp10m1
