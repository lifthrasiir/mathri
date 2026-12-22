/-
`mathri_tgammaf_p0` (`Mathri.Tgamma.tgP0Fn`) in every rounding mode: within an ulp
(`TgammaSpec32 _ 0`) with no axiom. On the kernel's path the binary64 within `2^-46·|Γ(x)|` of
`Γ(x)` (`Mathri.Tgamma.ker_spec`) is rounded on its words (`Mathri.F32.rndBF`): a finite binary32
at least as close as `RN`, so within an ulp. The other paths round like `Γ(x)`
(`Mathri.Tgamma.off_spec`).
-/
module

public import Mathri.Tgamma.F32.Core
public import Mathri.Tgamma.F32.Ends
public import Mathri.Tgamma.Spec
import Mathri.Tgamma.F32.Path
import Mathri.Tgamma.F32.Close
import Mathri.F32.RndB
import Mathri.F32.EFT
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32)

/-- The checks of one instance of `mathri_tgammaf_p0`. -/
structure TgP0OK (W : TgWords) (cs : List ℚ) (E ep : ℚ) (G : TMod) : Prop where
  poly : PolyOKe W cs E ep
  /-- The polynomial's relative error leaves the kernel within `2^-25`. -/
  small : ep ≤ 1 / 2 ^ 27
  tiny : TinyOK G
  ends : EndsOK cs E

/-- **Every finite non-pole input**: within an ulp, or an overflow past the largest finite
binary32, in any mode. -/
theorem tgP0F_close {W : TgWords} {cs : List ℚ} {E ep : ℚ} {G : TMod} (h : TgP0OK W cs E ep G)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    (|Real.Gamma (F32.val x)| ≤ F32.maxR →
      F32.Fin32 (tgP0F m W x) ∧
        |F32.val (tgP0F m W x) - Real.Gamma (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (Real.Gamma (F32.val x))) ∧
    (F32.maxR < |Real.Gamma (F32.val x)| → Ovf (Real.Gamma (F32.val x)) (tgP0F m W x)) := by
  unfold tgP0F
  dsimp only
  rw [endsF_reg hx hreg]
  have hw := F32.bits32_lt x
  cases hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_right (by simp)]
    have hc := core_other m W _ (fun h' => by rw [(onKer_iff _).2 h'] at hk; exact Bool.noConfusion hk)
    rw [← hc]
    exact isRound_close m (off_spec m W h.poly h.ends hx hreg hk)
  · rw [ite_eq_left rfl]
    have hc := core_ker m W _ ((onKer_iff _).1 hk)
    rw [← hc]
    have hep : (ep : ℝ) ≤ 1 / 2 ^ 27 := by
      have h0 := (Rat.cast_le (K := ℝ)).2 h.small; push_cast at h0; exact h0
    obtain ⟨-, yf, ye, ydom⟩ := ker_spec_gen m W h.poly (by linarith only [hep]) h.tiny h.ends hx hreg hk
    set y := coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    set F := Real.Gamma (F32.val x)
    have hb1 : kerBe ep (F32.val x) ≤ 1 / 2 ^ 25 := by
      have hep0 : (11 / 2 ^ 53 : ℝ) ≤ ep := by
        have h0 := (Rat.cast_le (K := ℝ)).2 h.poly.ep_ge; push_cast at h0; exact h0
      unfold kerBe kerB
      split_ifs <;> linarith only [hep, hep0]
    have hyF : |val y - F| ≤ 2 ^ (-25 : ℤ) * |F| := by
      have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
      rw [e]
      have : kerBe ep (F32.val x) * |F| ≤ 1 / 2 ^ 25 * |F| :=
        mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
      linarith only [ye, this]
    have hmaxR : (2 : ℝ) ^ 128 - 2 ^ 105 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hmax : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
      have := abs_sub_abs_le_abs_sub (val y) F
      have h3 : (2 : ℝ) ^ (-25 : ℤ) * |F| ≤ 2 ^ 104 := by
        have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [e]
        have := mul_le_mul_of_nonneg_left ydom (show (0 : ℝ) ≤ 1 / 2 ^ 25 by norm_num)
        have h4 : (1 : ℝ) / 2 ^ 25 * (2 ^ 128 - 2 ^ 105) ≤ 2 ^ 104 := by norm_num
        linarith only [this, h4]
      rw [F32.posMax_eq]
      have : (2 : ℝ) ^ 128 - 2 ^ 105 + 2 ^ 104 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith only [this, ydom, h3, hyF, ‹|val y| - |F| ≤ |val y - F|›]
    obtain ⟨rf, rv⟩ := F32.rndBF_spec m yf hmax
    refine ⟨fun _ => ⟨rf, ?_⟩, fun h' => absurd h' (not_lt.2 (ydom.trans hmaxR.le))⟩
    rw [zpow_zero, one_mul]
    exact F32.faithful_of_le rv (hyF.trans (F32.half_ulp_rel F))

/-- **The ends**: NaN, `±0`, `±∞` and the negative integers. -/
theorem tgP0F_ends (m : Mode) (W : TgWords) : TgammaEnds32 (tgP0F m W) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · exact endsF_nan hx _
  · exact endsF_zero.1 _
  · exact endsF_zero.2.1 _
  · exact endsF_zero.2.2.1 _
  · exact endsF_zero.2.2.2 _
  · exact endsF_pole hx hn hv _

/-- **`mathri_tgammaf_p0` in every mode.** -/
theorem tgP0Fn_spec {W : TgWords} {cs : List ℚ} {E ep : ℚ} {G : TMod} (h : TgP0OK W cs E ep G)
    (name : String) (m : Mode) : TgammaSpec32 ((tgP0Fn W name).runM m) 0 := by
  rw [show (tgP0Fn W name).runM m = tgP0F m W from funext (tgP0Fn_runM m W name)]
  exact ⟨fun x hx hreg => tgP0F_close h m hx hreg, tgP0F_ends m W⟩

end Mathri.Tgamma
