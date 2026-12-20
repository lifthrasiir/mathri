/-
`mathri_erff_p0` (`Mathri.Erf.erfP0Fn`) in every rounding mode: faithful (`ErfSpec32 _ 0`) with
no axiom. The signed kernel (`Mathri.Erf.sgn_spec`, within `2^-50` relatively) is rounded on its
words (`Mathri.F32.rndBF`): a finite binary32 at least as close as `RN`, so within an ulp. From
`0x1.f64p1` on the result is `±1`, within `2^-25` of `erf x` (`Mathri.Erf.erf_big32`).
-/
module

public import Mathri.Erf.F32.CR.Spec
import Mathri.F32.RndB
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.F32 (inf32 ninf32)
open Mathri.Erf.F32.Data (words)

set_option exponentiation.threshold 2000

/-- `±0` give `±0` in every mode, the checks of `mathri_erff_p0` beside the kernel's. -/
def ErfP0OK : Prop :=
  ∀ m : Mode, erfP0F m words (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    erfP0F m words (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

/-- The zeros of a finite binary32. -/
private theorem zero_cases' {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- **Every finite input**: within an ulp, in any mode. -/
theorem erfP0F_close (h : ErfP0OK) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (erfP0F m words x) ∧
      |F32.val (erfP0F m words x) - erf (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (erf (F32.val x)) := by
  rw [zpow_zero, one_mul]
  by_cases h0 : F32.val x = 0
  · rcases zero_cases' hx h0 with rfl | rfl
    · rw [(h m).1, h0]
      refine ⟨hx, ?_⟩
      rw [erf_zero, sub_zero, abs_zero]; exact le_trans (by positivity) (F32.ulp_ge _)
    · rw [(h m).2, h0]
      refine ⟨hx, ?_⟩
      rw [erf_zero, sub_zero, abs_zero]; exact le_trans (by positivity) (F32.ulp_ge _)
  have hw := F32.bits32_lt x
  unfold erfP0F
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig % 2 ^ 32
  · rw [ite_eq_left hb]
    obtain ⟨yf, ye, -⟩ := sgn_spec m hx h0 (by unfold wBig at hb ⊢; omega)
    set y := erfSgnM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    set F := erf (F32.val x)
    have hF1 : |F| < 1 := by
      rw [abs_lt]; constructor
      · have := erf_lt_one (-F32.val x); rw [erf_neg] at this; linarith
      · exact erf_lt_one _
    have hyF : |val y - F| ≤ 2 ^ (-25 : ℤ) * |F| := by
      have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
      rw [e]
      have : (erfB : ℝ) * |F| ≤ 1 / 2 ^ 25 * |F| :=
        mul_le_mul_of_nonneg_right (by unfold erfB; push_cast; norm_num) (abs_nonneg _)
      linarith
    have hmax : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
      rw [F32.posMax_eq]
      have := abs_sub_abs_le_abs_sub (val y) F
      have h3 : (2 : ℝ) ^ (-25 : ℤ) * |F| ≤ 1 := by
        have : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 := by norm_num
        nlinarith [abs_nonneg F]
      have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith
    obtain ⟨rf, rv⟩ := F32.rndBF_spec m yf hmax
    exact ⟨rf, F32.faithful_of_le rv (hyF.trans (F32.half_ulp_rel F))⟩
  · rw [ite_eq_right hb, show (0x80000000#32).toNat = 0x80000000 from rfl]
    have hbig : 2009 / 512 ≤ |F32.val x| := by
      have hc := F32.word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
      have hv : F32.wordAbs32 wBig = 2009 / 512 := by unfold F32.wordAbs32 wBig; norm_num
      rw [hv] at hc
      unfold wBig at hb hc
      rcases Nat.lt_or_ge 0x407b2000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨b1, b2⟩ := erf_big32 hbig
    have hu : (1 : ℝ) / 2 ^ 25 ≤ F32.ulp (erf (F32.val x)) := by
      have := F32.ulp_ge (erf (F32.val x))
      have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e] at this
      have : (1 : ℝ) / 2 ^ 24 * (1 - 1 / 2 ^ 25) ≤ 1 / 2 ^ 24 * |erf (F32.val x)| := by
        rw [← erf_abs]; exact mul_le_mul_of_nonneg_left b1.le (by norm_num)
      have : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 ^ 24 * (1 - 1 / 2 ^ 25) := by norm_num
      linarith
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ite_eq_left hs]
      obtain ⟨o1, ov⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl]
      refine ⟨o1, ?_⟩
      rw [ov]
      have hxp : 0 < F32.val x := by
        rcases (F32.val_word_sign x hx).1 hs |>.eq_or_lt with h' | h'
        · exact absurd h'.symm h0
        · exact h'
      rw [abs_of_pos hxp] at b1 b2
      rw [abs_of_pos (by push_cast; linarith)]; push_cast; linarith
    · rw [ite_eq_right hs]
      obtain ⟨o1, ov⟩ := Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      rw [show (0xbf800000#32).toNat = 0xbf800000 from rfl]
      refine ⟨o1, ?_⟩
      rw [ov]
      have hxn : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hx).2.1 (by omega)) h0
      rw [abs_of_neg hxn] at b1 b2
      rw [erf_neg] at b1 b2
      rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith

/-- The non-finite inputs: NaN to NaN, `+∞` to `1`, `-∞` to `-1`. -/
theorem erfP0F_special (m : Mode) (W : ErfWords) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfP0F m W x) = true) ∧
    erfP0F m W inf32 = one32 ∧ erfP0F m W ninf32 = mone32 := by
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
    unfold erfP0F
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfP0F inf32 one32; simp +decide only [ite_true, ite_false]
  · unfold erfP0F ninf32 mone32; simp +decide only [ite_true, ite_false]

/-- **`mathri_erff_p0` in every mode.** -/
theorem erfP0Fn_spec (h : ErfP0OK) (name : String) (m : Mode) :
    ErfSpec32 ((erfP0Fn words name).runM m) 0 := by
  rw [show (erfP0Fn words name).runM m = erfP0F m words from funext (erfP0Fn_runM m words name)]
  obtain ⟨s1, s2, s3⟩ := erfP0F_special m words
  refine ⟨fun x hx => erfP0F_close h m hx, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases' hx h0 with rfl | rfl
  · exact (h m).1
  · exact (h m).2

/-- Round to nearest: the plain promise. -/
theorem erfP0Fn_spec_rn (h : ErfP0OK) (name : String) : ErfSpec32 (erfP0Fn words name).run 0 := by
  have := erfP0Fn_spec h name .nearest
  rwa [show (erfP0Fn words name).runM .nearest = (erfP0Fn words name).run from
    funext (Mathri.IR.Fn1.runM_nearest _)] at this

end Mathri.Erf
