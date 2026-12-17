/-
The binary32 `mathri_log10p1f_p0` is faithful in every rounding mode (`l1P0Fn_spec`): the kernel
`±K` lies within `3·2^-50·|F|` of `F = log10(1 + x)` on every finite `x > -1`, `x ≠ 0`
(`l1Ker_spec`, without the axiom), and the last rounding `Mathri.F32.rndBF` gives a binary32 at
least as close as `RN` in any mode; the ends are those of `log10p1f`. The exact cases
`x = 10^k - 1` take the kernel path too: their result is faithful, not exact.
-/
module

public import Mathri.Log10p1.F32.CR.Spec
public import Mathri.F32.LastRnd
import Mathri.Asinh.F32.CR.CellPoly.AsinhSpec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F64.Mode
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

/-- `rndBF` in any mode is as close as `RN`. -/
theorem rndBF_near (m : Mode) : F32.NearLast (F32.rndBF m) := fun _ hy hr => F32.rndBF_spec m hy hr

/-- **log10p1, faithful**, every finite `x > -1`, `x ≠ 0`. -/
theorem l1P0F_faithful (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    F32.Fin32 (l1P0F m W x) ∧
      |F32.val (l1P0F m W x) - l10p1 (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (l10p1 (F32.val x)) := by
  unfold l1P0F
  dsimp only
  have hb : (F32.wordOf x).toNat < (0xbf800000#32).toNat := by
    rw [F32.wordOf_toNat]; exact word_lt_m1 hx h1
  rw [ite_eq_left hb, ite_eq_left (ax_mid hx h0), zpow_zero, one_mul]
  obtain ⟨kf, ke⟩ := l1Ker_spec m hF hP hx h1 h0
  have hsg := sgnW_lt hx h0
  have hFb := l10p1_le hx h1
  set K := l1KerM m W (F32.wordOf x) (sgnW (F32.wordOf x)) with hK
  have hK' : l1Ker m W (F32.wordOf x) = K := rfl
  rw [hK'] at kf ke
  have e := l1_sign h1 _ hsg
  set F := l10p1 (F32.val x)
  -- `±K` against `F`
  have hpm : F64.Fin64 (if (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat then -K else K) ∧
      |F64.val (if (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat then -K else K) - F| ≤
        Mathri.TMD.asinhfCellB |F| := by
    by_cases hn : (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat
    · rw [ite_eq_left hn] at e
      rw [ite_eq_left hn]
      refine ⟨neg_fin kf, ?_⟩
      have e2 : -F64.val K - F = -(F64.val K - |F|) := by nth_rewrite 1 [← e]; ring
      rw [val_neg kf, e2, abs_neg]
      exact ke
    · rw [ite_eq_right hn] at e
      rw [ite_eq_right hn]
      have e2 : F64.val K - F = F64.val K - |F| := by nth_rewrite 1 [← e]; ring
      exact ⟨kf, by rw [e2]; exact ke⟩
  obtain ⟨pf, pe⟩ := hpm
  refine (rndBF_near m).faithful pf ?_ ?_
  · have h3 : Mathri.TMD.asinhfCellB |F| ≤ 3 / 2 ^ 50 * 2 ^ 127 := by
      unfold Mathri.TMD.asinhfCellB; exact mul_le_mul_of_nonneg_left hFb (by norm_num)
    have t := abs_sub_abs_le_abs_sub
      (F64.val (if (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat then -K else K)) F
    have h4 : (2 : ℝ) ^ 127 + 3 / 2 ^ 50 * 2 ^ 127 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [t, pe, h3, hFb, h4]
  · unfold Mathri.TMD.asinhfCellB at pe
    have := abs_nonneg F
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    nlinarith only [pe, this]

private theorem l1P0F_m1 (m : Mode) (W : CPWords) :
    l1P0F m W (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 := by
  unfold l1P0F
  simp +decide only [F32.ninf32, ite_false, ite_true]
  cases m <;> decide

private theorem l1P0F_inf (m : Mode) (W : CPWords) :
    l1P0F m W inf32 = inf32 := by
  unfold l1P0F
  simp +decide only [F32.inf32, ite_false, ite_true]
  cases m <;> decide

/-- `±0`. -/
private theorem l1P0F_zero (m : Mode) (W : CPWords) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : l1P0F m W x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold l1P0F
    simp +decide only [ite_true, ite_false]
    cases m <;> decide

/-- Off the domain, `+∞` aside: a NaN. -/
private theorem l1P0F_nan (m : Mode) (W : CPWords) {x : Binary32}
    (hd : ¬ (F32.Fin32 x ∧ -1 ≤ F32.val x)) (hi : x ≠ inf32) :
    ExecFloat.Binary.isNaN (l1P0F m W x) = true := by
  have hw := F32.bits32_lt x
  have hxw : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  unfold l1P0F
  dsimp only
  have e1 : (0xbf800000#32).toNat = 0xbf800000 := rfl
  have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  rw [F32.wordOf_toNat, e1]
  by_cases hb : ExecFloat.Binary.toNatBits x < 0xbf800000
  · rw [ite_eq_left hb]
    -- `x` is a NaN of positive sign: a finite `x` would be in the domain, `+∞` is left out
    have hax : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x7f800000 with h' | h'
      · have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
        apply hd
        refine ⟨hf, ?_⟩
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hs | hs
        · have := (F32.val_word_sign x hf).1 hs; linarith only [this]
        · have hc1 := cp_cmpW hf (c := 0x3f800000) (by norm_num)
          rw [w1] at hc1
          have := hc1.1 (by omega)
          have hn := (F32.val_word_sign x hf).2.1 hs
          rw [abs_of_nonpos hn] at this; linarith only [this]
      · apply hi
        have : ExecFloat.Binary.toNatBits x = 0x7f800000 := by omega
        rw [hxw, this]; rfl
    have hnan := F32.nan_of_word hax
    have hne : ¬ (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) &&& 0x7fffffff#32) - 1#32).toNat <
        (0x7f7fffff#32).toNat := by
      rw [e2, BitVec.toNat_sub]
      have : (1#32).toNat = 1 := rfl
      rw [this]
      have ha := F32.ax_toNat x
      simp only [F32.wordOf] at ha
      rw [ha]
      omega
    rw [ite_eq_right hne]
    exact cp_add_nan hnan m
  · rw [ite_eq_right hb]
    have hne : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 := by
      intro he
      have : ExecFloat.Binary.toNatBits x = 0xbf800000 := by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this; exact this
      apply hd
      rw [hxw, this]
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    rw [ite_eq_right hne]
    decide

/-- The ends of `mathri_log10p1f_p0`. -/
theorem l1P0F_ends (m : Mode) (W : CPWords) : Log10p1Ends32 (l1P0F m W) :=
  ⟨l1P0F_m1 m W, fun _ hd hi => l1P0F_nan m W hd hi, l1P0F_inf m W,
    fun _ hx h0 => l1P0F_zero m W hx h0⟩

/-- **`mathri_log10p1f_p0` is faithful in every mode.** -/
theorem l1P0Fn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hw : cpWordsOK W c2 c3 c4 c5 c6 c7 = true) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) (name : String)
    (m : Mode) : Log10p1Spec32 ((l1P0Fn W name).runM m) 0 := by
  rw [show (l1P0Fn W name).runM m = l1P0F m W from funext (l1P0Fn_runM m W name)]
  refine ⟨fun x hx h1 => ?_, l1P0F_ends m W⟩
  by_cases h0 : F32.val x = 0
  · rw [l1P0F_zero m W hx h0, h0]
    unfold l10p1
    rw [add_zero, Real.logb_one, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge _))⟩
  · exact l1P0F_faithful m (cpWordsOK_spec hw) hP hx h1 h0

end Mathri.Log10p1
