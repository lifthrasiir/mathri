/-
The shell of the binary32 `log2p1` programs (`Mathri.Log2p1.lpShell`): the special inputs for any
arms and last rounding (`lpShell_ends`), and on a finite nonzero `x > -1` the last rounding of the
small or the main arm (`lpShell_dom`). With the kernel's bound, the arm is within
`(eK·(1 + 2^-9) + 1.25·2^-52)·|log2 (1 + x)|` or `4·2^-52·|log2 (1 + x)|` of `log2 (1 + x)`
(`lpArm_err`).
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F32.Word
import Mathri.Log2p1.F32.Arm
import Mathri.Log2p1.F32.Small
import Mathri.F32.Sign
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf bits32_lt val_word_sign fin_iff_word word_cmp32 wordAbs32 ax_toNat)

set_option exponentiation.threshold 2000

private theorem wordAbs_one' : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num

/-- `|x| = 1` exactly at the word `0x3f800000` without the sign, and `|x| > 1` above it. -/
private theorem word_one {x : Binary32} (hx : F32.Fin32 x) :
    (1 < |F32.val x| → 0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) ∧
      (|F32.val x| = 1 → ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) := by
  obtain ⟨hc1, hc2, hc3⟩ := word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [wordAbs_one'] at hc1 hc2 hc3
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h2 | h2
    · linarith [hc1 h2]
    · linarith [hc2 h2]
  · intro h
    by_contra h'
    rcases Nat.lt_or_gt_of_ne h' with h2 | h2
    · linarith [hc1 h2]
    · linarith [hc3 h2]

/-- **The special inputs**, for any arms and last rounding. -/
theorem lpShell_ends (fin : BitVec 32 → Binary64 → Binary32) (ys ym : BitVec 32 → Binary32 → Binary64) :
    Log2p1SpecEnds32 (lpShell fin ys ym) := by
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ha : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [ax_toNat, hz]; rfl
    unfold lpShell; simp only [ha, ite_true]
  · intro x hx h1
    have hw := bits32_lt x
    obtain ⟨hs0, -, -⟩ := val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [hs0 h]
    have hm := (word_one hx).2 (by rw [h1]; norm_num)
    have hb : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; simp only [BitVec.toNat_ofNat]; omega
    have hd : lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
      rw [Bool.eq_false_iff]; intro h; have := ((lpDom_iff x).1 h).2; linarith only [h1, this]
    unfold lpShell
    simp only [hb]
    simp +decide only [ite_true, ite_false]
  · intro x hx h1
    have hw := bits32_lt x
    obtain ⟨hs0, -, -⟩ := val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [hs0 h]
    have hm := (word_one hx).1 (by rw [abs_of_neg (by linarith only [h1])]; linarith only [h1])
    have ha : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
      intro h; have := congrArg BitVec.toNat h; rw [ax_toNat] at this; simp at this; omega
    have hd : lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
      rw [Bool.eq_false_iff]; intro h; have := ((lpDom_iff x).1 h).2; linarith only [h1, this]
    have hb1 : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hb2 : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this; simp only [BitVec.toNat_ofNat] at this; omega
    unfold lpShell
    simp only [ha, hd, hb1, hb2, ite_false, Bool.false_eq_true]
    decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := bits32_lt x
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((fin_iff_word x).2 h)
    have ha : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
      intro h; have := congrArg BitVec.toNat h; rw [ax_toNat] at this; simp at this; omega
    have hd : lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hnf ((lpDom_iff x).1 h).1
    unfold lpShell
    simp only [ha, hd, hne x hx 0xbf800000#32 (by decide), hne x hx 0x7f800000#32 (by decide),
      ite_false, Bool.false_eq_true]
    decide
  · unfold lpShell F32.inf32 lpDom; simp +decide only [ite_true, ite_false]
  · unfold lpShell F32.ninf32 lpDom; simp +decide only [ite_false]

/-- **On a finite nonzero `x > -1`**: the last rounding of the small arm below `2^-13`, of the main
arm from there. -/
theorem lpShell_dom (fin : BitVec 32 → Binary64 → Binary32) (ys ym : BitVec 32 → Binary32 → Binary64)
    {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    lpShell fin ys ym x = fin (wordOf x)
      (if |F32.val x| < 1 / 2 ^ 13 then ys (wordOf x) x else ym (wordOf x) x) := by
  obtain ⟨-, -, -, h4⟩ := val_word_sign x hx
  have ha : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro h; have := congrArg BitVec.toNat h; rw [ax_toNat] at this; simp at this
    exact h0 (h4 this)
  have hd : lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true := (lpDom_iff x).2 ⟨hx, hl⟩
  have hs := lpSmall_eq hx
  unfold lpShell
  simp only [ha, ite_false]
  simp only [hd, ite_true]
  by_cases h : |F32.val x| < 1 / 2 ^ 13
  · have : lpSmall (wordOf x) = true := by rw [hs]; simpa using h
    simp only [h, this, ite_true]
  · have : lpSmall (wordOf x) = false := by rw [hs]; simpa using h
    simp only [h, this, ite_false, Bool.false_eq_true]

/-- **The arms**: on a finite nonzero `x > -1`, around a kernel within `eK·|log2 y| + 16η` of
`log2 y` on every finite `y > 0`, the arm is within `(eK·(1 + 2^-9) + 1.25·2^-52)·|log2 (1 + x)|`
of `log2 (1 + x)` from `2^-13`, and `4·2^-52·|log2 (1 + x)|` below. -/
theorem lpArm_err (m : Mode) {kerF : Binary32 → Binary64} {eK : ℝ} (heK : 0 ≤ eK)
    (heK1 : eK ≤ 1 / 2 ^ 20)
    (hK : ∀ y : Binary32, F32.Fin32 y → 0 < F32.val y → Fin64 (kerF y) ∧
      |val (kerF y) - Real.logb 2 (F32.val y)| ≤ eK * |Real.logb 2 (F32.val y)| + 16 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    Fin64 (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
      else lpMainM m kerF lpW (wordOf x) x) ∧
    |val (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
      else lpMainM m kerF lpW (wordOf x) x) - log2p1R (F32.val x)| ≤
      max (4 / 2 ^ 52) (eK * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) * |log2p1R (F32.val x)| := by
  have hA := abs_nonneg (log2p1R (F32.val x))
  split_ifs with hs
  · obtain ⟨f, e⟩ := lpSmall_err m hx h0 hs
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)⟩
  · obtain ⟨f, e⟩ := lpMain_err m heK heK1 hx hl (not_lt.1 hs) (fun fh h0 => hK _ fh h0)
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)⟩

end Mathri.Log2p1
