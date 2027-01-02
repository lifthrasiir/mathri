/-
What the programs of the caller's mode of `sechf`, `cschf` and `cothf` (`Mathri.TryIn`) share: that a program whose ends are right or NaN, with the program
of round-to-nearest behind it, keeps the promise (`sech_orElse`, `pole_orElse`), and the ranges where the
ends are words in every case: past the overflow threshold and below the smallest binary32.
-/
module

public import Mathri.Special.F32.CutWords
public import Mathri.Special.Sech.F32.IN.Spec
import Mathri.F32.CellWords
import Mathri.F32.InMin
import Mathri.F32.Outer
import Mathri.F32.Decode
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Sech.Try

open Mathri.IR Mathri.FastM Mathri.F32 Mathri.Special.Sech FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## In front of the program of round-to-nearest -/

private theorem not_fin_of_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) : ¬Fin32 x := fun f =>
  Bool.false_ne_true ((not_nan_of_fin f).symm.trans h)

theorem sech_orElse {f g : Binary32 → Binary32 × Binary32} (hf : SechSpec32In f)
    (hg : ∀ x, NaNOr (fun _ => True) sechR x (g x)) :
    SechSpec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x : Binary32, ¬Fin32 x →
      (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := fun x c => by
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact absurd s.1 c
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key _ (by unfold Fin32; decide +kernel)]; exact h2
  · dsimp only
    rw [key _ (by unfold Fin32; decide +kernel)]; exact h3
  · dsimp only
    rw [key x (not_fin_of_nan hx)]; exact h4 x hx

theorem pole_orElse {F : ℝ → ℝ} {e e' : Binary32} {f g : Binary32 → Binary32 × Binary32}
    (hf : PoleSpec32In F e e' f) (hg : ∀ x, NaNOr (fun v => v ≠ 0) F x (g x)) :
    PoleSpec32In F e e' (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x : Binary32, ¬(Fin32 x ∧ val x ≠ 0) →
      (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := fun x c => by
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact absurd ⟨s.1, s.2.1⟩ c
  have z : ∀ w : Binary32, val w = 0 → ¬(Fin32 w ∧ val w ≠ 0) := fun w h c => c.2 h
  have nf : ∀ w : Binary32, ¬Fin32 w → ¬(Fin32 w ∧ val w ≠ 0) := fun w h c => h c.1
  have z1 : val zero32 = 0 := by
    have := (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    push_cast at this
    exact this
  have z2 : val nzero32 = 0 := by
    have := (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2
    push_cast at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx h0
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key _ (z _ z1)]; exact h2
  · dsimp only
    rw [key _ (z _ z2)]; exact h3
  · dsimp only
    rw [key _ (nf _ (by unfold Fin32; decide +kernel))]; exact h4
  · dsimp only
    rw [key _ (nf _ (by unfold Fin32; decide +kernel))]; exact h5
  · dsimp only
    rw [key x (nf _ (not_fin_of_nan hx))]; exact h6 x hx

/-! ## The ranges of words -/

private theorem abs_pos_word {x : Binary32} (hx : Fin32 x) (h : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    val x ≠ 0 := fun h0 => by
  have := F32.word_zero hx h0
  omega

/-- `sech x` from the word `wMin` on: `[0, 2^-149]`. -/
theorem sech_huge {x : Binary32} (hx : Fin32 x) (h : 0x42cff1b5 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    EnclX (fw 0#32) (fw 1#32) (sechR (val x)) := by
  have hs := (wMin_spec hx).2 h
  have hc := hs.trans (Real.sinh_lt_cosh _)
  refine enclX_min_pos (sechR_pos _) ?_
  have e := sechR_abs (val x)
  rw [abs_of_pos (sechR_pos _)] at e
  rw [e, sechR, zpow_neg]
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hc)

/-- The words `[1, 2^-13)`: `sech x` between `1 - 2^-24` and `1`. -/
theorem sech_small {x : Binary32} (hx : Fin32 x) (h1 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39000000) :
    EnclX (fw 0x3f7fffff#32) (fw 0x3f800000#32) (sechR (val x)) := by
  have ha : 0 < |val x| := abs_pos.2 (abs_pos_word hx h1)
  have hb := (range_word hx (c := 0x39000000) (q := 1 / 2 ^ 13) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)).1 h2
  obtain ⟨t1, t2⟩ := sech_tiny ha hb
  have e := sechR_abs (val x)
  rw [abs_of_pos (sechR_pos _)] at e
  rw [← e] at t1 t2
  obtain ⟨c1, -, c3, -, -⟩ := wordVal_consts
  exact enclX_words (W := 0x3f7fffff) (by norm_num) (X := sechR (val x))
    (by rw [c3]; exact lt_trans (by norm_num) t1) (by rw [c1]; exact t2) false

private theorem sign_iff {F : ℝ → ℝ} (ho : ∀ v, F (-v) = -F v) (hp : ∀ v, 0 < v → 0 < F v) {x : Binary32}
    (hx : Fin32 x) (h0 : val x ≠ 0) :
    |F (val x)| = F |val x| ∧ (ExecFloat.Binary.toNatBits x < 2 ^ 31 → F (val x) = F |val x|) ∧
      (¬ExecFloat.Binary.toNatBits x < 2 ^ 31 → F (val x) = -F |val x|) := by
  obtain ⟨o1, o2⟩ := odd_facts ho hp h0
  rw [neg_iff_word' hx h0] at o2
  refine ⟨o1, fun h => ?_, fun h => ?_⟩
  · rw [← o1, abs_of_nonneg]
    exact not_lt.1 fun c => absurd (o2.1 c) (not_le.2 h)
  · rw [← o1, abs_of_neg (o2.2 (not_lt.1 h)), neg_neg]

/-- A pole's words `[1, 2^-128]`: past the largest binary32. -/
theorem pole_over {F : ℝ → ℝ} (hP : Pole F) {x : Binary32} (hx : Fin32 x)
    (h1 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001) :
    val x ≠ 0 ∧ (ExecFloat.Binary.toNatBits x < 2 ^ 31 →
        EnclX (fw 0x7f7fffff#32) (fw 0x7f800000#32) (F (val x))) ∧
      (¬ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (fw 0xff800000#32) (fw 0xff7fffff#32) (F (val x))) := by
  have h0 := abs_pos_word hx h1
  obtain ⟨o1, p, n⟩ := sign_iff hP.odd hP.pos hx h0
  have hb := (pole_iff hP hx h0).1 h2
  rw [o1] at hb
  refine ⟨h0, fun h => enclX_max (by rw [p h]; exact hb), fun h => enclX_nmax ?_⟩
  rw [n h]; linarith only [hb]

/-- A pole's words from where `|F x| < 2^-149` on. -/
theorem pole_under {F : ℝ → ℝ} (ho : ∀ v, F (-v) = -F v) (hp : ∀ v, 0 < v → 0 < F v) {x : Binary32}
    (hx : Fin32 x) (h0 : val x ≠ 0) (hb : F |val x| < 2 ^ (-149 : ℤ)) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (fw 0#32) (fw 1#32) (F (val x))) ∧
      (¬ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (fw 0x80000001#32) (fw 0x80000000#32) (F (val x))) := by
  obtain ⟨-, p, n⟩ := sign_iff ho hp hx h0
  have h1 := hp _ (abs_pos.2 h0)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [p h]; exact enclX_min_pos h1 hb
  · rw [n h]; exact enclX_min_neg (by linarith only [h1]) (by linarith only [hb])

/-- `coth x` from `|x| = 9` on: `±[1, 1 + 2^-23]`. -/
theorem coth_sat {x : Binary32} (hx : Fin32 x) (h : 0x41100000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    val x ≠ 0 ∧ (ExecFloat.Binary.toNatBits x < 2 ^ 31 →
        EnclX (fw 0x3f800000#32) (fw 0x3f800001#32) (cothR (val x))) ∧
      (¬ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (fw 0xbf800001#32) (fw 0xbf800000#32) (cothR (val x))) := by
  have hb := (range_word hx (c := 0x41100000) (q := 9) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)).2 h
  have h0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hb)
  obtain ⟨-, p, n⟩ := sign_iff cothR_neg (fun v => cothR_pos) hx h0
  obtain ⟨t1, t2⟩ := coth_big hb
  obtain ⟨c1, c2, -, -, -⟩ := wordVal_consts
  have key := enclX_words (W := 0x3f800000) (by norm_num) (X := cothR |val x|) (by rw [c1]; exact t1)
    (by rw [c2]; exact lt_trans t2 (by norm_num))
  refine ⟨h0, fun h => ?_, fun h => ?_⟩
  · rw [p h]; exact key false
  · rw [n h]; exact key true

end Mathri.Special.Sech.Try
