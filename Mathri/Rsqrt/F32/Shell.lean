/-
The shell shared by the binary32 `rsqrtf` programs (`Mathri.Rsqrt.F32.CR`, the `_pN` tiers): a
kernel `k` on the finite positive `x` (the words `1 ≤ w < 0x7f800000`), `±0` giving `±∞`
(division by zero), `+∞` giving `+0`, and every `x < 0` (`-∞` included) and NaN giving NaN
(`rsShellF`, `rsShellF_ends`, the program `rsOfKer`). `rsShellF_spec`: a kernel within `2^p` ulp
of `1/√x` on every finite `x > 0` gives the promise `RsqrtSpec32 _ p`.
-/
module

public import Mathri.Rsqrt.F32.CR.Fn
public import Mathri.Rsqrt.Spec
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The model of an `rsqrtf` program with the kernel `k` on the finite positive inputs. -/
noncomputable def rsShellF (k : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    k x
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) ||| 0x7f800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program: the kernel `ker` on `[w, x]` (`w` the word of `x`) on the finite positive
inputs, the shell elsewhere. -/
def rsOfKer (ker : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  -- w: [w, x]
  .note (.rem "Kernel for 0 < x < inf; +-0, +inf, negative x and NaN go to the special cases") <|
  .let_ "w" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) ker rsShellIR)

/-- **The program is its model** when the kernel is. -/
theorem rsOfKer_runM (ker : Exp [.u32, .f32] .f32) (k : Mode → Binary32 → Binary32) (name : String)
    (h : ∀ (m : Mode) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = k m x)
    (m : Mode) (x : Binary32) :
    (⟨name, rsOfKer ker⟩ : Fn1).runM m x = rsShellF (k m) x := by
  unfold Fn1.runM rsOfKer rsShellF rsShellIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h]

/-- The first test of the program holds exactly on the positive finite words. -/
theorem test_pos (ux : ℕ) (hw : ux < 2 ^ 32) :
    (BitVec.ofNat 32 ux - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ ux ∧ ux < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (1 : ℕ) % 2 ^ 32 = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

/-- **The ends** of `rsShellF`, whatever the kernel. -/
theorem rsShellF_ends (k : Binary32 → Binary32) : RsqrtEnds32 (rsShellF k) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := Mathri.F32.bits32_lt
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((test_pos _ (hw x)).1 h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rsShellF Mathri.F32.zero32; simp +decide only [ite_true, ite_false]
  · unfold rsShellF nzero32; simp +decide only [ite_true, ite_false]
  · unfold rsShellF Mathri.F32.inf32; simp +decide only [ite_true, ite_false]
  · intro x hx hneg
    obtain ⟨h1, -, -, h4⟩ := Mathri.F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [h1 (not_le.1 h), hneg]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith only [h4 h, hneg]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [Mathri.F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold rsShellF; simp only [ht, ha, hi, ite_false]; decide
  · unfold rsShellF Mathri.F32.ninf32; simp +decide only [ite_false]
  · intro x hx
    have hnf : ¬ Mathri.F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((Mathri.F32.fin_iff_word x).2 h)
    have hn := Mathri.F32.nan_ax hx
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [Mathri.F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    rw [Mathri.F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold rsShellF; simp only [ht, ha, hi, ite_false]; decide

/-- The shell on a finite positive `x` runs the kernel. -/
theorem rsShellF_pos (k : Binary32 → Binary32) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (hpos : 0 < Mathri.F32.val x) : rsShellF k x = k x := by
  have hw := Mathri.F32.bits32_lt x
  obtain ⟨-, h2, -, h4⟩ := Mathri.F32.val_word_sign x hx
  have hfw := (Mathri.F32.fin_iff_word x).1 hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  unfold rsShellF
  rw [ite_eq_left hc]

/-- **A kernel within `2^p` ulp of `1/√x`** on every finite `x > 0` gives the promise. -/
theorem rsShellF_spec (k : Binary32 → Binary32) (p : ℤ)
    (h : ∀ x : Binary32, Mathri.F32.Fin32 x → 0 < Mathri.F32.val x →
      Mathri.F32.Fin32 (k x) ∧
        |Mathri.F32.val (k x) - rsqrtR (Mathri.F32.val x)| ≤
          2 ^ p * Mathri.F32.ulp (rsqrtR (Mathri.F32.val x))) :
    RsqrtSpec32 (rsShellF k) p :=
  ⟨fun x hx hpos => by rw [rsShellF_pos k hx hpos]; exact h x hx hpos, rsShellF_ends k⟩

end Mathri.Rsqrt.F32
