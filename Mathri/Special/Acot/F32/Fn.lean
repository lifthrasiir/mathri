/-
The binary32 `acot` and its interval version as MathriIR programs over a binary32 `atan2` (`T`):
`acot x` is `atan2(±1, |x|)` with the sign of `x`. A correctly rounded `atan2` gives a correctly
rounded `acot` (`acotfF_cr`), and the enclosure of `atan2` that of `acot` (`acotfInF_spec`).
-/
module

public import Mathri.Special.Acot.Spec
public import Mathri.Atan2.Spec
public import Mathri.F32.Word
import Mathri.Special.Acot.F64.Fn
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Acot

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `±1` with the sign of `x`. -/
def one32 (x : Binary32) : Binary32 := sgnOr (ExecFloat.Binary.ofNatBits 0x3f800000) (wordOf x)

/-- `atan2(±1, |x|)`. -/
def acotfF {α : Type} (T : Binary32 → Binary32 → α) (x : Binary32) : α :=
  T (one32 x) (ExecFloat.Binary.abs x)

/-- The arguments of `atan2`. -/
def acotfArgs : Exp [.f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.xor (.bits (.f32 0x3f800000)) (.and (.bits (v# 0)) (.word 0x80000000#32))))
    (.tcons (.abs (v# 0)) .tnil)

/-- The program on the kernel `T`. -/
def acotfFn (T : Fn2) (name : String) : Fn1 :=
  ⟨name, .call (ps := [.f32, .f32]) "atan2f_nf" .dontCare T.body acotfArgs⟩

theorem acotfFn_run (T : Fn2) (name : String) (x : Binary32) :
    (acotfFn T name).run x = acotfF T.run x := by
  unfold Fn1.run acotfFn Exp.eval acotfArgs
  rfl

/-- The interval program on the kernel `T`. -/
def acotfInFn (T : Fn2I) (name : String) : Fn1I :=
  ⟨name, .call (ps := [.f32, .f32]) "atan2f_in_nf" .dontCare T.body acotfArgs⟩

theorem acotfInFn_run (T : Fn2I) (name : String) (x : Binary32) :
    (acotfInFn T name).run x = acotfF T.run x := by
  unfold Fn1I.run acotfInFn Exp.eval acotfArgs
  rfl

private theorem w1 : Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
    val (ExecFloat.Binary.ofNatBits 0x3f800000) = 1 := by
  have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The two arguments on a finite `x`. -/
private theorem args_spec {x : Binary32} (hx : Fin32 x) :
    Fin32 (one32 x) ∧ val (one32 x) ≠ 0 ∧ Fin32 (ExecFloat.Binary.abs x) ∧
      val (ExecFloat.Binary.abs x) = |val x| ∧
      (val x ≠ 0 → Mathri.Real.atan2R (val (one32 x)) |val x| = acotR (val x)) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have hs : Fin32 (one32 x) ∧ ((0 ≤ val x ∧ val (one32 x) = 1) ∨ (val x ≤ 0 ∧ val (one32 x) = -1)) := by
    unfold one32
    rw [sgnOr_eq]
    split_ifs with c
    · exact ⟨w1.1, Or.inl ⟨s1 c, w1.2⟩⟩
    · exact ⟨neg_fin w1.1, Or.inr ⟨s2 (by omega), by rw [val_neg w1.1, w1.2]⟩⟩
  exact ⟨hs.1, by rcases hs.2 with c | c <;> rw [c.2] <;> norm_num, abs_fin hx, val_abs hx,
    fun h => atan2R_acot h hs.2⟩

private theorem abs_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.abs x) = true := by
  have h : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    have h := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h; omega
  apply nan_of_word
  rw [toNatBits_abs32, Nat.mod_mod]; exact h

/-- **A correctly rounded `atan2f` gives a correctly rounded `acotf`.** -/
theorem acotfF_cr {T : Binary32 → Binary32 → Binary32} (hT : Mathri.Atan2.Atan2Spec32CR T) :
    AcotSpec32CR (acotfF T) := by
  obtain ⟨h, hn, -, h0, hi, -⟩ := hT
  have z : ∀ y : Binary32, y = ExecFloat.Binary.ofNatBits 0x3f800000 ∨
      y = -(ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) → val y ≠ 0 := by
    rintro y (rfl | rfl)
    · rw [w1.2]; norm_num
    · rw [val_neg w1.1, w1.2]; norm_num
  refine ⟨fun x hx hx0 => ?_, ?_, ?_, ?_, ?_, fun x hx => hn _ _ (Or.inr (abs_nan hx))⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := args_spec hx
    have := h _ _ a1 a3 a2 (by rw [a4]; exact abs_ne_zero.2 hx0)
    rw [a4, a5 hx0] at this
    exact this
  · exact (h0 _ _ (by decide +kernel) (z _ (Or.inl (by decide +kernel))) (by decide +kernel)
      (zero_of_magword (by decide +kernel)).2).trans (by decide +kernel)
  · exact (h0 _ _ (by decide +kernel) (z _ (Or.inr (by decide +kernel))) (by decide +kernel)
      (zero_of_magword (by decide +kernel)).2).trans (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (z _ (Or.inl (by decide +kernel))) (by decide +kernel)).trans
      (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (z _ (Or.inr (by decide +kernel))) (by decide +kernel)).trans
      (by decide +kernel)

/-- **The enclosure of `atan2f` gives that of `acotf`.** -/
theorem acotfInF_spec {T : Binary32 → Binary32 → Binary32 × Binary32}
    (hT : Mathri.Atan2.Atan2Spec32In T) : AcotSpec32In (acotfF T) := by
  obtain ⟨h, hn, -, h0, hi, -⟩ := hT
  have z : ∀ y : Binary32, y = ExecFloat.Binary.ofNatBits 0x3f800000 ∨
      y = -(ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) → val y ≠ 0 := by
    rintro y (rfl | rfl)
    · rw [w1.2]; norm_num
    · rw [val_neg w1.1, w1.2]; norm_num
  refine ⟨fun x hx hx0 => ?_, ?_, ?_, ?_, ?_, fun x hx => hn _ _ (Or.inr (abs_nan hx))⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := args_spec hx
    have := h _ _ a1 a3 a2 (by rw [a4]; exact abs_ne_zero.2 hx0)
    rw [a4, a5 hx0] at this
    exact this
  · exact (h0 _ _ (by decide +kernel) (z _ (Or.inl (by decide +kernel))) (by decide +kernel)
      (zero_of_magword (by decide +kernel)).2).trans (by decide +kernel)
  · exact (h0 _ _ (by decide +kernel) (z _ (Or.inr (by decide +kernel))) (by decide +kernel)
      (zero_of_magword (by decide +kernel)).2).trans (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (z _ (Or.inl (by decide +kernel))) (by decide +kernel)).trans
      (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (z _ (Or.inr (by decide +kernel))) (by decide +kernel)).trans
      (by decide +kernel)

end Mathri.Special.Acot
