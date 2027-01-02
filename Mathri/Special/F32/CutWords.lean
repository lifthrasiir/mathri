/-
Ends that are constant words on a range of `|x|`, for the programs of the caller's mode behind
`Mathri.F32.cutTryIR` (`Mathri.Special.F32.CutTry`): `[a, b]` for a positive `x`, `[c, d]` for a negative one.
-/
module

public import Mathri.Special.F32.CutTry
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.FastM FloatLib.Floats

/-! ## Constant words -/

/-- `[a, b]` for a positive `x` with `lo ≤ |x| < hi`, `[c, d]` for a negative one, `els` outside; the
context `[ux, x]`. -/
def wordsIR (lo hi : ℕ) (a b c d : BitVec 32) (els : Exp [.u32, .f32] (.tup [.f32, .f32])) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 lo)))
      (.word (BitVec.ofNat 32 (hi - lo))))
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (.tcons (.ofBits (.word a)) (.tcons (.ofBits (.word b)) .tnil))
      (.tcons (.ofBits (.word c)) (.tcons (.ofBits (.word d)) .tnil))) els

/-- The binary32 of a word. -/
def wordF (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- Its model. -/
def wordsF (lo hi : ℕ) (a b c d : BitVec 32) (els : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  if (Range.mk lo hi 0).mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (wordF a, wordF b) else (wordF c, wordF d)
  else els x

theorem wordsIR_evalM (m : IR.Mode) (lo hi : ℕ) (a b c d : BitVec 32)
    {els : Exp [.u32, .f32] (.tup [.f32, .f32])} {elsF : Binary32 → Binary32 × Binary32} (x : Binary32)
    (hels : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = ((elsF x).1, (elsF x).2, ())) :
    (wordsIR lo hi a b c d els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((wordsF lo hi a b c d elsF x).1, (wordsF lo hi a b c d elsF x).2, ()) := by
  have hs : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 31 := by rw [F32.word32_toNat]; exact Iff.rfl
  unfold wordsIR wordsF Range.mag wordF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hels, hs]
  split_ifs <;> rfl

/-- **A range of constant words** is right or NaN, if `els` is. -/
theorem wordsF_spec {lo hi : ℕ} (hlh : lo < hi) (hh : hi ≤ 0x7f800000) {a b c d : BitVec 32}
    {els : Binary32 → Binary32 × Binary32} {D : ℝ → Prop} {f : ℝ → ℝ} (hels : ∀ x, NaNOr D f x (els x))
    (h : ∀ x : Binary32, Fin32 x → lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi → D (val x) ∧
        (ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (wordF a) (wordF b) (f (val x))) ∧
        (¬ExecFloat.Binary.toNatBits x < 2 ^ 31 → EnclX (wordF c) (wordF d) (f (val x))))
    (x : Binary32) : NaNOr D f x (wordsF lo hi a b c d els x) := by
  have hw := bits32_lt x
  unfold wordsF
  split_ifs with hm hs
  all_goals try exact hels x
  all_goals
    unfold Range.mag at hm
    rw [BitVec.toNat_sub, word_abs_toNat _ hw] at hm
    simp only [BitVec.toNat_ofNat] at hm
    have a1 : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have a2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi := by omega
    have hx : Fin32 x := fin_of_magword (a2.trans_le hh)
    obtain ⟨d, p, n⟩ := h x hx a1 a2
  · exact Or.inr ⟨hx, d, p hs⟩
  · exact Or.inr ⟨hx, d, n hs⟩

end Mathri.F32
