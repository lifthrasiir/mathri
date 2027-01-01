/-
The interval versions of the binary32 exponentials on the table kernels of `_cr`, in any rounding mode (they run
it in the directed modes, and their neighbour test in round-to-nearest):

    lo ≤ |x| < hi (words, one unsigned comparison)
        y = K(x) in the caller's mode
        y no binary32:   its ends, one comparison and two selects (`Mathri.F32.tail2FM`)
        otherwise:       slow(x), a cold call (the exact values)
    otherwise            els(x)

`K` lies in the cell of the function's value on the 25-bit grid, by the axiom of `_cr`, so that the ends of `y`
are those of the value (`Mathri.FastM.CellKer.enclX`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem mag_iff {R : Range} (hR : R.ok) {w : ℕ} (hw : w < 2 ^ 32) :
    R.mag (BitVec.ofNat 32 w) ↔ R.lo ≤ w % 2 ^ 31 ∧ w % 2 ^ 31 < R.hi := by
  obtain ⟨h1, h2, h3⟩ := hR
  unfold Range.mag
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The model in the mode `m`. -/
def dirInF (R : Range) (K : Binary32 → Binary64) (slow els : Binary32 → Binary32 × Binary32) (m : Mode)
    (x : Binary32) : Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    (if isF32 m (K x) then slow x else ((F32.tail2FM m (K x)).1, (F32.tail2FM m (K x)).2.1))
  else els x

/-- The program; the kernel `ker` in the context `[ux, x]`. A mask of `R` is not tested. -/
def dirInFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) :
    Fn1I :=
  ⟨name, .note (.rem "The ends around the kernel's y, in the caller's mode, for x in the range of") <|
  .note (.rem "the test.") <|
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (.let_ "ux" (.bits (v# 0))
      (.let_ "y" ker
        (.note (.rem "A y that is a float may be exact: the slow path.") <|
        .ite (.expect (.eq (.bits64 (.ext (.rnd (v# 0)))) (.bits64 (v# 0))) false) (slow.cold slowName (v# 2))
          F32.tail2IR)))
    els.body⟩

theorem dirInFn_runM (R : Range) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64} {m : Mode}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) (x : Binary32) :
    (dirInFn R ker slow slowName els name).runM m x = dirInF R K (slow.runM m) (els.runM m) m x := by
  unfold dirInFn dirInF Range.mag isF32 Fn1I.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK]
  split_ifs <;> first
    | rfl
    | (rename_i a b; exact absurd a b)
    | (rename_i a b; exact absurd b a)

/-- **The program encloses** a function `Y` on the finite `x`, as its two other parts do, and the kernel on the
inputs of `R`. -/
theorem dirInFn_fin {slow els : Fn1I} {R : Range} (hR : R.ok) (h0 : R.mask = 0) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} {m : Mode}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {Y : Binary32 → ℝ} {slowName name : String}
    (hs : ∀ x, F32.Fin32 x → F32.EnclX (slow.runM m x).1 (slow.runM m x).2 (Y x))
    (he : ∀ x, F32.Fin32 x → F32.EnclX (els.runM m x).1 (els.runM m x).2 (Y x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → R.has (ExecFloat.Binary.toNatBits x) = true →
      F32.wordAbs32 R.lo ≤ |F32.val x| → |F32.val x| < F32.wordAbs32 R.hi → isF32 m (K x) = false →
        F32.EnclX (F32.tail2FM m (K x)).1 (F32.tail2FM m (K x)).2.1 (Y x)) (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX ((dirInFn R ker slow slowName els name).runM m x).1 ((dirInFn R ker slow slowName els name).runM m x).2
      (Y x) := by
  rw [dirInFn_runM R hK]
  unfold dirInF
  by_cases h1 : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h1]
    by_cases h2 : isF32 m (K x) = true
    · rw [ite_eq_left h2]; exact hs x hx
    · rw [ite_eq_right h2]
      obtain ⟨a, b⟩ := (mag_iff hR (F32.bits32_lt x)).1 h1
      obtain ⟨r1, r2, r3⟩ := hR
      refine hfast x hx ?_ ?_ ((F32.word_cmp32 hx (r1.trans r2.le)).1 b) (by simpa using h2)
      · unfold Range.has; simp only [h0, decide_true, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨a, b⟩
      · obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
        rcases a.eq_or_lt with h | h
        · exact (c2 h.symm).ge
        · exact (c3 h).le
  · rw [ite_eq_right h1]; exact he x hx

/-- On a NaN or an infinity the program is `els`. -/
theorem dirInFn_off (slow els : Fn1I) {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} {m : Mode}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slowName name : String) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    (dirInFn R ker slow slowName els name).runM m x = els.runM m x := by
  rw [dirInFn_runM R hK]
  unfold dirInF
  rw [ite_eq_right fun h1 => hx (F32.fin_of_magword (((mag_iff hR (F32.bits32_lt x)).1 h1).2.trans_le hR.2.2))]

end Mathri.FastM
