/-
**The binary64 `atanpi` in every rounding mode, with one comparison for the ends**: the double-double
of `arctan x` times `1/π` (`Mathri.Atanpi.F64.AnyMode.Fn`) runs only from `2^-27` (`atqF`) or `2^-32`
(`atqCR`) to `2^61`. Outside, the value for a small `x` and the one for a large `x` are both computed
and a select takes one of them: most exponents lie there, on no predictable side.
* `atqF`: `|x|/π` toward zero by two products (`Mathri.F64.truncMul`), faithful. Its program is
  that of `Mathri.Atanpi.F64.AnyMode.TabFn`, with a shorter way on the table;
* `atqCR`: a product of words with its rounding test (`WordTiny.directed`), rounded or NaN.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.WordRound
public import Mathri.F64.TruncMul

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- The faithful function. -/
noncomputable def atqF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then
    truncMul m (ExecFloat.Binary.ofNatBits wIvH) x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    fixDD m (atpHL m x).1 (atpHL m x).2
  else atpFar m x

/-- The rounded function, or NaN. -/
noncomputable def atqCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3df0000000000000#64).toNat then
    WordTiny.directed m x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    zivDD m (ExecFloat.Binary.ofNatBits wIvE) (atpHL m x).1 (atpHL m x).2
  else atpFar m x

/-- `mid` from the word `lo` of `|x|` to `2^61`, a select between `tiny` and `atpFar` outside. -/
def atqIR (lo : BitVec 64) (tiny mid : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word lo)) (.word (BitVec.ofNat 64 wIvBig - lo))) true)
    mid
    (.note (.rem "Outside: the value for a small x and the one for a large x, then a select.") <|
      .let_ "near" tiny
    (.let_ "far" (atpFarIR (v# 1))
    (.ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (v# 1) (v# 0))))

/-- The rounded program. -/
def atqCRFn (name : String) : Fn1D := ⟨name,
  atqIR 0x3df0000000000000#64 WordTiny.directedIR (amHLCall (v# 0) (atpMid (zivDDIR wIvE)))⟩

private theorem atq_middle (lo w : BitVec 64) (h : lo.toNat ≤ wIvBig) :
    (w - lo).toNat < (BitVec.ofNat 64 wIvBig - lo).toNat ↔
      lo.toNat ≤ w.toNat ∧ w.toNat < wIvBig := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (BitVec.ofNat 64 wIvBig).toNat = wIvBig from rfl]
  have := w.isLt
  have := lo.isLt
  unfold wIvBig at *
  omega

/-- The double-double of `atanpi x` in the program, then `mid`. -/
theorem atqMid_evalM (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) (m : Mode) (x : Binary64)
    (g : Binary64 → Binary64 → Binary64)
    (hm : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (atpHL m x).2 (.cons (atpHL m x).1 (.cons (amHL m x).2 (.cons (amHL m x).1
        (.cons x .nil))))) = g (atpHL m x).1 (atpHL m x).2) :
    (amHLCall (Γ := [.f64]) (v# 0) (atpMid mid)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = g (atpHL m x).1 (atpHL m x).2 := by
  rw [amHLCall_evalM]
  simp only [atpMid, Exp.evalM, Env.get, ivMulIR_evalM, Env.pushT, List.reverseAux]
  exact hm

theorem atqIR_evalM (lo : BitVec 64) (hlo : lo.toNat ≤ wIvBig) (tiny mid : Exp [.f64] .f64)
    (m : Mode) (x t : Binary64)
    (ht : tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = t) :
    (atqIR lo tiny mid).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat then t
      else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
        mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
      else atpFar m x := by
  have far_eq : ∀ t : Binary64, (atpFarIR (Γ := [.f64, .f64]) (v# 1)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons x .nil)) = atpFar m x := by
    intro t
    simp only [atpFarIR, Exp.evalM, Env.get, atpFar]
  unfold atqIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, atq_middle lo _ hlo, far_eq, ht]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat
  · simp only [not_le.mpr h, false_and, h, ↓reduceIte]
  · simp only [le_of_not_gt h, true_and, h, ↓reduceIte]

theorem atqCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (atqCRFn name).runM m x = atqCR m x := by
  refine (atqIR_evalM _ (by decide) _ _ m x _ (WordTiny.directedIR_evalM ..)).trans ?_
  rw [atqMid_evalM _ m x (zivDD m (ExecFloat.Binary.ofNatBits wIvE))
    (by simp only [zivDDIR_evalM])]
  rfl

end Mathri.Atanpi.F64.AnyMode
