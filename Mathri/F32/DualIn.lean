/-
One binary32 interval program for every rounding mode, made of two: `f`, whose ends are right in
round-to-nearest-even (e.g. a table program under a `_in_tmd` axiom), and `g`, whose ends are right
in every mode (e.g. a CellPoly program under a `_cell` axiom), on the test of the mode `rneIR` of
`Mathri.F32.Dual` (`dualInFn`, `dualInFn_spec`). The C is one `if`/`else`: only one of the two
programs runs, without the rounding-mode guard.
-/
module

public import Mathri.F32.Dual
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The interval program `f` in round-to-nearest-even, `g` in the other modes. -/
def dualInFn (name : String) (f g : Fn1I) : Fn1I := ⟨name, .ite rneIR f.body g.body⟩

theorem dualInFn_runM (name : String) (f g : Fn1I) (m : Mode) :
    (dualInFn name f g).runM m = if m = .nearest then f.run else g.runM m := by
  funext x
  simp only [Fn1I.runM, dualInFn, Exp.evalM, rneIR_evalM, decide_eq_true_eq]
  split_ifs with h
  · subst h; exact congrFun (Fn1I.runM_nearest f) x
  · rfl

/-- **A promise in every mode** from that of `f` to nearest and that of `g` in the other modes. -/
theorem dualInFn_spec (P : (Binary32 → Binary32 × Binary32) → Prop) (name : String) {f g : Fn1I}
    (hf : P f.run) (hg : ∀ m, m ≠ .nearest → P (g.runM m)) (m : Mode) :
    P ((dualInFn name f g).runM m) := by
  rw [dualInFn_runM]
  split_ifs with h
  · exact hf
  · exact hg m h

end Mathri.F32
