/-
One binary32 program from two: the correctly rounded program `cr` in round-to-nearest-even and the
CellPoly program `cell` in the other modes (docs/cellpoly.md). The IR cannot read the rounding
mode, so the program tests it by arithmetic:

    bits(opq(1) + 2^-53 + 1.5·2^-53) = 0x3ff0000000000001

`1 + 2^-53` is a tie, which only round-to-nearest-even takes down to `1`; `1 + 1.5·2^-53` then
rounds to the next binary64 `1 + 2^-52`. In every other mode one of the two sums goes elsewhere
(`rneIR_evalM`). `opq` keeps the C compiler from folding the constant. The C is one if/else.

Generic: nothing here is about sine; the instances of `sinf`, `cosf` and `tanf` use it.
-/
module

public import Mathri.IR.Mode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.CellPoly

open Mathri.IR FloatLib.Floats

/-- The word of `2^-53`. -/
def wDual2m53 : Nat := 0x3ca0000000000000

/-- The word of `1.5·2^-53`. -/
def wDual3m54 : Nat := 0x3ca8000000000000

/-- The test of round-to-nearest-even. -/
def rneIR {Γ : List Ty} : Exp Γ .bool :=
  .eq (.bits64 (.add64 (.add64 (.opq64 (.f64 0x3ff0000000000000)) (.f64 wDual2m53))
    (.f64 wDual3m54)))
    (.word 0x3ff0000000000001#64)

/-- The test holds exactly in round-to-nearest-even. -/
theorem rneIR_evalM (m : Mode) {Γ : List Ty} (pool : Nat → Binary32) (ρ : Env Γ) :
    (rneIR : Exp Γ .bool).evalM m pool ρ = decide (m = .nearest) := by
  cases m <;>
    simp only [rneIR, Exp.evalM, wDual2m53, wDual3m54, reduceCtorEq, decide_false,
      decide_true] <;>
    float_decide

/-- `cr` in round-to-nearest-even, `cell` in the other modes, under the name `name`. -/
def dualFn (name : String) (cr cell : Fn1) : Fn1 :=
  ⟨name, .ite rneIR cr.body cell.body⟩

theorem dualFn_runM (name : String) (cr cell : Fn1) (m : Mode) (x : Binary32) :
    (dualFn name cr cell).runM m x = if m = .nearest then cr.runM m x else cell.runM m x := by
  unfold dualFn Fn1.runM
  simp only [Exp.evalM, rneIR_evalM, decide_eq_true_eq]

theorem dualFn_runM_nearest (name : String) (cr cell : Fn1) :
    (dualFn name cr cell).runM .nearest = cr.run := by
  funext x; rw [dualFn_runM]; simp only [↓reduceIte, Fn1.runM_nearest]

theorem dualFn_runM_ne (name : String) (cr cell : Fn1) {m : Mode} (h : m ≠ .nearest) :
    (dualFn name cr cell).runM m = cell.runM m := by
  funext x; simp only [dualFn_runM, h, ite_false]

/-- A promise `P m` in every mode: `cr`'s in round-to-nearest-even, `cell`'s in the others. -/
theorem dualFn_spec (name : String) (cr cell : Fn1) (P : Mode → (Binary32 → Binary32) → Prop)
    (hcr : P .nearest cr.run) (hcell : ∀ m, m ≠ .nearest → P m (cell.runM m)) (m : Mode) :
    P m ((dualFn name cr cell).runM m) := by
  by_cases h : m = .nearest
  · subst h; rw [dualFn_runM_nearest]; exact hcr
  · rw [dualFn_runM_ne _ _ _ h]; exact hcell m h

end Mathri.CellPoly
