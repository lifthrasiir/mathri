/-
Interval programs for every rounding mode made of two: `fast` in round-to-nearest-even and `g`, an
interval program that keeps its promise in every mode, in the others (`Fn1DI.dualRn`, `Fn1I.dualRn`,
`Fn2I.dualRn`; `…_spec`). The C is one test of the mode, without the rounding-mode guard. The test
has no `expect`, with which Clang compiles the other arm for size, and the call of `g` is not a cold one,
so that an SPMD version runs it on all its lanes at once. Usually `fast`
calls `g` too, cold, where its own test fails.

`Fn2I.cold`, `Fn2DI.cold`: the cold call (`Mathri.IR.Cold`) of an interval program of two arguments.
-/
module

public import Mathri.IR.Cold
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

section calls

variable {Γ : List Ty}

def Fn2I.cold (g : Fn2I) (name : String) (x y : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32, .f32]) name .cold g.body (.tcons x (.tcons y .tnil))

def Fn2DI.cold (g : Fn2DI) (name : String) (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) name .cold g.body (.tcons x (.tcons y .tnil))

end calls

/-- `fast` in round-to-nearest-even, `g` in the other modes, as the C function `mathri_<other>`. -/
def Fn1DI.dualRn (name other : String) (fast g : Fn1DI) : Fn1DI :=
  ⟨name, .ite .isRn fast.body
    (.call (ps := [.f64]) other .dontCare g.body (.tcons (v# 0) .tnil))⟩

def Fn1I.dualRn (name other : String) (fast g : Fn1I) : Fn1I :=
  ⟨name, .ite .isRn fast.body
    (.call (ps := [.f32]) other .dontCare g.body (.tcons (v# 0) .tnil))⟩

def Fn2I.dualRn (name other : String) (fast g : Fn2I) : Fn2I :=
  ⟨name, .ite .isRn fast.body
    (.call (ps := [.f32, .f32]) other .dontCare g.body (.tcons (v# 1) (.tcons (v# 0) .tnil)))⟩

variable (name other : String) (m : Mode)

theorem Fn1DI.dualRn_runM (fast g : Fn1DI) :
    (Fn1DI.dualRn name other fast g).runM m = if m = .nearest then fast.run else g.runM m := by
  funext x
  split_ifs with h
  · subst h; rw [← Fn1DI.runM_nearest fast]; simp only [Fn1DI.runM, dualRn, Exp.evalM]; rfl
  · simp only [Fn1DI.runM, dualRn, Exp.evalM, h, decide_false]; rfl

theorem Fn1I.dualRn_runM (fast g : Fn1I) :
    (Fn1I.dualRn name other fast g).runM m = if m = .nearest then fast.run else g.runM m := by
  funext x
  split_ifs with h
  · subst h; rw [← Fn1I.runM_nearest fast]; simp only [Fn1I.runM, dualRn, Exp.evalM]; rfl
  · simp only [Fn1I.runM, dualRn, Exp.evalM, h, decide_false]; rfl

theorem Fn2I.dualRn_runM (fast g : Fn2I) :
    (Fn2I.dualRn name other fast g).runM m = if m = .nearest then fast.run else g.runM m := by
  funext x y
  split_ifs with h
  · subst h; rw [← Fn2I.runM_nearest fast]; simp only [Fn2I.runM, dualRn, Exp.evalM]; rfl
  · simp only [Fn2I.runM, dualRn, Exp.evalM, h, decide_false]; rfl

/-- **A promise in every mode** from that of `fast` to nearest and that of `g`. -/
theorem Fn1DI.dualRn_spec (P : (Binary64 → Binary64 × Binary64) → Prop) {fast g : Fn1DI}
    (hf : P fast.run) (hg : ∀ m, P (g.runM m)) : P ((Fn1DI.dualRn name other fast g).runM m) := by
  rw [dualRn_runM]; split_ifs
  · exact hf
  · exact hg m

theorem Fn1I.dualRn_spec (P : (Binary32 → Binary32 × Binary32) → Prop) {fast g : Fn1I}
    (hf : P fast.run) (hg : ∀ m, P (g.runM m)) : P ((Fn1I.dualRn name other fast g).runM m) := by
  rw [dualRn_runM]; split_ifs
  · exact hf
  · exact hg m

theorem Fn2I.dualRn_spec (P : (Binary32 → Binary32 → Binary32 × Binary32) → Prop) {fast g : Fn2I}
    (hf : P fast.run) (hg : ∀ m, P (g.runM m)) : P ((Fn2I.dualRn name other fast g).runM m) := by
  rw [dualRn_runM]; split_ifs
  · exact hf
  · exact hg m

end Mathri.IR
