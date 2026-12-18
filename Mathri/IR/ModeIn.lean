/-
The interval functions in any rounding mode: `Fn1I.runM m`, … run the body with `Exp.evalM m`, as
`Mathri.IR.Fn1.runM` does for a program of one value; in round-to-nearest they are `run`
(`…runM_nearest`).
-/
module

public import Mathri.IR.Mode
public import Mathri.IR.IntervalN

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
/-- In round-to-nearest, `evalM` is `evalP` (`Mathri.IR.Exp.evalM_nearest`, which is private). -/
private theorem Exp.evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- Run a one-argument binary32 interval function in the rounding mode `m`. -/
def Fn1I.runM (f : Fn1I) (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  (r.1, r.2.1)

theorem Fn1I.runM_nearest (f : Fn1I) : f.runM .nearest = f.run := by
  funext x; simp only [Fn1I.runM, Fn1I.run, Exp.evalM_nearest']

/-- Run a two-argument binary32 interval function in the rounding mode `m`. -/
def Fn2I.runM (f : Fn2I) (m : Mode) (x y : Binary32) : Binary32 × Binary32 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
  (r.1, r.2.1)

theorem Fn2I.runM_nearest (f : Fn2I) : f.runM .nearest = f.run := by
  funext x y; simp only [Fn2I.runM, Fn2I.run, Exp.evalM_nearest']

/-- Run a one-argument binary64 interval function in the rounding mode `m`. -/
def Fn1DI.runM (f : Fn1DI) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  (r.1, r.2.1)

theorem Fn1DI.runM_nearest (f : Fn1DI) : f.runM .nearest = f.run := by
  funext x; simp only [Fn1DI.runM, Fn1DI.run, Exp.evalM_nearest']

/-- Run a two-argument binary64 interval function in the rounding mode `m`. -/
def Fn2DI.runM (f : Fn2DI) (m : Mode) (x y : Binary64) : Binary64 × Binary64 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
  (r.1, r.2.1)

theorem Fn2DI.runM_nearest (f : Fn2DI) : f.runM .nearest = f.run := by
  funext x y; simp only [Fn2DI.runM, Fn2DI.run, Exp.evalM_nearest']

/-- Run a binary32 interval function of an integer in the rounding mode `m`. -/
def Fn2NI.runM (f : Fn2NI) (m : Mode) (x : Binary32) (n : BitVec 64) : Binary32 × Binary32 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))
  (r.1, r.2.1)

theorem Fn2NI.runM_nearest (f : Fn2NI) : f.runM .nearest = f.run := by
  funext x n; simp only [Fn2NI.runM, Fn2NI.run, Exp.evalM_nearest']

/-- Run a binary64 interval function of an integer in the rounding mode `m`. -/
def Fn2NDI.runM (f : Fn2NDI) (m : Mode) (x : Binary64) (n : BitVec 64) : Binary64 × Binary64 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))
  (r.1, r.2.1)

theorem Fn2NDI.runM_nearest (f : Fn2NDI) : f.runM .nearest = f.run := by
  funext x n; simp only [Fn2NDI.runM, Fn2NDI.run, Exp.evalM_nearest']

end Mathri.IR
