/-
Binary64 programs in any rounding mode: `Fn1D.runM m` runs a one-argument binary64 program with
every rounded operation rounding in `m` (`Mathri.IR.Exp.evalM`), as the C program does when the
dynamic rounding mode is `m`; `Fn1D.runM_nearest`: in round-to-nearest it is `run`.
-/
module

public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
private theorem Exp.evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- Run a one-argument binary64 function in the rounding mode `m`. -/
def Fn1D.runM (f : Fn1D) (m : Mode) (x : Binary64) : Binary64 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

theorem Fn1D.runM_nearest (f : Fn1D) (x : Binary64) : f.runM .nearest x = f.run x :=
  Exp.evalM_nearest' _ _ _

end Mathri.IR
