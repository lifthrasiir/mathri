/-
The program `anyFn` is its model `anyF`, in every mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Fn
import Mathri.Special.Digamma.F64.AnyMode.Eval

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats
open Mathri.Special.Digamma.F64.AnyMode (resMIR resMIR_evalM rowRMIR geOne)

private theorem rowCallM_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32)
    (ρ : Env Γ) : (rowCallM T z r).evalM m pool ρ =
      ((rowKerM m (rowW T (r.evalM m pool ρ) (r.evalM m pool ρ)) (z.evalM m pool ρ) (z.evalM m pool ρ)).1,
        (rowKerM m (rowW T (r.evalM m pool ρ) (r.evalM m pool ρ)) (z.evalM m pool ρ) (z.evalM m pool ρ)).2, ()) := by
  unfold rowCallM rowBodyM
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rowKerMIR_evalM]

private theorem mainIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) (x : Binary64) :
    (mainIR T).evalM m pool (.cons (bits64 x) (.cons x .nil)) = fixDD m (sumM m T x).1 (sumM m T x).2 := by
  unfold mainIR
  simp only [Exp.evalM, rowCallM_evalM, resMIR_evalM, dkPCall_evalM, fixDDIR_evalM, Env.get, Env.pushT, List.reverseAux, rowRMIR, rwIR]
  unfold sumM rowM geOne
  rfl

/-- **The program is the model.** -/
theorem anyFn_runM (m : Mode) (T : List (BitVec 64)) (x : Binary64) : (anyFn T).runM m x = anyF m T x := by
  unfold anyFn anyF Fn1D.runM
  rw [Exp.evalM, Exp.evalM]
  refine (Mathri.Special.Digamma.F64.AnyMode.if_dec _ _ _).trans (if_congr Iff.rfl (mainIR_evalM m _ T x) rfl)

end Mathri.Special.Trigamma.F64.AnyMode
