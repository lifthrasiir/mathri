/-
The FMA-free binary64 `log_p1` (`Mathri.Log2.lq64nFn` in base `e`) against its promise: within 2 ulp,
with no axiom (`Mathri.Log2.lq64nMain_spec`).
-/
module

public import Mathri.Log2.F64.P1.NoFma
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **`log_p1` without FMA**: within 2 ulp, with no axiom. -/
theorem lq64nFn_log {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) (name : String) :
    LogSpec64 (lq64nFn P name).run 1 := by
  rw [show (lq64nFn P name).run = l64Shell (lq64nMainF P) from funext (lq64nFn_run P name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos]
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by rw [baseL_false, div_one]
  have := lq64nMain_spec hI hx hpos
  rwa [e] at this

end Mathri.Log
