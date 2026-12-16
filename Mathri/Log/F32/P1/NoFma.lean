/-
The FMA-free binary32 `logf_p1` (`Mathri.Log2.lqn32F` in base `e`) against its promise: within
2 ulp (`Mathri.Log2.lqn32F_spec`).
-/
module

public import Mathri.Log2.F32.P1.NoFma
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- **`logf_p1` without FMA** as a program, around a fallback `f0` (the FMA-free `p0`). -/
theorem lqn32Fn_log {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst false N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool) {f0 : Mathri.IR.Fn1}
    (hs : LogSpec32 f0.run 0) (name : String) : LogSpec32 (lqn32Fn N tab f0.body name).run 1 := by
  rw [show (lqn32Fn N tab f0.body name).run = lqn32F N tab f0.run from
    funext (lqn32Fn_run N tab (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lqn32F_spec hI tab (slow := f0.run)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log
