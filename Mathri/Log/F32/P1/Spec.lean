/-
The binary32 `logf_p1` (`Mathri.Log2.lq32F` in base `e`) against its promise: within 2 ulp
(`Mathri.Log2.lq32F_spec`).
-/
module

public import Mathri.Log2.F32.P1.Spec
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- **`logf_p1`**: within 2 ulp, with no axiom. -/
private theorem lq32F_log {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : LogSpec32 slow 0) : LogSpec32 (lq32F P slow) 1 := by
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lq32F_spec hI (slow := slow) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

/-- **`logf_p1`** as a program, around a fallback `f0` (`p0`). -/
theorem lq32Fn_log {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : LogSpec32 f0.run 0) (name : String) : LogSpec32 (lq32Fn P f0.body name).run 1 := by
  rw [show (lq32Fn P f0.body name).run = lq32F P f0.run from
    funext (lq32Fn_run P (fun _ => rfl) name)]
  exact lq32F_log hI hs

end Mathri.Log
