/-
The binary64 `log_p1` (`Mathri.Log2.lq64F` in base `e`) against its promise: within 2 ulp
(`Mathri.Log2.lq64F_spec`).
-/
module

public import Mathri.Log2.F64.P1.Spec
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **`log_p1`** around any fast path: within 2 ulp, with no axiom. -/
private theorem lq64G_log {fast slow : Binary64 → Binary64} (hf : LQ64FastOK false fast)
    (hs : LogSpec64 slow 0) : LogSpec64 (lq64G fast slow) 1 := by
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lq64G_spec hf (slow := slow) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

/-- **`log_p1`**: within 2 ulp, with no axiom. -/
private theorem lq64F_log {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {slow : Binary64 → Binary64}
    (hs : LogSpec64 slow 0) : LogSpec64 (lq64F P slow) 1 :=
  lq64G_log (fun _ hx hn => lq64Fast_spec hI hx hn) hs

/-- **`log_p1`** as a program, around a fallback `f0` (`p0`). -/
theorem lq64Fn_log {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {f0 : Mathri.IR.Fn1D}
    (hs : LogSpec64 f0.run 0) (name : String) : LogSpec64 (lq64Fn P f0.body name).run 1 := by
  rw [show (lq64Fn P f0.body name).run = lq64F P f0.run from
    funext (lq64Fn_run P (fun _ => rfl) name)]
  exact lq64F_log hI hs

end Mathri.Log
