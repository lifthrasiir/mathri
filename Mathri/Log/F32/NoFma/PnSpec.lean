/-
The FMA-free binary32 `logf_pN` (`Mathri.Log2.lpn32F` in base `e`) against its promise: within
`2^N` ulp (`Mathri.Log2.lpn32F_spec`).
-/
module

public import Mathri.Log2.F32.NoFma.PnSpec
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- **`logf_pN` without FMA** as a program, around a fallback `f0` (the FMA-free `p0`). -/
theorem lpn32Fn_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {f0 : Mathri.IR.Fn1}
    (hs : LogSpec32 f0.run 0) (name : String) : LogSpec32 (lpn32Fn P f0.body name).run N := by
  rw [show (lpn32Fn P f0.body name).run = lpn32F P f0.run from
    funext (lpn32Fn_run P (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lpn32F_spec hI (slow := f0.run)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log
