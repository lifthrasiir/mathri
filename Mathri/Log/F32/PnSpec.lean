/-
The binary32 `logf_pN` (`Mathri.Log2.lp32F` in base `e`) against its promise: within `2^N` ulp
(`Mathri.Log2.lp32F_spec`).
-/
module

public import Mathri.Log2.F32.PnSpec
public import Mathri.Log2.F32.AnyMode.Pn
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- **`logf_pN`**: within `2^N` ulp, with no axiom. -/
private theorem lp32F_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst false P ch cs φ N) {slow : Binary32 → Binary32}
    (hs : LogSpec32 slow 0) : LogSpec32 (lp32F P slow) N := by
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lp32F_spec hI (slow := slow) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

/-- **`logf_pN`** as a program, around a fallback `f0` (`p0`). -/
theorem lp32Fn_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst false P ch cs φ N) {f0 : Mathri.IR.Fn1}
    (hs : LogSpec32 f0.run 0) (name : String) : LogSpec32 (lp32Fn P f0.body name).run N := by
  rw [show (lp32Fn P f0.body name).run = lp32F P f0.run from
    funext (lp32Fn_run P (fun _ => rfl) name)]
  exact lp32F_log hI hs

/-- **`logf_pN` in the mode `m`** (`Mathri.Log2.lm32AnyFn_specM`), around a program faithful in `m`. -/
theorem lm32AnyFn_log (m : Mathri.IR.Mode) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst false P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 19 ≤ 2 ^ N / 2 ^ 24)
    {g : Mathri.IR.Fn1} (hs : LogSpec32 (g.runM m) 0) (name : String) :
    LogSpec32 ((lm32AnyFn P g name).runM m) N := by
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨h1, h2⟩ := lm32AnyFn_specM m hI hb (g := g) (fun x hx hp => by rw [e]; exact hs.1 x hx hp) hs.2 name
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log
