/-
The FMA-free binary64 `log_pN` (`Mathri.Log2.lr64nF` in base `e`) against its promise: within `2^N`
ulp (`Mathri.Log2.lr64G_spec`).
-/
module

public import Mathri.Log2.F64.P26.NoFma
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **`log_pN` without FMA** as a program, around a fallback `f0` (`p0`): within `2^p` ulp, with no
axiom. -/
theorem lr64nFn_log {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst false P Q c c0 φ p)
    (hacc : 4097 / 2 ^ 53 + 151 / 100 * φ * baseLUp false ≤ 2 ^ p / 2 ^ 53) {f0 : Mathri.IR.Fn1D}
    (hs : LogSpec64 f0.run 0) (name : String) : LogSpec64 (lr64nFn P Q f0.body name).run p := by
  rw [show (lr64nFn P Q f0.body name).run = lr64nF P Q f0.run from
    funext (lr64nFn_run P Q (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lr64G_spec (b2 := false) (p := p) (fast := lr64nFast P Q) (slow := f0.run)
    (fun _ hx hn => lr64nFast_spec hI hacc hx hn) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log
