/-
The FMA-free binary64 `log_p3` (`Mathri.Log2.lr3nF` in base `e`) against its promise: within `2^N`
ulp (`Mathri.Log2.lr64G_spec`).
-/
module

public import Mathri.Log2.F64.P3.NoFma
public import Mathri.Log.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **`log_p3` without FMA** as a program, around a fallback `f0` (`p0`): within `2^p` ulp, with no
axiom. -/
theorem lr3nFn_log {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst false P Q c c0 φ p) (hA : P.addA = true) (hc0l : 1 / 2 ≤ |c0|)
    (hacc : 71 / 10 / 2 ^ 53 + 151 / 100 * φ * baseLUp false ≤ 2 ^ p / 2 ^ 53) {f0 : Mathri.IR.Fn1D}
    (hs : LogSpec64 f0.run 0) (name : String) : LogSpec64 (lr3nFn P Q f0.body name).run p := by
  rw [show (lr3nFn P Q f0.body name).run = lr3nF P Q f0.run from
    funext (lr3nFn_run P Q (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL false = Real.log v := fun v => by
    rw [baseL_false, div_one]
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lr64G_spec (b2 := false) (p := p) (fast := lr3nFast P Q) (slow := f0.run)
    (fun _ hx hn => lr3nFast_spec hI (by rw [hA]; rfl) hc0l hacc hx hn)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log
