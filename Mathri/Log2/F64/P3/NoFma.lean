/-
The FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.lr3nF`) against their promise: within
`2^N` ulp, with no axiom.

On a positive normal `x` the fast path is within `2^N` ulp (`lr3nFast_spec`); elsewhere the
result is the fallback's, the FMA-free `p0`, which keeps the ends and is within 1 ulp
(`Mathri.Log2.lr64G_spec`).
-/
module

public import Mathri.Log2.F64.P3.NoFma.Core
public import Mathri.Log2.F64.PnSpec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

/-- **`log2_p3` without FMA** as a program, around a fallback `f0` (`p0`): within `2^p` ulp, with
no axiom. -/
theorem lr3nFn_log2 {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst true P Q c c0 φ p) (hA : P.addA = false) (hc0l : 1 / 2 ≤ |c0|)
    (hacc : 71 / 10 / 2 ^ 53 + 151 / 100 * φ * baseLUp true ≤ 2 ^ p / 2 ^ 53) {f0 : Mathri.IR.Fn1D}
    (hs : Log2Spec64 f0.run 0) (name : String) : Log2Spec64 (lr3nFn P Q f0.body name).run p := by
  rw [show (lr3nFn P Q f0.body name).run = lr3nF P Q f0.run from
    funext (lr3nFn_run P Q (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lr64G_spec (b2 := true) (p := p) (fast := lr3nFast P Q) (slow := f0.run)
    (fun _ hx hn => lr3nFast_spec hI (by rw [hA]; rfl) hc0l hacc hx hn)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log2
