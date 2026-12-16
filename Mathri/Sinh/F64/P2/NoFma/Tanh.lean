/-
The binary64 `tanh_p2` without FMA (`Mathri.Sinh.h2nTanhFn`) is within 4 ulp (`h2nTanhFn_spec`): on
`[2^-27, 9/16)` in magnitude the Padé approximant (`h2nThPade_spec`, 3 ulp), on `[9/16, 19)`
`1 - 2/(e^2a + 1)` with `exp_p1` without FMA (`h2nThExp_spec`, 4 ulp), through the FMA program's
shell (`Mathri.Sinh.h2TanhG_spec`); elsewhere `f0`, faithful.
-/
module

public import Mathri.Sinh.F64.P2.Tanh
public import Mathri.Sinh.F64.P2.NoFma.TanhExp
public import Mathri.Sinh.F64.P2.NoFma.TanhPade
import Mathri.Sinh.F64.P2.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

/-- **`tanh_p2` without FMA** is within 4 ulp, with `f0` faithful. -/
theorem h2nTanhFn_spec {W : H2Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    {p0 p1 p2 p3 d1 d2 d3 d4 : ℚ} (hI : Mathri.Exp.Ef64P1nInst W.V inv N l2l)
    (hT : H2ThInst W p0 p1 p2 p3 d1 d2 d3 d4) {f0 : Mathri.IR.Fn1D} (h0 : TanhSpec64 f0.run 0)
    (name : String) : TanhSpec64 (h2nTanhFn W f0 name).run 2 := by
  have e : (h2nTanhFn W f0 name).run = h2OddG w916B w19B (h2nThPadeF W) (h2nThExpF W) f0.run :=
    funext (h2nTanhFn_run W f0 name)
  rw [e]
  refine h2TanhG_spec (fun a fa a0 a1 => ?_) (fun a fa a0 a1 => ?_) h0
  · obtain ⟨f1, h1⟩ := h2nThPade_spec hT fa a0 a1
    exact ⟨f1, h1.trans (by have := h2_ulp_nonneg (Real.tanh (val a)); linarith only [this])⟩
  · exact h2nThExp_spec hI fa a0 a1

end Mathri.Sinh
