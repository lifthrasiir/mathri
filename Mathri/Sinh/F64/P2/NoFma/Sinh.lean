/-
The binary64 `sinh_p2` without FMA (`Mathri.Sinh.h2nSinhFn`) is within 4 ulp (`h2nSinhFn_spec`): on
`[2^-27, 1/2)` in magnitude the polynomial (`h2nShPoly_spec`, 2 ulp), on `[1/2, 26)` the kernel's
difference (`h2nSh_spec`, 4 ulp), through the FMA program's shell (`Mathri.Sinh.h2SinhG_spec`);
elsewhere `f0`, faithful.
-/
module

public import Mathri.Sinh.F64.P2.Sinh
public import Mathri.Sinh.F64.P2.NoFma.SinhExp
public import Mathri.Sinh.F64.P2.NoFma.SinhPoly

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

/-- **`sinh_p2` without FMA** is within 4 ulp, with `f0` faithful. -/
theorem h2nSinhFn_spec {W : H2Words} {inv : ℚ} {N : ℕ} {l2l c5 : ℚ}
    {s3 s5 s7 s9 s11 s13 : ℚ} (hI : H2nKerInst W inv N l2l c5)
    (hS : H2ShInst W s3 s5 s7 s9 s11 s13) {f0 : Mathri.IR.Fn1D} (h0 : SinhSpec64 f0.run 0)
    (name : String) : SinhSpec64 (h2nSinhFn W f0 name).run 2 := by
  have e : (h2nSinhFn W f0 name).run = h2OddG wHalfB w26B (h2nShPolyF W) (h2nShF W) f0.run :=
    funext (h2nSinhFn_run W f0 name)
  rw [e]
  refine h2SinhG_spec (fun a fa a0 a1 => ?_) (fun a fa a0 a1 => ?_) h0
  · obtain ⟨f1, h1⟩ := h2nShPoly_spec hS fa a0 a1
    exact ⟨f1, h1.trans (by have := h2_ulp_nonneg (Real.sinh (val a)); linarith only [this])⟩
  · exact h2nSh_spec hI fa a0 a1

end Mathri.Sinh
