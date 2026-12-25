/-
`mathri_silu_p3` (docs/silu.md): the binary64 `silu x = x/(1 + e^-x)` within `2^3` ulp, with no axiom
(`Mathri.Special.Silu.F64.siluD_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Silu.F64.P3.Spec
public import Mathri.Special.Silu.Promise

@[expose] public section

namespace Mathri.Special.Silu.F64.P3.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_silu_p3`. -/
def fn : Mathri.IR.Fn1D := ⟨"mathri_silu_p3", siluIR T512⟩

/-- Within `2^3` ulp. -/
def p3 : CertifiedSilu where
  fn := fn
  p := 3
  theorem_ := "Mathri.Special.Silu.F64.P3.Gen.p3"
  sound := by
    rw [show fn.run = siluD T512 .nearest from
      funext fun x => (fn.runM_nearest x).symm.trans (siluIR_runM T512 _ .nearest x)]
    exact siluD_spec

end Mathri.Special.Silu.F64.P3.Gen
