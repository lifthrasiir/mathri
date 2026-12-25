/-
`mathri_gelu_p5` (docs/gelu.md): the binary64 `gelu x = x·Φ(x)` within `2^5` ulp, with no axiom
(`Mathri.Special.Gelu.F64.geluD_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Gelu.F64.P5.Spec
public import Mathri.Special.Gelu.Promise

@[expose] public section

namespace Mathri.Special.Gelu.F64.P5.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_gelu_p5`. -/
def fn : Mathri.IR.Fn1D :=
  ⟨"mathri_gelu_p5", geluIR T512 F32.Data.words Mathri.Erfc.F64.Data.words⟩

/-- Within `2^5` ulp. -/
def p5 : CertifiedGelu where
  fn := fn
  p := 5
  theorem_ := "Mathri.Special.Gelu.F64.P5.Gen.p5"
  sound := by
    rw [show fn.run = geluD T512 F32.Data.words Mathri.Erfc.F64.Data.words .nearest from
      funext fun x => (fn.runM_nearest x).symm.trans (geluIR_runM T512 _ _ _ .nearest x)]
    exact geluD_spec

end Mathri.Special.Gelu.F64.P5.Gen
