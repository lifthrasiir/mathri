/-
`mathri_erfi_p5` (docs/erfi.md): the binary64 `erfi x = 2/√π·∫₀ˣ e^(t²) dt` within `2^5` ulp, with no
axiom (`Mathri.Special.Erfi.F64.erfiD_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Erfi.F64.P5.Spec
public import Mathri.Special.Erfi.Promise

@[expose] public section

namespace Mathri.Special.Erfi.F64.P5.Gen

open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_erfi_p5`. -/
def fn : Mathri.IR.Fn1D := ⟨"mathri_erfi_p5", erfiIR T512 F32.Data.smallQ F64.Data.words⟩

/-- Within `2^5` ulp. -/
def p5 : CertifiedErfi where
  fn := fn
  p := 5
  theorem_ := "Mathri.Special.Erfi.F64.P5.Gen.p5"
  sound := by
    rw [show fn.run = erfiD T512 F32.Data.smallQ F64.Data.words .nearest from
      funext fun x => (fn.runM_nearest x).symm.trans (erfiIR_runM T512 _ _ _ .nearest x)]
    exact erfiD_spec

end Mathri.Special.Erfi.F64.P5.Gen
