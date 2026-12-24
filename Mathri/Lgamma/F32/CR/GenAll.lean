/-
`mathri_lgammaf_cr_all`: the program of `Mathri.Lgamma.F32.CR.Gen`, for tests and measurements. `mathri_lgammaf_cr`
with FMA (`Mathri.Lgamma.F32.CR.Estrin.Gen`) runs it outside its cells and outside round-to-nearest.
-/
module

public import Mathri.Lgamma.F32.CR.Gen
public import Mathri.Lgamma.Promise

@[expose] public section

namespace Mathri.Lgamma.F32.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Lgamma.CertifiedLgammafCR where
  fn := ⟨"mathri_lgammaf_cr_all", Gen.fn.body⟩
  theorem_ := "Mathri.Lgamma.F32.CR.GenAll.cr"
  sound := Gen.cr.sound

end Mathri.Lgamma.F32.CR.GenAll
