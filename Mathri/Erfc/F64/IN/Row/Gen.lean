/-
`mathri_erfc_in` with FMA, the strict enclosure of the binary64 `erfc`: the rows of `mathri_erfc_cr`'s
first stage with the neighbour test (`Mathri.Erfc.erfcRowInFn`), and the program of
`Mathri.Erfc.F64.IN.GenFma` as the slow path, which alone needs the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erfc.F64.IN.GenFma
public import Mathri.Erfc.F64.IN.Row.Fn
public import Mathri.Erfc.F64.Row.Cert

@[expose] public section

namespace Mathri.Erfc.F64.IN.Row.Gen

open Mathri.Erfc Mathri.Erfc.F64.Row

/-- `mathri_erfc_in` with FMA. -/
def erfc_in : CertifiedErfcIn where
  fn := erfcRowInFn true Data.T GenFma.fn "erfc_in_full" "mathri_erfc_in"
  theorem_ := "Mathri.Erfc.F64.IN.Row.Gen.erfc_in"
  sound := erfcRowInFn_spec true Cert.ok GenFma.erfc_in.sound _ _

end Mathri.Erfc.F64.IN.Row.Gen
