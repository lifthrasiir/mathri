/-
`mathri_erfc_in` without FMA, the strict enclosure of the binary64 `erfc`: the rows of `mathri_erfc_cr`'s
first stage with the neighbour test (`Mathri.Erfc.erfcRowInFn`), and the program of
`Mathri.Erfc.F64.IN.Gen` as the slow path, which alone needs the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erfc.F64.IN.Gen
public import Mathri.Erfc.F64.IN.Row.Fn
public import Mathri.Erfc.F64.Row.Cert

@[expose] public section

namespace Mathri.Erfc.F64.IN.Row.NoFma

open Mathri.Erfc Mathri.Erfc.F64.Row

/-- `mathri_erfc_in` without FMA. -/
def erfc_inNoFma : CertifiedErfcIn where
  fn := erfcRowInFn false Data.T IN.Gen.fn "erfc_in_nf_full" "mathri_erfc_in"
  theorem_ := "Mathri.Erfc.F64.IN.Row.NoFma.erfc_inNoFma"
  sound := erfcRowInFn_spec false Cert.ok IN.Gen.erfc_inNoFma.sound _ _

end Mathri.Erfc.F64.IN.Row.NoFma
