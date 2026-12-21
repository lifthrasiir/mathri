/-
`mathri_erfc_in` with FMA (docs/erfc.md): the program of `Mathri.Erfc.F64.IN.Gen` on the FMA kernel
of `erf` in the small path and the FMA products of `erfc_cr` in the big path
(`Mathri.Erfc.ecfcInFFn_spec`), on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erfc.F64.IN.Spec
public import Mathri.Erfc.F64.IN.Fma
public import Mathri.Erfc.F64.CR.Fma.Spec
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats

/-- **`mathri_erfc_in` with FMA** keeps its promise, on the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`. -/
theorem ecfcInFFn_spec : ErfcSpec64In ecfcInFFn.run :=
  ecfcIn_spec_of ecfcInFFn
    (csZ := fun x => csInZP (Erf.e64KerMF .nearest Erf.F64.Data.words x) x)
    (cfZ := cfInZG cfBigFM) (cfS := cfInSG cfBigFM)
    (fun hx h1 h2 hx7 => csInZP_ok hx h1 h2 hx7 (Erf.e64KerF_specLE .nearest hx h1 h2))
    (fun hx _ hA hp h1 h2 => cfInZG_ok cfBigFM_specS hx hA hp h1 h2) ecfcInFFn_run

end Mathri.Erfc

namespace Mathri.Erfc.F64.IN.GenFma

open Mathri.Erfc

/-- `mathri_erfc_in` with FMA. -/
def fn : Mathri.IR.Fn1DI := ecfcInFFn

/-- `mathri_erfc_in` with FMA. -/
def erfc_in : CertifiedErfcIn where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.IN.GenFma.erfc_in"
  sound := ecfcInFFn_spec

end Mathri.Erfc.F64.IN.GenFma
