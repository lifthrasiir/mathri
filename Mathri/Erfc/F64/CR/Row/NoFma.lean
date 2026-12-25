/-
`mathri_erfc_cr` without FMA (docs/erfc.md): to nearest a first stage of 96 rows for `|x| ≥ 2^-60`,
`-95.5/16 < x < 32.5/16`, whose accepted results are proved without an axiom; a rejected `x`, every other
one and the other modes take the program of `Mathri.Erfc.F64.CR.Gen`, on `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erfc.F64.CR.Row.Spec
public import Mathri.Erfc.F64.Row.Cert
public import Mathri.Erfc.F64.CR.Gen

@[expose] public section

namespace Mathri.Erfc.F64.CR.Row.NoFma

open Mathri.Erfc Mathri.Erf Mathri.F64
open Mathri.Erfc.F64.Row

/-- `mathri_erfc_cr`, without FMA. -/
def fn : Mathri.IR.Fn1D := erfcRowFn false Data.T "erfc_cr_nf_slow" "erfc_cr_nf_dir" CR.Gen.fn "mathri_erfc_cr"

/-- **`mathri_erfc_cr` without FMA rounds `erfc x` in every rounding mode `m`**, on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x) :
    IsRound m (FloatLib.Numerics.erfc (val x)) (fn.runM m x) :=
  erfcRow_isRound false Cert.ok CR.Gen.isRound _ _ _ m hx

/-- `mathri_erfc_cr` without FMA in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfcCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.CR.Row.NoFma.cr"
  sound := erfcRow_spec false Cert.ok CR.Gen.cr.sound _ _ _
  noFail := erfcRowFn_noFail false _ _ _ _ CR.Gen.cr.noFail

end Mathri.Erfc.F64.CR.Row.NoFma
