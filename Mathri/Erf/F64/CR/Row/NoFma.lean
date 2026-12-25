/-
`mathri_erf_cr` without FMA (docs/erf.md): to nearest a first stage of 96 rows for `2^-30 ≤ |x| < 95.5/16`,
whose accepted results are proved without an axiom; a rejected `x`, every other one and the other modes
take the program of `Mathri.Erf.F64.CR.Gen`, on `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.CR.Row.Spec
public import Mathri.Erf.F64.Row.Cert
public import Mathri.Erf.F64.CR.Gen

@[expose] public section

namespace Mathri.Erf.F64.CR.Row.NoFma

open Mathri.Erf Mathri.F64
open Mathri.Erf.F64.Row

/-- `mathri_erf_cr`, without FMA. -/
def fn : Mathri.IR.Fn1D := erfRowFn false Data.T "erf_cr_nf_slow" "erf_cr_nf_dir" CR.Gen.fn "mathri_erf_cr"

/-- **`mathri_erf_cr` without FMA rounds `erf x` in every rounding mode `m`**, on the axiom
`Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x)
    (h0 : FloatLib.Numerics.erf (val x) ≠ 0) :
    IsRound m (FloatLib.Numerics.erf (val x)) (fn.runM m x) :=
  erfRow_isRound false Cert.ok CR.Gen.isRound _ _ _ m hx h0

/-- `mathri_erf_cr` without FMA in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfCR where
  fn := fn
  theorem_ := "Mathri.Erf.F64.CR.Row.NoFma.cr"
  sound := erfRow_spec false Cert.ok CR.Gen.cr.sound _ _ _
  noFail := erfRowFn_noFail false _ _ _ _ CR.Gen.cr.noFail

end Mathri.Erf.F64.CR.Row.NoFma
