/-
The binary64 `erf_cr` with FMA keeps its promise in every rounding mode `m`, like
`Mathri.Erf.ecr_round`: its kernel `e64KerMF` meets the bounds of `e64Ker_specLE`
(`e64KerF_LE`, `Mathri.Erf.KerLE`), the rest is `ecrMG_round` and its consequences. On the axiom
`Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.CR.Fma.Fn
public import Mathri.Erf.F64.CR.Spec
public import Mathri.Erf.F64.Fma.Kernel

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- The FMA kernel meets the bounds of the FMA-free one. -/
theorem e64KerF_LE : KerLE (fun m => e64KerMF m F64.Data.words) :=
  fun m _ hx h1 h2 => e64KerF_specLE m hx h1 h2

/-- **The directed modes**: `erf x` rounded in `m`, as `Mathri.CRMode64` asks. -/
theorem ecrF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) (ecrFFn.runM m x) :=
  ecrFn_isRound_of e64KerF_LE ecrFFn (fun m x => ecrFFn_runM m x) m hx h0

/-- **Round-to-nearest**: `erf x` correctly rounded, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem ecrF_spec : ErfSpec64CR ecrFFn.run :=
  ecrFn_spec_of e64KerF_LE ecrFFn (fun m x => ecrFFn_runM m x)

/-- **No run fails**, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem ecrF_noFail (x : Binary64) : ecrFFn.fails x = false :=
  ecrFn_noFail_of ecrFFn ecrFFn_fails x

end Mathri.Erf
