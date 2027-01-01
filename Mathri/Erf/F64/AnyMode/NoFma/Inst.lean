/-
The binary64 `erf` without FMA outside round-to-nearest, in the caller's mode: `mathri_erf_cr` first tries
`Mathri.Erf.erfNfDirFn` (`altDir`, `Mathri.AltDir64`), and `mathri_erf_in` runs `Mathri.Erf.erfNfInFn` (`inAny`).
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Spec
public import Mathri.Erf.F64.AnyMode.NoFma.Cert
public import Mathri.Erf.F64.Row.Data
public import Mathri.Erf.Promise
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Erf.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Erf Mathri.F64 FloatLib.Floats

theorem rows_ok : NfRowsOK false F64.Row.Data.T :=
  ⟨Cert.cells, 8, 100, 16, 1 / 2 ^ 66, Cert.z⟩

/-- The fast path of `mathri_erf_cr`. -/
def dirFn : Fn1D := erfNfDirFn false F64.Row.Data.T "mathri_erf_cr_any"

/-- The fast path of `mathri_erf_cr` without FMA in the directed modes, on `2^-1022 ≤ |x| < 2^1024`. -/
def altDir : AltDir64 where
  func := "erf"
  F := .mk FloatLib.Numerics.erf
  alt := dirFn
  lo := BitVec.ofNat 64 nfMin
  bound := 0x7ff0000000000000#64
  -- from `2^-30` on `mathri_erf_cr` does not change the rounding mode either
  worth := 0x3e10000000000000#64
  anyMode := fun m hm x hx hl _ => by
    rw [dirFn, erfNfDirFn_runM, Erased.out_mk]
    refine nfDir_ok rows_ok hm hx ?_
    unfold alt64Cond at hl
    rw [word64_abs_toNat, show (BitVec.ofNat 64 nfMin).toNat = nfMin from rfl] at hl
    exact not_lt.1 hl
  theorem_ := "Mathri.Erf.F64.AnyMode.NoFma.Inst.altDir"

set_option compiler.extract_closed false in
/-- The program of `mathri_erf_in` without FMA. -/
def inFn : Fn1DI := erfNfInFn false F64.Row.Data.T "mathri_erf_in"

theorem inFn_spec (m : Mode) : ErfSpec64In (inFn.runM m) := by
  rw [show inFn.runM m = nfInM false m F64.Row.Data.T from funext fun x => erfNfInFn_runM false m _ _ x]
  exact nfIn_ok rows_ok m

/-- `mathri_erf_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := erfIn
  onRun f := ErfSpec64In f
  promise_iff f := by
    show ErfSpec64In f.run ↔ ErfSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Erf.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Erf.F64.AnyMode.NoFma.Inst.inFn_spec"

end Mathri.Erf.F64.AnyMode.NoFma.Inst
