/-
The binary64 `erfc` without FMA outside round-to-nearest, in the caller's mode (docs/erfc.md): the pN
programs' entries for the directed modes (`altP0`, `altP5`, `Mathri.AltMode64`), and `mathri_erfc_in` trying
`Mathri.Erfc.nfcInFn` (`tryIn`, `Mathri.TryIn`).
-/
module

public import Mathri.Erfc.F64.Alt
public import Mathri.Erfc.F64.AnyMode.NoFma.Spec
public import Mathri.Erfc.F64.AnyMode.NoFma.Cert
public import Mathri.Erfc.F64.AnyMode.NoFma.TailSpec
public import Mathri.Erfc.F64.P0.Row.NoFma
public import Mathri.Erfc.F64.P5.Row.NoFma
public import Mathri.Erfc.Promise
public import Mathri.Promise.TryIn

@[expose] public section

namespace Mathri.Erfc.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Erfc Mathri.F64 FloatLib.Floats

/-- `mathri_erfc_p0` without FMA in the directed modes, on every finite `x`. -/
def altP0 : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc P0.Row.NoFma.p0,
    ntFn (c64Fn true Erf.F64.Data.words Data.words "") "mathri_erfc_p0_any",
    0x7ff0000000000000#64, fun m hm => nt_alt64_spec P0.Row.NoFma.p0.sound (by decide) _ hm
      (alt64_of P0.Row.NoFma.p0.sound (erfc_alt64_spec "" _ m hm)), "Mathri.Erfc.F64.AnyMode.NoFma.Inst.altP0"⟩

/-- `mathri_erfc_p5` without FMA in the directed modes, on every finite `x`. -/
def altP5 : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc P5.Row.NoFma.p5,
    ntFn (c64QFn true true Erf.F64.P4.Data.words Data.words "") "mathri_erfc_p5_any",
    0x7ff0000000000000#64, fun m hm => nt_alt64_spec P5.Row.NoFma.p5.sound (by decide) _ hm
      (alt64_of P5.Row.NoFma.p5.sound (erfcQ_alt64_spec true "" _ m hm)), "Mathri.Erfc.F64.AnyMode.NoFma.Inst.altP5"⟩

set_option compiler.extract_closed false in
/-- The program of the caller's mode that `mathri_erfc_in` tries. -/
def inFn : Fn1DI := nfcInFn F64.Row.Data.T "mathri_erfc_in"

theorem inFn_orElse (m : Mode) (f : Binary64 → Binary64 × Binary64) (hf : ErfcSpec64In f) :
    ErfcSpec64In (InKind.orElse .f64 (inFn.runM m) f) := by
  rw [show inFn.runM m = nfcInM m F64.Row.Data.T from funext fun x => nfcInFn_runM m _ _ x]
  exact nfcIn_orElse Cert.rows_ok m hf

/-- `mathri_erfc_in` without FMA tries `inFn` in the directed modes. -/
def tryIn : TryIn where
  F := erfcIn
  onRun f := ErfcSpec64In f
  promise_iff f := by
    show ErfcSpec64In f.run ↔ ErfcSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  anyMode := inFn_orElse
  theorem_ := "Mathri.Erfc.F64.AnyMode.NoFma.Inst.inFn_orElse"

end Mathri.Erfc.F64.AnyMode.NoFma.Inst
