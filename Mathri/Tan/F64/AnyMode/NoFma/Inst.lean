/-
The binary64 `tan` without FMA outside round-to-nearest, in the caller's mode: every `mathri_tan_pN` runs
`tanNfFn` (`Mathri.AltMode64`), `mathri_tan_in` the interval version `inAny` (`Mathri.Registry.altInsNoFma`),
and `mathri_tan_cr` first tries `tanNfCRFn` (`altDir`, `Mathri.AltDir64`).
-/
module

public import Mathri.Tan.F64.AnyMode.NoFma.Spec
public import Mathri.Tan.F64.AnyMode.NoFma.Quick
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Tan.F64.P0.NoFma
public import Mathri.Tan.F64.P2.NoFma
public import Mathri.Tan.F64.P10.NoFma
public import Mathri.Tan.F64.P27.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Tan.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Tan Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `tanNfFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedTan64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanNfFn T.ws name, wAnInf,
    fun m hm => tanNf_alt64_spec hp c.sound T_ok d1TabCR_ok name m hm, thm⟩

def p0 : AltMode64 :=
  alt P0.NoFma.certified (by decide) "mathri_tan_p0_any" "Mathri.Tan.F64.AnyMode.NoFma.Inst.p0"
def p2 : AltMode64 :=
  alt P2.NoFma.certified (by decide) "mathri_tan_p2_any" "Mathri.Tan.F64.AnyMode.NoFma.Inst.p2"
/-- `c`, `p ≥ 5`, with `tanNfQuickFn` outside round-to-nearest. -/
def altQuick (c : CertifiedTan64) (hp : 5 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanNfQuickFn T.ws name, wAnInf,
    fun m hm => tanNfQ_alt64_spec hp c.sound T_ok d1TabCR_ok name m hm, thm⟩

def p10 : AltMode64 :=
  altQuick P10.NoFma.certified (by decide) "mathri_tan_p10_any" "Mathri.Tan.F64.AnyMode.NoFma.Inst.p10"
def p27 : AltMode64 :=
  altQuick P27.NoFma.certified (by decide) "mathri_tan_p27_any" "Mathri.Tan.F64.AnyMode.NoFma.Inst.p27"

/-- The fast path of `mathri_tan_cr` without FMA in the directed modes, on `2^-1020 ≤ |x| < 2^1024`. -/
def altDir : AltDir64 where
  func := "tan"
  F := .mk Real.tan
  alt := tanNfCRFn T.ws "mathri_tan_cr_any"
  lo := wTanNfLo
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [tanNfCRFn_runM, Erased.out_mk]
    exact tanNfCR_spec T_ok d1TabCR_ok hm hx hl
  theorem_ := "Mathri.Tan.F64.AnyMode.NoFma.Inst.altDir"

set_option compiler.extract_closed false in
/-- The program of `mathri_tan_in` without FMA. -/
def inFn : Fn1DI := tanInFnM (tanNfQTIR T.ws) wTanE "mathri_tan_in"

theorem inFn_spec (m : Mode) : TanSpec64In (inFn.runM m) :=
  tanNfIn_spec T_ok d1TabCR_ok "mathri_tan_in" m

/-- `mathri_tan_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := tanIn
  onRun f := TanSpec64In f
  promise_iff f := by
    show TanSpec64In f.run ↔ TanSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Tan.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Tan.F64.AnyMode.NoFma.Inst.inFn_spec"

end Mathri.Tan.F64.AnyMode.NoFma.Inst
