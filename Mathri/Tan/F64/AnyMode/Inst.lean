/-
The binary64 `tan` with FMA outside round-to-nearest, in the caller's mode on every finite `x`:
`mathri_tan_p0` runs `tanWFn`, `_p2` `tanWNearFn`, `_p10` and `_p27` `tanLowFn` (`Mathri.AltMode64`), and `mathri_tan_cr` first
tries `tanWCRFn` (`Mathri.AltDir64`). On the Apple M4 `mathri_tan_in` runs `inAny` (`Mathri.Registry.altInsOn`).
-/
module

public import Mathri.Tan.F64.AnyMode.WideSpec
public import Mathri.Tan.F64.AnyMode.Low
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.P0.Gen
public import Mathri.Tan.F64.P0.GenSpmd
public import Mathri.Tan.F64.P2.Gen
public import Mathri.Tan.F64.P2.GenSpmd
public import Mathri.Tan.F64.P10.Gen
public import Mathri.Tan.F64.P10.GenSpmd
public import Mathri.Tan.F64.P27.Gen
public import Mathri.Tan.F64.P27.GenSpmd
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Tan.F64.AnyMode.Inst

open Mathri.IR Mathri.Tan Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `tanWFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedTan64) (hp : 0 ≤ c.p) (vec : Bool) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanWFn vec T.ws name, wAnInf,
    fun m hm => tanW_alt64_spec vec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

/-- `c`, `p ≥ 2`, with `tanWNearFn` outside round-to-nearest. -/
def altNear (c : CertifiedTan64) (hp : 2 ≤ c.p) (vec : Bool) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanWNearFn vec T.ws name, wAnInf,
    fun m hm => tanWNear_alt64_spec vec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

/-- `c`, `p ≥ 10`, with `tanLowFn` outside round-to-nearest. -/
def altLow (c : CertifiedTan64) (hp : 10 ≤ c.p) (vec : Bool) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanLowFn vec T.ws name, wAnInf,
    fun m hm => tanLow_alt64_spec vec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

def p0 : AltMode64 :=
  alt P0.Gen.certified (by decide) false "mathri_tan_p0_any" "Mathri.Tan.F64.AnyMode.Inst.p0"
def p2 : AltMode64 :=
  altNear P2.Gen.certified (by decide) false "mathri_tan_p2_any" "Mathri.Tan.F64.AnyMode.Inst.p2"
def p10 : AltMode64 :=
  altLow P10.Gen.certified (by decide) false "mathri_tan_p10_any" "Mathri.Tan.F64.AnyMode.Inst.p10"
def p27 : AltMode64 :=
  altLow P27.Gen.certified (by decide) false "mathri_tan_p27_any" "Mathri.Tan.F64.AnyMode.Inst.p27"

/-! The same for the programs of the SPMD versions, with Payne–Hanek in binary64. -/

def p0v : AltMode64 :=
  alt P0.GenSpmd.certified (by decide) true "mathri_tan_p0_spmd_any" "Mathri.Tan.F64.AnyMode.Inst.p0v"
def p2v : AltMode64 :=
  altNear P2.GenSpmd.certified (by decide) true "mathri_tan_p2_spmd_any" "Mathri.Tan.F64.AnyMode.Inst.p2v"
def p10v : AltMode64 :=
  altLow P10.GenSpmd.certified (by decide) true "mathri_tan_p10_spmd_any" "Mathri.Tan.F64.AnyMode.Inst.p10v"
def p27v : AltMode64 :=
  altLow P27.GenSpmd.certified (by decide) true "mathri_tan_p27_spmd_any" "Mathri.Tan.F64.AnyMode.Inst.p27v"

/-- `mathri_tan_cr` in the directed modes on `2^-1020 ≤ |x| < 2^1024`. -/
def altDir : AltDir64 where
  func := "tan"
  F := .mk Real.tan
  alt := tanWCRFn false T.ws "mathri_tan_cr_any"
  lo := wTanNfLo
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [tanWCRFn_runM, Erased.out_mk]
    exact tanWCR_spec false T_ok d1TabCR_ok T_rot hm hx hl
  theorem_ := "Mathri.Tan.F64.AnyMode.Inst.altDir"
  spmd := some ⟨tanWCRFn true T.ws "mathri_tan_cr_any", fun m hm x hx hl _ => by
    rw [tanWCRFn_runM, Erased.out_mk]
    exact tanWCR_spec true T_ok d1TabCR_ok T_rot hm hx hl⟩

theorem inFn_spec (m : Mode) : TanSpec64In ((tanInFnM (tanWQTIR true T.ws) wTanWE "mathri_tan_in").runM m) :=
  tanWIn_spec true T_ok d1TabCR_ok T_rot "mathri_tan_in" m

/-- `mathri_tan_in` with FMA in every rounding mode (axiom `Mathri.TMD.tan_in_tmd`). -/
def inAny : AnyModeIn where
  F := tanIn
  onRun f := TanSpec64In f
  promise_iff f := by
    show TanSpec64In f.run ↔ TanSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := tanInFnM (tanWQTIR true T.ws) wTanWE "mathri_tan_in"
  implThm := "Mathri.Tan.F64.AnyMode.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Tan.F64.AnyMode.Inst.inFn_spec"

end Mathri.Tan.F64.AnyMode.Inst
