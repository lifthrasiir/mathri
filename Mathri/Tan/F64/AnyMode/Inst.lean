/-
The binary64 `tan` with FMA outside round-to-nearest, in the caller's mode on every finite `x`:
`mathri_tan_p0` runs `tanWFn`, `_p2` `tanWNearFn`, `_p10` and `_p27` `tanLowFn` (`Mathri.AltMode64`), and `mathri_tan_cr` first
tries `tanWCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Tan.F64.AnyMode.WideSpec
public import Mathri.Tan.F64.AnyMode.Low
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.P0.Gen
public import Mathri.Tan.F64.P2.Gen
public import Mathri.Tan.F64.P10.Gen
public import Mathri.Tan.F64.P27.Gen
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Tan.F64.AnyMode.Inst

open Mathri.IR Mathri.Tan Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `tanWFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedTan64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanWFn T.ws name, wAnInf,
    fun m hm => tanW_alt64_spec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

/-- `c`, `p ≥ 2`, with `tanWNearFn` outside round-to-nearest. -/
def altNear (c : CertifiedTan64) (hp : 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanWNearFn T.ws name, wAnInf,
    fun m hm => tanWNear_alt64_spec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

/-- `c`, `p ≥ 10`, with `tanLowFn` outside round-to-nearest. -/
def altLow (c : CertifiedTan64) (hp : 10 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanLowFn T.ws name, wAnInf,
    fun m hm => tanLow_alt64_spec hp c.sound T_ok d1TabCR_ok T_rot name m hm, thm⟩

def p0 : AltMode64 :=
  alt P0.Gen.certified (by decide) "mathri_tan_p0_any" "Mathri.Tan.F64.AnyMode.Inst.p0"
def p2 : AltMode64 :=
  altNear P2.Gen.certified (by decide) "mathri_tan_p2_any" "Mathri.Tan.F64.AnyMode.Inst.p2"
def p10 : AltMode64 :=
  altLow P10.Gen.certified (by decide) "mathri_tan_p10_any" "Mathri.Tan.F64.AnyMode.Inst.p10"
def p27 : AltMode64 :=
  altLow P27.Gen.certified (by decide) "mathri_tan_p27_any" "Mathri.Tan.F64.AnyMode.Inst.p27"

/-- `mathri_tan_cr` in the directed modes on `2^-1020 ≤ |x| < 2^1024`. -/
def altDir : AltDir64 where
  func := "tan"
  F := .mk Real.tan
  alt := tanWCRFn T.ws "mathri_tan_cr_any"
  lo := wTanNfLo
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [tanWCRFn_runM, Erased.out_mk]
    exact tanWCR_spec T_ok d1TabCR_ok T_rot hm hx hl
  theorem_ := "Mathri.Tan.F64.AnyMode.Inst.altDir"

end Mathri.Tan.F64.AnyMode.Inst
