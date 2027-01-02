/-
The binary64 `sin` with FMA outside round-to-nearest, in the caller's mode on every finite `x`: every
`mathri_sin_pN` runs `ahFn` (`Mathri.AltMode64`), `mathri_sin_cr` first tries `ahCRFn` (`Mathri.AltDir64`), and
`inAny` is the interval version (`Mathri.AnyModeIn`).
-/
module

public import Mathri.Sin.F64.AnyMode.MidFn
public import Mathri.Sin.F64.AnyMode.FullSpec
public import Mathri.Sin.F64.AnyMode.FullV
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.F64.P0.Gen
public import Mathri.Sin.F64.P2.Gen
public import Mathri.Sin.F64.P9.Gen
public import Mathri.Sin.F64.P26.Gen
public import Mathri.Sin.F64.P29.GenF32
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Sin.F64.AnyMode.Inst

open Mathri.IR Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with the faithful `ahFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedSin64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨sin, fun g => fun | .cr => SinSpec64CR g | .p n => SinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofSin c, ahFn T.ws false true name, wAnInf,
    fun m hm => sin_alt64_of hp c.sound hm fun hd x hc => by
      rw [ahFn_runM]; exact ⟨anInf_cond hc, ahSin_spec T_ok d1TabCR_ok hd (anInf_cond hc)⟩, thm⟩

/-- The same with the sum `h + l` alone, for a program of 4 ulps or more. -/
def altSum (c : CertifiedSin64) (hp : 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨sin, fun g => fun | .cr => SinSpec64CR g | .p n => SinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofSin c, ahFn T.ws false false name, wAnInf,
    fun m hm => sin_alt64_le hp c.sound hm fun hd x hc => by
      rw [ahFn_runM]; exact ⟨anInf_cond hc, ahSin_sum T_ok d1TabCR_ok m (anInf_cond hc)⟩, thm⟩

def p0 : AltMode64 := alt P0.Gen.certified (by decide) "mathri_sin_p0_any" "Mathri.Sin.F64.AnyMode.Inst.p0"
def p2 : AltMode64 := altSum P2.Gen.certified (by decide) "mathri_sin_p2_any" "Mathri.Sin.F64.AnyMode.Inst.p2"
def p9 : AltMode64 := altSum P9.Gen.certified (by decide) "mathri_sin_p9_any" "Mathri.Sin.F64.AnyMode.Inst.p9"
def p26 : AltMode64 :=
  altSum P26.Gen.certified (by decide) "mathri_sin_p26_any" "Mathri.Sin.F64.AnyMode.Inst.p26"
def p29 : AltMode64 :=
  altSum P29.GenF32.certified (by decide) "mathri_sin_p29_f32_any" "Mathri.Sin.F64.AnyMode.Inst.p29"

/-- `mathri_sin_cr` in the directed modes, from `2^-1020` up. -/
def altDir : AltDir64 where
  func := "sin"
  F := .mk Real.sin
  alt := ahCRFn T.ws false "mathri_sin_cr_any"
  lo := 0x0030000000000000#64
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [ahCRFn_runM, Erased.out_mk]
    exact ahSinCR_spec T_ok d1TabCR_ok hm hx hl
  theorem_ := "Mathri.Sin.F64.AnyMode.Inst.altDir"
  spmd := some ⟨ahCRVFn T.ws false "mathri_sin_cr_any", fun m hm x hx hl _ => by
    rw [ahCRVFn_runM, Erased.out_mk]
    exact ahSinCR_spec T_ok d1TabCR_ok hm hx hl⟩

set_option compiler.extract_closed false in
/-- `mathri_sin_in` in the caller's mode, with the second kernel of `Mathri.Sin.F64.AnyMode.MidFn`. -/
def inFn : Fn1DI := sinInFnM (ahHLIR T.ws 0#32) wAhE "sin_in_stage2"
  (midHLIR T.ws true "trig64_any_stage2" "trig64_any_red" ahRedIR 0#32 (v# 0)) wMidE "mathri_sin_in"

theorem inFn_spec (m : Mode) : SinSpec64In (inFn.runM m) :=
  sinInM_spec m (ahHLIR_evalM T.ws 0#32 m)
    (fun x => midHLIR_evalM T.ws true _ _ 0#32 (v# 0) m _ _ rfl (ahRedIR_evalM m x))
    (fun hx hlo => ahSin_near T_ok d1TabCR_ok m hx (le_trans (by norm_num) hlo))
    (fun hx hlo => midSin_near T_ok d1TabCR_ok m hx (le_trans (by norm_num) hlo)) _ _

/-- `mathri_sin_in` with FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := sinIn
  onRun f := SinSpec64In f
  promise_iff f := by
    show SinSpec64In f.run ↔ SinSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Sin.F64.AnyMode.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Sin.F64.AnyMode.Inst.inFn_spec"

end Mathri.Sin.F64.AnyMode.Inst
