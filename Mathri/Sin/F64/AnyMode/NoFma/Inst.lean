/-
The binary64 `sin` without FMA outside round-to-nearest, in the caller's mode: every `mathri_sin_pN` runs
`anNfFn` (`Mathri.AltMode64`), `mathri_sin_in` the interval version `inAny` (`Mathri.Registry.altInsNoFma`), and
`mathri_sin_cr` first tries `anNfCRFn` (`altDir`, `Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Mid
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.F64.P0.NoFma
public import Mathri.Sin.F64.P2.NoFma
public import Mathri.Sin.F64.P9.NoFma
public import Mathri.Sin.F64.P26.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Sin.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `anNfFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedSin64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨sin, fun g => fun | .cr => SinSpec64CR g | .p n => SinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofSin c, anNfFn T.ws false name, wAnInf,
    fun m hm => sin_alt64_of hp c.sound hm fun hd x hc => by
      rw [anNfFn_runM]; exact ⟨anInf_cond hc, anNfSin_spec T_ok d1TabCR_ok hd (anInf_cond hc)⟩, thm⟩

def p0 : AltMode64 :=
  alt P0.NoFma.certified (by decide) "mathri_sin_p0_any" "Mathri.Sin.F64.AnyMode.NoFma.Inst.p0"
def p2 : AltMode64 :=
  alt P2.NoFma.certified (by decide) "mathri_sin_p2_any" "Mathri.Sin.F64.AnyMode.NoFma.Inst.p2"
def p9 : AltMode64 :=
  alt P9.NoFma.certified (by decide) "mathri_sin_p9_any" "Mathri.Sin.F64.AnyMode.NoFma.Inst.p9"
def p26 : AltMode64 :=
  alt P26.NoFma.certified (by decide) "mathri_sin_p26_any" "Mathri.Sin.F64.AnyMode.NoFma.Inst.p26"

/-- The fast path of `mathri_sin_cr` without FMA in the directed modes, on `2^-1020 ≤ |x| < 2^1024`. -/
def altDir : AltDir64 where
  func := "sin"
  F := .mk Real.sin
  alt := anNfCRFn T.ws false "mathri_sin_cr_any"
  lo := 0x0030000000000000#64
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [anNfCRFn_runM, Erased.out_mk]
    exact anNfSinCR_spec T_ok d1TabCR_ok hm hx hl
  theorem_ := "Mathri.Sin.F64.AnyMode.NoFma.Inst.altDir"

set_option compiler.extract_closed false in
/-- The program of `mathri_sin_in` without FMA, with the second kernel of `Mathri.Sin.F64.AnyMode.MidFn`. -/
def inFn : Fn1DI := sinInFnM (anNfHLIR T.ws 0#32) wAnE "sin_in_nf_stage2"
  (midHLIR T.ws false "trig64_any_nf_stage2" "trig64_any_nf_red" nfRedMIR 0#32 (v# 0)) wMidE "mathri_sin_in"

theorem inFn_spec (m : Mode) : SinSpec64In (inFn.runM m) :=
  sinInM_spec m (anNfHLIR_evalM T.ws 0#32 m)
    (fun x => midHLIR_evalM T.ws false _ _ 0#32 (v# 0) m _ _ rfl (nfRedMIR_evalM m x))
    (fun hx hlo => anNfSin_near T_ok d1TabCR_ok m hx (le_trans (by norm_num) hlo))
    (fun hx hlo => midNfSin_near T_ok d1TabCR_ok m hx (le_trans (by norm_num) hlo)) _ _

/-- `mathri_sin_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := sinIn
  onRun f := SinSpec64In f
  promise_iff f := by
    show SinSpec64In f.run ↔ SinSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Sin.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Sin.F64.AnyMode.NoFma.Inst.inFn_spec"

end Mathri.Sin.F64.AnyMode.NoFma.Inst
