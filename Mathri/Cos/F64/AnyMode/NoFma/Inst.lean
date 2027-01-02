/-
The binary64 `cos` without FMA outside round-to-nearest, in the caller's mode: every `mathri_cos_pN` runs
`anNfFn` (`Mathri.AltMode64`), `mathri_cos_in` the interval version `inAny` (`Mathri.Registry.altInsNoFma`), and
`mathri_cos_cr` first tries `anNfCRFn` (`altDir`, `Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Mid
public import Mathri.Cos.F64.AnyMode.NoFma.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Cos.F64.P0.NoFma
public import Mathri.Cos.F64.P2.NoFma
public import Mathri.Cos.F64.P9.NoFma
public import Mathri.Cos.F64.P26.NoFma
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Cos.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Cos Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `anNfFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedCos64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨cos, fun g => fun | .cr => CosSpec64CR g | .p n => CosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofCos c, anNfFn T.ws true name, wAnInf,
    fun m hm => cos_alt64_of hp c.sound hm fun hd x hc => by
      rw [anNfFn_runM]; exact ⟨anInf_cond hc, anNfCos_spec T_ok d1TabCR_ok hd (anInf_cond hc)⟩, thm⟩

def p0 : AltMode64 :=
  alt P0.NoFma.certified (by decide) "mathri_cos_p0_any" "Mathri.Cos.F64.AnyMode.NoFma.Inst.p0"
def p2 : AltMode64 :=
  alt P2.NoFma.certified (by decide) "mathri_cos_p2_any" "Mathri.Cos.F64.AnyMode.NoFma.Inst.p2"
def p9 : AltMode64 :=
  alt P9.NoFma.certified (by decide) "mathri_cos_p9_any" "Mathri.Cos.F64.AnyMode.NoFma.Inst.p9"
def p26 : AltMode64 :=
  alt P26.NoFma.certified (by decide) "mathri_cos_p26_any" "Mathri.Cos.F64.AnyMode.NoFma.Inst.p26"

/-- The fast path of `mathri_cos_cr` without FMA in the directed modes, on every finite `x` but `±0`. -/
def altDir : AltDir64 where
  func := "cos"
  F := .mk Real.cos
  alt := anNfCRFn T.ws true "mathri_cos_cr_any"
  lo := 1#64
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [anNfCRFn_runM, Erased.out_mk]
    exact anNfCosCR_spec T_ok d1TabCR_ok hm hx hl
  theorem_ := "Mathri.Cos.F64.AnyMode.NoFma.Inst.altDir"

set_option compiler.extract_closed false in
/-- The program of `mathri_cos_in` without FMA, with the second kernel of `Mathri.Sin.F64.AnyMode.MidFn`. -/
def inFn : Fn1DI := cosInFnM (anNfHLIR T.ws 64#32) wAnE "cos_in_nf_stage2"
  (midHLIR T.ws false "trig64_any_nf_stage2" "trig64_any_nf_red" nfRedMIR 64#32 (v# 0)) wMidE "mathri_cos_in"

theorem inFn_spec (m : Mode) : CosSpec64In (inFn.runM m) :=
  cosInM_spec m (anNfHLIR_evalM T.ws 64#32 m)
    (fun x => midHLIR_evalM T.ws false _ _ 64#32 (v# 0) m _ _ rfl (nfRedMIR_evalM m x))
    (anNfCos_near T_ok d1TabCR_ok m)
    (midNfCos_near T_ok d1TabCR_ok m) _ _

/-- `mathri_cos_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := cosIn
  onRun f := CosSpec64In f
  promise_iff f := by
    show CosSpec64In f.run ↔ CosSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Cos.F64.AnyMode.NoFma.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Cos.F64.AnyMode.NoFma.Inst.inFn_spec"

end Mathri.Cos.F64.AnyMode.NoFma.Inst
