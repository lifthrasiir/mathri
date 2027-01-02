/-
The binary64 `cos` with FMA outside round-to-nearest, in the caller's mode on every finite `x`: every
`mathri_cos_pN` runs `ahFn` (`Mathri.AltMode64`), `mathri_cos_cr` first tries `ahCRFn` (`Mathri.AltDir64`), and
`inAny` is the interval version (`Mathri.AnyModeIn`).
-/
module

public import Mathri.Sin.F64.AnyMode.MidFn
public import Mathri.Sin.F64.AnyMode.FullV
public import Mathri.Cos.F64.AnyMode.FullSpec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Cos.F64.P0.Gen
public import Mathri.Cos.F64.P2.Gen
public import Mathri.Cos.F64.P9.Gen
public import Mathri.Cos.F64.P26.Gen
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Cos.F64.AnyMode.Inst

open Mathri.IR Mathri.Sin Mathri.Cos Mathri.Sin.F64.TableData

/-- `c` with the faithful `ahFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedCos64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨cos, fun g => fun | .cr => CosSpec64CR g | .p n => CosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofCos c, ahFn T.ws true true name, wAnInf,
    fun m hm => cos_alt64_of hp c.sound hm fun hd x hc => by
      rw [ahFn_runM]; exact ⟨anInf_cond hc, ahCos_spec T_ok d1TabCR_ok hd (anInf_cond hc)⟩, thm⟩

/-- The same with the sum `h + l` alone, for a program of 4 ulps or more. -/
def altSum (c : CertifiedCos64) (hp : 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨cos, fun g => fun | .cr => CosSpec64CR g | .p n => CosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofCos c, ahFn T.ws true false name, wAnInf,
    fun m hm => cos_alt64_le hp c.sound hm fun hd x hc => by
      rw [ahFn_runM]; exact ⟨anInf_cond hc, ahCos_sum T_ok d1TabCR_ok m (anInf_cond hc)⟩, thm⟩

def p0 : AltMode64 := alt P0.Gen.certified (by decide) "mathri_cos_p0_any" "Mathri.Cos.F64.AnyMode.Inst.p0"
def p2 : AltMode64 := altSum P2.Gen.certified (by decide) "mathri_cos_p2_any" "Mathri.Cos.F64.AnyMode.Inst.p2"
def p9 : AltMode64 := altSum P9.Gen.certified (by decide) "mathri_cos_p9_any" "Mathri.Cos.F64.AnyMode.Inst.p9"
def p26 : AltMode64 :=
  altSum P26.Gen.certified (by decide) "mathri_cos_p26_any" "Mathri.Cos.F64.AnyMode.Inst.p26"

/-- `mathri_cos_cr` in the directed modes, on every finite `x` but `±0`. -/
def altDir : AltDir64 where
  func := "cos"
  F := .mk Real.cos
  alt := ahCRFn T.ws true "mathri_cos_cr_any"
  lo := 1#64
  bound := wAnInf
  anyMode := fun m hm x hx hl _ => by
    rw [ahCRFn_runM, Erased.out_mk]
    exact ahCosCR_spec T_ok d1TabCR_ok hm hx hl
  theorem_ := "Mathri.Cos.F64.AnyMode.Inst.altDir"
  spmd := some ⟨ahCRVFn T.ws true "mathri_cos_cr_any", fun m hm x hx hl _ => by
    rw [ahCRVFn_runM, Erased.out_mk]
    exact ahCosCR_spec T_ok d1TabCR_ok hm hx hl⟩

set_option compiler.extract_closed false in
/-- `mathri_cos_in` in the caller's mode, with the second kernel of `Mathri.Sin.F64.AnyMode.MidFn`. -/
def inFn : Fn1DI := cosInFnM (ahHLIR T.ws 64#32) wAhE "cos_in_stage2"
  (midHLIR T.ws true "trig64_any_stage2" "trig64_any_red" ahRedIR 64#32 (v# 0)) wMidE "mathri_cos_in"

theorem inFn_spec (m : Mode) : CosSpec64In (inFn.runM m) :=
  cosInM_spec m (ahHLIR_evalM T.ws 64#32 m)
    (fun x => midHLIR_evalM T.ws true _ _ 64#32 (v# 0) m _ _ rfl (ahRedIR_evalM m x))
    (ahCos_near T_ok d1TabCR_ok m)
    (midCos_near T_ok d1TabCR_ok m) _ _

/-- `mathri_cos_in` with FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := cosIn
  onRun f := CosSpec64In f
  promise_iff f := by
    show CosSpec64In f.run ↔ CosSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Cos.F64.AnyMode.Inst.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Cos.F64.AnyMode.Inst.inFn_spec"

end Mathri.Cos.F64.AnyMode.Inst
