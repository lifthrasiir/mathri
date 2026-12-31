/-
The binary64 `atan` without FMA outside round-to-nearest, in the caller's mode: the `_pN` programs run
`anfFn` on every finite input (`Mathri.AltMode64`), `_cr` first tries `anfCRFn` (`Mathri.AltDir64`), and
`atan_in` runs `anfInFn` on every input (`Mathri.AnyModeIn`).
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.In
public import Mathri.Atan.Promise
public import Mathri.Atan.F64.P0.XInst
public import Mathri.Atan.F64.P22.NoFma.Gen
public import Mathri.Atan.F64.P27.Inst
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Atan

/-- `c` with `anfFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedAtan) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨atan, fun g => fun | .cr => AtanSpec64CR g | .p n => AtanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan c, anfFn name, wAnfInf,
    fun m hm => atan_alt64_nf_spec hp c.sound name m hm, thm⟩

def atan_p0 : AltMode64 :=
  alt F64.P0.XInst.atan_p0NoFma (by decide) "mathri_atan_p0_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Inst.atan_p0"

def atan_p22 : AltMode64 :=
  alt F64.P22.NoFma.Gen.certified (by decide) "mathri_atan_p22_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Inst.atan_p22"

def atan_p27 : AltMode64 :=
  alt F64.P27.Inst.atan_p27NoFma (by decide) "mathri_atan_p27_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Inst.atan_p27"

/-- `mathri_atan_cr` without FMA in the directed modes on finite `|x| >= 2^-1020`. -/
def altDir : AltDir64 where
  func := "atan"
  F := .mk Real.arctan
  alt := anfCRFn "mathri_atan_cr_any_nf"
  lo := wAnfLo
  bound := wAnfInf
  anyMode := fun m hm x _ hl hc => by
    rw [anfCRFn_runM, Erased.out_mk]
    exact anfCR_spec hm (anf_inf_cond.1 hc) hl
  theorem_ := "Mathri.Atan.F64.AnyMode.NoFma.Inst.altDir"

/-- `mathri_atan_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := atanIn
  onRun f := AtanSpec64In f
  promise_iff f := by
    show AtanSpec64In f.run ↔ AtanSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := anfInFn "mathri_atan_in"
  implThm := "Mathri.Atan.anfIn_spec"
  anyMode := anfIn_spec "mathri_atan_in"
  theorem_ := "Mathri.Atan.anfIn_spec"

end Mathri.Atan.F64.AnyMode.NoFma.Inst
