/-
The binary64 `asin` and `acos` without FMA outside round-to-nearest, in the caller's mode: the `_pN`
programs run `anfAsinFn` and `anfAcosFn` on every finite input (`Mathri.AltMode64`), `_cr` first tries
`anfAsinCRFn` or `anfAcosCRFn` below `1` (`Mathri.AltDir64`), and `asin_in` and `acos_in` run
`anfAsinInFn` and `anfAcosInFn` on every input (`Mathri.AnyModeIn`).
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec
public import Mathri.Atan.F64.AnyMode.NoFma.ArcIn
public import Mathri.Atan.Promise
public import Mathri.Atan.F64.P0.NoFma.GeoInst
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P18.NoFma.Gen
public import Mathri.Atan.F64.P19.NoFma.Gen
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P26.Inst
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
import Mathri.Atan.F64.AnyMode.ArcSpec

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.ArcInst

open Mathri.IR Mathri.Atan

/-- `c` with `anfAsinFn`, printed as `name`, outside round-to-nearest. -/
def asinAlt (c : CertifiedAsin) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asin, fun g => fun | .cr => AsinSpec64CR g | .p n => AsinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsin c, anfAsinFn name, wAnfInf,
    fun m hm => asin_alt64_nf_spec hp c.sound name m hm, thm⟩

def asin_p0 : AltMode64 :=
  asinAlt F64.P0.NoFma.GeoInst.asin_p0 (by decide) "mathri_asin_p0_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asin_p0"

def asin_p2 : AltMode64 :=
  asinAlt F64.P2.Inst.asin_p2NoFma (by decide) "mathri_asin_p2_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asin_p2"

def asin_p10 : AltMode64 :=
  asinAlt F64.P10.Inst.asin_p10NoFma (by decide) "mathri_asin_p10_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asin_p10"

def asin_p18 : AltMode64 :=
  asinAlt F64.P18.NoFma.Gen.certified (by decide) "mathri_asin_p18_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asin_p18"

def asin_p26 : AltMode64 :=
  asinAlt F64.P26.Inst.asin_p26NoFma (by decide) "mathri_asin_p26_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asin_p26"

/-- `c` with `anfAcosFn`, printed as `name`, outside round-to-nearest. -/
def acosAlt (c : CertifiedAcos) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acos, fun g => fun | .cr => AcosSpec64CR g | .p n => AcosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcos c, anfAcosFn name, wAnfInf,
    fun m hm => acos_alt64_nf_spec hp c.sound name m hm, thm⟩

def acos_p0 : AltMode64 :=
  acosAlt F64.P0.NoFma.GeoInst.acos_p0 (by decide) "mathri_acos_p0_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.acos_p0"

def acos_p2 : AltMode64 :=
  acosAlt F64.P2.Inst.acos_p2NoFma (by decide) "mathri_acos_p2_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.acos_p2"

def acos_p19 : AltMode64 :=
  acosAlt F64.P19.NoFma.Gen.certified (by decide) "mathri_acos_p19_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.acos_p19"

def acos_p26 : AltMode64 :=
  acosAlt F64.P26.Inst.acos_p26NoFma (by decide) "mathri_acos_p26_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.acos_p26"

/-- `mathri_asin_cr` without FMA in the directed modes on `2^-1020 ≤ |x| < 1`. -/
def asinDir : AltDir64 where
  func := "asin"
  F := .mk Real.arcsin
  alt := anfAsinCRFn "mathri_asin_cr_any_nf"
  lo := wAnfLo
  bound := wArHi
  anyMode := fun m hm x _ hl hc => by
    rw [anfAsinCRFn_runM, Erased.out_mk]
    exact anfAsinCR_spec hm hl hc
  theorem_ := "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.asinDir"

/-- `mathri_acos_cr` without FMA in the directed modes on `|x| < 1`. -/
def acosDir : AltDir64 where
  func := "acos"
  F := .mk Real.arccos
  alt := anfAcosCRFn "mathri_acos_cr_any_nf"
  lo := 0#64
  bound := wArHi
  anyMode := fun m hm x _ _ hc => by
    rw [anfAcosCRFn_runM, Erased.out_mk]
    exact anfAcosCR_spec hm hc
  theorem_ := "Mathri.Atan.F64.AnyMode.NoFma.ArcInst.acosDir"

/-- `mathri_asin_in` without FMA in every rounding mode. -/
def asinInAny : AnyModeIn where
  F := asinIn
  onRun f := AsinSpec64In f
  promise_iff f := by
    show AsinSpec64In f.run ↔ AsinSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := anfAsinInFn "mathri_asin_in"
  implThm := "Mathri.Atan.anfAsinIn_spec"
  anyMode := anfAsinIn_spec "mathri_asin_in"
  theorem_ := "Mathri.Atan.anfAsinIn_spec"

/-- `mathri_acos_in` without FMA in every rounding mode. -/
def acosInAny : AnyModeIn where
  F := acosIn
  onRun f := AcosSpec64In f
  promise_iff f := by
    show AcosSpec64In f.run ↔ AcosSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := anfAcosInFn "mathri_acos_in"
  implThm := "Mathri.Atan.anfAcosIn_spec"
  anyMode := anfAcosIn_spec "mathri_acos_in"
  theorem_ := "Mathri.Atan.anfAcosIn_spec"

end Mathri.Atan.F64.AnyMode.NoFma.ArcInst
