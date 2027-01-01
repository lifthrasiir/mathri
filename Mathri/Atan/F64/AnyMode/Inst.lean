/-
The binary64 `atan`, `asin` and `acos` outside round-to-nearest, in the caller's mode: `atan` on every
finite `x`, `asin` and `acos` for `|x| < 1`. The `_pN` programs with FMA run `amWFn`,
`asinFn` and `acosFn` (`Mathri.AltMode64`), and `_cr` first tries `amWCRFn`, `asinCRFn` or
`acosCRFn` (`Mathri.AltDir64`). For `2^-1020 ≤ |x| < 2^-27`, the `asin` fast path uses one step away from zero.
-/
module

public import Mathri.Atan.F64.AnyMode.Spec
public import Mathri.Atan.F64.AnyMode.WideSpec
public import Mathri.Atan.F64.AnyMode.ArcSpec
public import Mathri.Atan.Promise
public import Mathri.Atan.F64.P0.GeoInst
public import Mathri.Atan.F64.P22.Gen
public import Mathri.Atan.F64.P12.Inst
public import Mathri.Atan.F64.P27.Inst
public import Mathri.Atan.F64.P18.Gen
public import Mathri.Atan.F64.P19.Gen
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Tiny64
import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.Inst

open Mathri.IR Mathri.Atan

/-- `c` with `amWFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedAtan) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨atan, fun g => fun | .cr => AtanSpec64CR g | .p n => AtanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan c, amWFn name, wAnfInf,
    fun m hm => atan_altW_spec hp c.sound name m hm, thm⟩

def atan_p0 : AltMode64 :=
  alt F64.P0.GeoInst.atan_p0 (by decide) "mathri_atan_p0_any" "Mathri.Atan.F64.AnyMode.Inst.atan_p0"

def atan_p22 : AltMode64 :=
  alt F64.P22.Gen.certified (by decide) "mathri_atan_p22_any"
    "Mathri.Atan.F64.AnyMode.Inst.atan_p22"

def atan_p12 : AltMode64 :=
  alt F64.P12.Inst.atan_p12 (by decide) "mathri_atan_p12_any" "Mathri.Atan.F64.AnyMode.Inst.atan_p12"

def atan_p27 : AltMode64 :=
  alt F64.P27.Inst.atan_p27 (by decide) "mathri_atan_p27_any" "Mathri.Atan.F64.AnyMode.Inst.atan_p27"

/-- `mathri_atan_cr` in the directed modes on finite `|x| ≥ 2^-1020`. -/
def atanDir : AltDir64 where
  func := "atan"
  F := .mk Real.arctan
  alt := amWCRFn "mathri_atan_cr_any"
  lo := wAnfLo
  bound := wAnfInf
  anyMode := fun m hm x _ hl hc => by
    rw [amWCRFn_runM, Erased.out_mk]
    exact amWCR_spec hm (anf_inf_cond.1 hc) hl
  theorem_ := "Mathri.Atan.F64.AnyMode.Inst.atanDir"

/-- `c` with `asinFn`, printed as `name`, outside round-to-nearest. -/
def asinAlt (c : CertifiedAsin) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asin, fun g => fun | .cr => AsinSpec64CR g | .p n => AsinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsin c, asinFn name, wArHi,
    fun m hm => asin_alt64_spec hp c.sound name m hm, thm⟩

def asin_p0 : AltMode64 :=
  asinAlt F64.P0.GeoInst.asin_p0 (by decide) "mathri_asin_p0_any"
    "Mathri.Atan.F64.AnyMode.Inst.asin_p0"

def asin_p18 : AltMode64 :=
  asinAlt F64.P18.Gen.certified (by decide) "mathri_asin_p18_any"
    "Mathri.Atan.F64.AnyMode.Inst.asin_p18"

/-- `c` with `acosFn`, printed as `name`, outside round-to-nearest. -/
def acosAlt (c : CertifiedAcos) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acos, fun g => fun | .cr => AcosSpec64CR g | .p n => AcosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcos c, acosFn name, wArHi,
    fun m hm => acos_alt64_spec hp c.sound name m hm, thm⟩

def acos_p0 : AltMode64 :=
  acosAlt F64.P0.GeoInst.acos_p0 (by decide) "mathri_acos_p0_any"
    "Mathri.Atan.F64.AnyMode.Inst.acos_p0"

def acos_p19 : AltMode64 :=
  acosAlt F64.P19.Gen.certified (by decide) "mathri_acos_p19_any"
    "Mathri.Atan.F64.AnyMode.Inst.acos_p19"

/-- `mathri_asin_cr` in the directed modes on `2^-1020 ≤ |x| < 1`. -/
def asinDir : AltDir64 where
  func := "asin"
  F := .mk Real.arcsin
  alt := Mathri.F64.withTiny wAmLo true (asinCRFn "mathri_asin_cr_any")
  lo := 0x0030000000000000#64
  bound := wArHi
  anyMode := fun m hm x _ hl hc => by
    rw [Mathri.F64.withTiny_runM, Erased.out_mk]
    split_ifs with h
    · have t := anfAsinCR_spec hm hl hc
      have e : anfAsinCR m x = Mathri.F64.subStepM m true x := ite_eq_left h
      rwa [e] at t
    · rw [asinCRFn_runM]
      exact asinCR_spec m h hc
  theorem_ := "Mathri.Atan.F64.AnyMode.Inst.asinDir"

/-- `mathri_acos_cr` in the directed modes on `|x| < 1`. -/
def acosDir : AltDir64 where
  func := "acos"
  F := .mk Real.arccos
  alt := acosCRFn "mathri_acos_cr_any"
  lo := 0#64
  bound := wArHi
  anyMode := fun m _ x _ _ hc => by
    rw [acosCRFn_runM, Erased.out_mk]
    exact acosCR_spec m hc
  theorem_ := "Mathri.Atan.F64.AnyMode.Inst.acosDir"

end Mathri.Atan.F64.AnyMode.Inst
