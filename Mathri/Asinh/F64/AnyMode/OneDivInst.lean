/-
The one-division programs (`Mathri.Asinh.F64.AnyMode.OneDivFn`) as the programs that `asinh`, `acosh` and
`atanh` of binary64 run with FMA in round-down, round-up and round-toward-zero: one faithful program for every
`_pN` (`Mathri.AltMode64`), and one with a rounding test for `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AsinhInst
public import Mathri.Asinh.F64.AnyMode.AcoshInst
public import Mathri.Asinh.F64.AnyMode.AtanhInst
public import Mathri.Asinh.F64.AnyMode.OneDivSpec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.OneDivInst

open Mathri Mathri.Asinh Mathri.F64

/-- `mathri_asinh_p0`. -/
def asinh_p0 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P0.Gen.asinh_p0,
    odAsFn "mathri_asinh_p0_any", wOdBig,
    fun m hm => AsinhInst.asinh_alt64_spec (b := wOdBig) (by decide) le_rfl Asinh.F64.P0.Gen.asinh_p0.sound
      (odAs_spec _) (odAs_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.asinh_p0"⟩

/-- `mathri_asinh_p1`. -/
def asinh_p1 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P1.Inst.asinh_p1,
    odAsFn "mathri_asinh_p1_any", wOdBig,
    fun m hm => AsinhInst.asinh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P1.Inst.asinh_p1.sound
      (odAs_spec _) (odAs_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.asinh_p1"⟩

/-- `mathri_asinh_p3`. -/
def asinh_p3 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P3.Gen.asinh_p3,
    odAsFn "mathri_asinh_p3_any", wOdBig,
    fun m hm => AsinhInst.asinh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P3.Gen.asinh_p3.sound
      (odAs_spec _) (odAs_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.asinh_p3"⟩

/-- `mathri_asinh_p26`. -/
def asinh_p26 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P26.Inst.asinh_p26,
    odAsFn "mathri_asinh_p26_any", wOdBig,
    fun m hm => AsinhInst.asinh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P26.Inst.asinh_p26.sound
      (odAs_spec _) (odAs_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.asinh_p26"⟩

/-- `mathri_acosh_p0`. -/
def acosh_p0 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P0.Gen.acosh_p0,
    odAcFn "mathri_acosh_p0_any", wOdBig,
    fun m hm => AcoshInst.acosh_alt64_spec (b := wOdBig) (by decide) le_rfl Asinh.F64.P0.Gen.acosh_p0.sound
      (odAc_spec _) (odAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.acosh_p0"⟩

/-- `mathri_acosh_p1`. -/
def acosh_p1 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P1.Inst.acosh_p1,
    odAcFn "mathri_acosh_p1_any", wOdBig,
    fun m hm => AcoshInst.acosh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P1.Inst.acosh_p1.sound
      (odAc_spec _) (odAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.acosh_p1"⟩

/-- `mathri_acosh_p3`. -/
def acosh_p3 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P3.Gen.acosh_p3,
    odAcFn "mathri_acosh_p3_any", wOdBig,
    fun m hm => AcoshInst.acosh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P3.Gen.acosh_p3.sound
      (odAc_spec _) (odAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.acosh_p3"⟩

/-- `mathri_acosh_p26`. -/
def acosh_p26 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P26.Inst.acosh_p26,
    odAcFn "mathri_acosh_p26_any", wOdBig,
    fun m hm => AcoshInst.acosh_alt64_spec (b := wOdBig) (by decide) (by decide) Asinh.F64.P26.Inst.acosh_p26.sound
      (odAc_spec _) (odAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.acosh_p26"⟩

/-- `mathri_atanh_p0`. -/
def atanh_p0 : AltMode64 :=
  ⟨atanh, AtanhInst.atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P0.Gen.atanh_p0,
    odAtFn "mathri_atanh_p0_any", AtanhInst.wAtanhAny,
    fun m hm => AtanhInst.atanh_alt64_spec le_rfl Asinh.F64.P0.Gen.atanh_p0.sound
      (odAt_spec _) (odAt_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.atanh_p0"⟩

/-- `mathri_atanh_p1`. -/
def atanh_p1 : AltMode64 :=
  ⟨atanh, AtanhInst.atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P1.Inst.atanh_p1,
    odAtFn "mathri_atanh_p1_any", AtanhInst.wAtanhAny,
    fun m hm => AtanhInst.atanh_alt64_spec (by decide) Asinh.F64.P1.Inst.atanh_p1.sound
      (odAt_spec _) (odAt_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.atanh_p1"⟩

/-- `mathri_atanh_p2`. -/
def atanh_p2 : AltMode64 :=
  ⟨atanh, AtanhInst.atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P2.Gen.atanh_p2,
    odAtFn "mathri_atanh_p2_any", AtanhInst.wAtanhAny,
    fun m hm => AtanhInst.atanh_alt64_spec (by decide) Asinh.F64.P2.Gen.atanh_p2.sound
      (odAt_spec _) (odAt_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.atanh_p2"⟩

/-- `mathri_atanh_p26`. -/
def atanh_p26 : AltMode64 :=
  ⟨atanh, AtanhInst.atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P26.Gen.atanh_p26,
    odAtFn "mathri_atanh_p26_any", AtanhInst.wAtanhAny,
    fun m hm => AtanhInst.atanh_alt64_spec (by decide) Asinh.F64.P26.Gen.atanh_p26.sound
      (odAt_spec _) (odAt_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.OneDivInst.atanh_p26"⟩

/-- `mathri_asinh_cr`. -/
def asinh_cr : AltDir64 where
  func := "asinh"
  F := .mk Real.arsinh
  alt := odAsCrFn "mathri_asinh_cr_any"
  lo := 0x0030000000000000#64
  bound := wOdBig
  anyMode := fun m hm x hx hlo hb => by
    unfold alt64Cond at hlo hb
    rw [show _ = _ from sp64_absW x] at hlo hb
    rw [odAsCrFn_runM, Erased.out_mk]
    exact odAsCr_spec hm hx (not_lt.1 hlo) hb
  theorem_ := "In the directed modes mathri_asinh_cr returns the correctly rounded value or NaN \
    for 2^-1020 <= |x| < 2^1022."

/-- `mathri_acosh_cr`. -/
def acosh_cr : AltDir64 where
  func := "acosh"
  F := .mk Real.arcosh
  alt := odAcCrFn "mathri_acosh_cr_any"
  lo := 0x3ff0001000000000#64
  bound := wOdBig
  anyMode := fun m _ x hx hlo hb => by
    unfold alt64Cond at hlo hb
    rw [show _ = _ from sp64_absW x] at hlo hb
    rw [odAcCrFn_runM, Erased.out_mk]
    exact odAcCr_spec m hx (le_trans (by decide) (not_lt.1 hlo)) hb
  theorem_ := "In the directed modes mathri_acosh_cr returns the correctly rounded value or NaN \
    for 1 + 2^-16 <= x < 2^1022."

/-- `mathri_atanh_cr`. -/
def atanh_cr : AltDir64 where
  func := "atanh"
  F := .mk Real.artanh
  alt := odAtCrFn "mathri_atanh_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x3ff0000000000000#64
  anyMode := fun m hm x hx hlo hb => by
    unfold alt64Cond at hlo hb
    rw [show _ = _ from sp64_absW x] at hlo hb
    rw [odAtCrFn_runM, Erased.out_mk]
    exact odAtCr_spec hm hx (not_lt.1 hlo) hb
  theorem_ := "In the directed modes mathri_atanh_cr returns the correctly rounded value or NaN \
    for 2^-1020 <= |x| < 1."

end Mathri.Asinh.F64.AnyMode.OneDivInst
