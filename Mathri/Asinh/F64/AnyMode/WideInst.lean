/-
The FMA programs of asinh and acosh, widened where enough lanes share the
same logarithm in a directed rounding mode.
-/
module

public import Mathri.Asinh.F64.AnyMode.WideSpec

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.WideInst

open Mathri.Asinh

/-- Doubling a finite magnitude below this word is exact. -/
def bound : BitVec 64 := 0x7fe0000000000000#64

def acosh_p0 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P0.Gen.acosh_p0,
    wideAcFn Log2.F64.Data.W "mathri_acosh_p0_any", bound,
    fun m hm => AcoshInst.acosh_alt64_spec (b := bound) (by decide) le_rfl Asinh.F64.P0.Gen.acosh_p0.sound (wideAc_spec _)
      (wideAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.acosh_p0"⟩

def acosh_p1 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P1.Inst.acosh_p1,
    wideAcFn Log2.F64.Data.W "mathri_acosh_p1_any", bound,
    fun m hm => AcoshInst.acosh_alt64_spec (b := bound) (by decide) (by decide) Asinh.F64.P1.Inst.acosh_p1.sound (wideAc_spec _)
      (wideAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.acosh_p1"⟩

def acosh_p3 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P3.Gen.acosh_p3,
    wideAcFn Log2.F64.Data.W "mathri_acosh_p3_any", bound,
    fun m hm => AcoshInst.acosh_alt64_spec (b := bound) (by decide) (by decide) Asinh.F64.P3.Gen.acosh_p3.sound (wideAc_spec _)
      (wideAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.acosh_p3"⟩

def acosh_p26 : AltMode64 :=
  ⟨acosh, AcoshInst.acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P26.Inst.acosh_p26,
    wideAcFn Log2.F64.Data.W "mathri_acosh_p26_any", bound,
    fun m hm => AcoshInst.acosh_alt64_spec (b := bound) (by decide) (by decide) Asinh.F64.P26.Inst.acosh_p26.sound (wideAc_spec _)
      (wideAc_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.acosh_p26"⟩

def asinh_p0 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P0.Gen.asinh_p0,
    wideAsFn false Log2.F64.Data.W "mathri_asinh_p0_any", bound,
    fun m hm => AsinhInst.asinh_alt64_grade (q := lnGrade false) (b := bound) (by decide) (by decide) Asinh.F64.P0.Gen.asinh_p0.sound (wideAs_spec false _)
      (wideAs_zero false _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.asinh_p0"⟩

def asinh_p3 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P3.Gen.asinh_p3,
    wideAsFn true Log2.F64.Data.W "mathri_asinh_p3_any", bound,
    fun m hm => AsinhInst.asinh_alt64_grade (q := lnGrade true) (b := bound) (by decide) (by decide) Asinh.F64.P3.Gen.asinh_p3.sound (wideAs_spec true _)
      (wideAs_zero true _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.asinh_p3"⟩

def asinh_p26 : AltMode64 :=
  ⟨asinh, AsinhInst.asinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAsinh Asinh.F64.P26.Inst.asinh_p26,
    wideAsFn true Log2.F64.Data.W "mathri_asinh_p26_any", bound,
    fun m hm => AsinhInst.asinh_alt64_grade (q := lnGrade true) (b := bound) (by decide) (by decide) Asinh.F64.P26.Inst.asinh_p26.sound (wideAs_spec true _)
      (wideAs_zero true _) m hm,
    "Mathri.Asinh.F64.AnyMode.WideInst.asinh_p26"⟩

end Mathri.Asinh.F64.AnyMode.WideInst
