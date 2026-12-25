/-
The entries of `Mathri.Registry.altModes64` of the `sinh`, `cosh` and `tanh` programs on tables: in the
directed modes they run the faithful programs of every mode of `Mathri.Sinh.F64.AnyMode.Inst` and
`TanhInst`, each under a name of its own.
-/
module

public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.P0.GenCosh
public import Mathri.Sinh.F64.P0.GenSinh
public import Mathri.Sinh.F64.P0.GenTanhTab
public import Mathri.Sinh.F64.P2.GenTanhTab
public import Mathri.Sinh.F64.P5.GenCosh
public import Mathri.Sinh.F64.P5.GenSinh

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.TabInst

open Mathri.Sinh Mathri.IR Mathri.Sinh.F64.AnyMode.Inst Mathri.Sinh.F64.AnyMode.TanhInst

/-- `mathri_sinh_p0`, `anySinh` (as `mathri_sinh_p0_any`) outside round-to-nearest. -/
def sinh_p0 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.P0.GenSinh.certified,
    Inst.anySinh "mathri_sinh_p0_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec le_rfl Sinh.F64.P0.GenSinh.certified.sound (Inst.anySinh_spec _) (Inst.anySinh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.sinh_p0"⟩

/-- `mathri_cosh_p0`, `anyCosh` (as `mathri_cosh_p0_any`) outside round-to-nearest. -/
def cosh_p0 : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.P0.GenCosh.certified,
    Inst.anyCosh "mathri_cosh_p0_any", wCoshAny,
    fun m hm => Inst.cosh_alt64_spec le_rfl Sinh.F64.P0.GenCosh.certified.sound (Inst.anyCosh_spec _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.cosh_p0"⟩

/-- `mathri_tanh_p0`, `anyTanh` (as `mathri_tanh_p0_any`) outside round-to-nearest. -/
def tanh_p0 : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.P0.GenTanhTab.certified,
    TanhInst.anyTanh "mathri_tanh_p0_any", wTanhAny,
    fun m hm => TanhInst.tanh_alt64_spec le_rfl Sinh.F64.P0.GenTanhTab.certified.sound (TanhInst.anyTanh_spec _) (TanhInst.anyTanh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.tanh_p0"⟩

/-- `mathri_sinh_p5`, `anySinh` (as `mathri_sinh_p5_any`) outside round-to-nearest. -/
def sinh_p5 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.P5.GenSinh.certified,
    Inst.anySinh "mathri_sinh_p5_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec (by decide) Sinh.F64.P5.GenSinh.certified.sound (Inst.anySinh_spec _) (Inst.anySinh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.sinh_p5"⟩

/-- `mathri_cosh_p5`, `anyCosh` (as `mathri_cosh_p5_any`) outside round-to-nearest. -/
def cosh_p5 : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.P5.GenCosh.certified,
    Inst.anyCosh "mathri_cosh_p5_any", wCoshAny,
    fun m hm => Inst.cosh_alt64_spec (by decide) Sinh.F64.P5.GenCosh.certified.sound (Inst.anyCosh_spec _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.cosh_p5"⟩

/-- `mathri_tanh_p2_tab`, `anyTanh` (as `mathri_tanh_p2_tab_any`) outside round-to-nearest. -/
def tanh_p2 : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.P2.GenTanhTab.certified,
    TanhInst.anyTanh "mathri_tanh_p2_tab_any", wTanhAny,
    fun m hm => TanhInst.tanh_alt64_spec (by decide) Sinh.F64.P2.GenTanhTab.certified.sound (TanhInst.anyTanh_spec _) (TanhInst.anyTanh_zero _)
      m hm,
    "Mathri.Sinh.F64.AnyMode.TabInst.tanh_p2"⟩

end Mathri.Sinh.F64.AnyMode.TabInst
