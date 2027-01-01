/-
The entry of `Mathri.Registry.altModes64` of `sinh_p2`, a work version: in the directed modes it runs the
faithful program of every mode of `Mathri.Sinh.F64.AnyMode.Inst` under a name of its own.
-/
module

public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.P2.Inst

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.P2Inst

open Mathri.Sinh Mathri.IR Mathri.Sinh.F64.AnyMode.Inst

/-- `mathri_sinh_p2`, `anySinh` (as `mathri_sinh_p2_any`) outside round-to-nearest. -/
def sinh_p2 : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.P2.Inst.sinh_p2,
    Inst.anySinh "mathri_sinh_p2_any", wCoshAny,
    fun m hm => Inst.sinh_alt64_spec (by decide) Sinh.F64.P2.Inst.sinh_p2.sound
      (Inst.anySinh_spec _) (Inst.anySinh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.P2Inst.sinh_p2"⟩

end Mathri.Sinh.F64.AnyMode.P2Inst
