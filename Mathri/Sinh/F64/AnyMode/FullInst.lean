/-
The entries of `Mathri.Registry.altModes64` of the `sinh`, `cosh` and `tanh` programs with FMA
(`Mathri.Sinh.F64.QuickInst`): outside round-to-nearest they run the programs of every input of
`Mathri.Sinh.F64.AnyMode.Full`, and never change the mode.
-/
module

public import Mathri.Sinh.F64.AnyMode.FullSinh
public import Mathri.Sinh.F64.AnyMode.FullCosh
public import Mathri.Sinh.F64.AnyMode.FullTanh
public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.QuickInst
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.FullInst

open Mathri.Sinh Mathri.IR Mathri.F64 Mathri.Sinh.F64.AnyMode.Inst Mathri.Sinh.F64.AnyMode.TanhInst

private theorem lt700 {x : FloatLib.Floats.Binary64} (hx : Fin64 x) (h : aw x < 0x4085e00000000000) :
    |val x| < 700 := by
  have := (word_cmp hx (c := 0x4085e00000000000) (by norm_num)).1 h
  rwa [show wordAbs 0x4085e00000000000 = 700 by unfold wordAbs; norm_num] at this

/-- `sinh` on every input, printed as `name`. -/
def sinhAll (name : String) : Fn1D := sinhFull 0x4085e00000000000 (anySinh name) name

theorem sinhAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    SinhSpec64 ((sinhAll name).runM m) 0 :=
  sinhFull_spec name (by decide) (fun m hm x hx _ h => anySinh_spec name m hm x hx (lt700 hx h)) m hm

/-- `cosh` on every input, printed as `name`. -/
def coshAll (name : String) : Fn1D := coshFull 0x4085e00000000000 (anyCosh name) name

theorem coshAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CoshSpec64 ((coshAll name).runM m) 0 :=
  coshFull_spec name (by decide) (fun m hm x hx _ h => anyCosh_spec name m hm x hx (lt700 hx h)) m hm

/-- `tanh` on every input, printed as `name`. -/
def tanhAll (name : String) : Fn1D := tanhFull (anyTanh name) name

theorem tanhAll_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    TanhSpec64 ((tanhAll name).runM m) 0 :=
  tanhFull_spec name (fun m hm x hx _ h => anyTanh_spec name m hm x hx h) m hm

/-- The entry of a `pN` of `sinh`, `p ≥ 0`: `g` outside round-to-nearest. -/
def ofSinhAll (c : CertifiedSinh) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → SinhSpec64 (g.runM m) 0) (thm : String) : AltMode64 :=
  ⟨sinh, Inst.sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh c, g, wEvery64,
    runAlt64_every (P := fun f => SinhSpec64 f c.p) c.sound fun m hm =>
      ⟨fun x hx h => close_mono ((hg m hm).1 x hx h) hp, (hg m hm).2⟩, thm⟩

/-- The same for `cosh`. -/
def ofCoshAll (c : CertifiedCosh) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → CoshSpec64 (g.runM m) 0) (thm : String) : AltMode64 :=
  ⟨cosh, Inst.coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh c, g, wEvery64,
    runAlt64_every (P := fun f => CoshSpec64 f c.p) c.sound fun m hm =>
      ⟨fun x hx h => close_mono ((hg m hm).1 x hx h) hp, (hg m hm).2⟩, thm⟩

/-- The same for `tanh`. -/
def ofTanhAll (c : CertifiedTanh) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → TanhSpec64 (g.runM m) 0) (thm : String) : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh c, g, wEvery64,
    runAlt64_every (P := fun f => TanhSpec64 f c.p) c.sound fun m hm =>
      ⟨fun x hx => close_mono ((hg m hm).1 x hx) hp, (hg m hm).2⟩, thm⟩

def sinh_p0 : AltMode64 := ofSinhAll Sinh.F64.QuickInst.sinhP0 (by decide) (sinhAll "mathri_sinh_p0_any")
  (sinhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.sinh_p0"
def sinh_p5 : AltMode64 := ofSinhAll Sinh.F64.QuickInst.sinhP5 (by decide) (sinhAll "mathri_sinh_p5_any")
  (sinhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.sinh_p5"
def cosh_p0 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP0 (by decide) (coshAll "mathri_cosh_p0_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.cosh_p0"
def cosh_p2 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP2 (by decide) (coshAll "mathri_cosh_p2_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.cosh_p2"
def cosh_p5 : AltMode64 := ofCoshAll Sinh.F64.QuickInst.coshP5 (by decide) (coshAll "mathri_cosh_p5_any")
  (coshAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.cosh_p5"
def tanh_p0 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP0 (by decide) (tanhAll "mathri_tanh_p0_any")
  (tanhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.tanh_p0"
def tanh_p2 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP2 (by decide) (tanhAll "mathri_tanh_p2_tab_any")
  (tanhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.tanh_p2"

end Mathri.Sinh.F64.AnyMode.FullInst
