/-
Entries of `Mathri.Registry.altModes64` from programs of every input (`Mathri.Sinh.F64.AnyMode.Full`),
which never change the mode: for `sinh`, `cosh` and `tanh` in general (`ofSinhAll`, `ofCoshAll`,
`ofTanhAll`), and those of `tanh` with FMA; those of `sinh` and `cosh` are in `HypInst.lean`.
-/
module

public import Mathri.Sinh.F64.AnyMode.FullSinh
public import Mathri.Sinh.F64.AnyMode.FullCosh
public import Mathri.Sinh.F64.AnyMode.FullTanh
public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.QuickInst

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.FullInst

open Mathri.Sinh Mathri.IR Mathri.F64 Mathri.Sinh.F64.AnyMode.Inst Mathri.Sinh.F64.AnyMode.TanhInst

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

def tanh_p0 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP0 (by decide) (tanhAll "mathri_tanh_p0_any")
  (tanhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.tanh_p0"
def tanh_p2 : AltMode64 := ofTanhAll Sinh.F64.QuickInst.tanhP2 (by decide) (tanhAll "mathri_tanh_p2_tab_any")
  (tanhAll_spec _) "Mathri.Sinh.F64.AnyMode.FullInst.tanh_p2"

end Mathri.Sinh.F64.AnyMode.FullInst
