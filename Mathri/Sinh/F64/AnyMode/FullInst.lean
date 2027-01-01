/-
Entries of `Mathri.Registry.altModes64` from programs of every input (`Mathri.Sinh.F64.AnyMode.Full`),
which never change the mode, for `sinh`, `cosh` and `tanh` in general (`ofSinhAll`, `ofCoshAll`,
`ofTanhAll`). The entries with FMA are in `HypInst.lean` and `TanhTabInst.lean`.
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
def ofTanhAll (c : CertifiedTanh) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → TanhSpec64 (g.runM m) c.p) (thm : String) : AltMode64 :=
  ⟨tanh, TanhInst.tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh c, g, wEvery64,
    runAlt64_every (P := fun f => TanhSpec64 f c.p) c.sound hg, thm⟩

end Mathri.Sinh.F64.AnyMode.FullInst
