/-
`mathri_log10_p0`, `p2`, `p4`, `p20` and `p27` outside round-to-nearest (`Mathri.AltMode64`): the program of every mode
(`Mathri.Log10.lgmFn`, printed as `mathri_log10_p0_any`) runs on every input in the directed modes,
the ends included, with no change of mode; round-to-nearest keeps `p0`'s program. No FMA-free
variant: TwoProd without FMA is not exact in the directed modes.
-/
module

public import Mathri.Log10.F64.AnyMode.Fn
public import Mathri.Log10.F64.Inst
public import Mathri.Log10.F64.P0.Gen
public import Mathri.Log10.F64.P2.Gen
public import Mathri.Log10.F64.P20.Gen
public import Mathri.Log10.Promise
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log10.F64.P4.Gen
public import Mathri.Log10.F64.P27.Gen

@[expose] public section

namespace Mathri.Log10.F64.AnyMode.Inst

open Mathri.Log10 Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all lhOK)

/-- The program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lgmFn Log2.F64.Data.W name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10Spec64 ((any name).runM m) 0 :=
  lgmFn_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst lhOK name hm

/-- The promise of `mathri_log10_<acc>`, of the function a program computes. -/
def log10On64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log10Spec64CR g
  | .p n => Log10Spec64 g n

/-- A program of `log10` within `2^p` ulp, `p ≥ 0`, run as the faithful `g` outside
round-to-nearest (`Mathri.AltMode64`). -/
def altLog10 (c : CertifiedLog10) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → Log10Spec64 (g.runM m) 0)
    (thm : String) : AltMode64 :=
  ⟨log10, log10On64, fun _ a => by cases a <;> exact Iff.rfl, ofLog10 c, g, wAll,
    fun m hm => alt64_all (P := (Log10Spec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((hg m hm).1 x hx hl) hp, (hg m hm).2⟩) m hm,
    thm⟩

/-- `mathri_log10_p0`, `any` (as `mathri_log10_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altLog10 F64.P0.Gen.certified le_rfl (any "mathri_log10_p0_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p0"

/-- `mathri_log10_p4`, `any` (as `mathri_log10_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altLog10 F64.P4.Gen.p4 (by decide) (any "mathri_log10_p4_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p4"

/-- `mathri_log10_p27`, `any` (as `mathri_log10_p27_any`) outside round-to-nearest. -/
def p27 : AltMode64 :=
  altLog10 F64.P27.Gen.p27 (by decide) (any "mathri_log10_p27_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p27"

/-- `mathri_log10_p2`, `any` (as `mathri_log10_p2_any`) outside round-to-nearest. -/
def p2 : AltMode64 :=
  altLog10 F64.P2.Gen.certified (by decide) (any "mathri_log10_p2_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p2"

/-- `mathri_log10_p20`, `any` (as `mathri_log10_p20_any`) outside round-to-nearest. -/
def p20 : AltMode64 :=
  altLog10 F64.P20.Gen.certified (by decide) (any "mathri_log10_p20_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p20"

end Mathri.Log10.F64.AnyMode.Inst
