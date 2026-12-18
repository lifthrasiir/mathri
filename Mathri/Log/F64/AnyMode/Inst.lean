/-
`mathri_log_p0` outside round-to-nearest (`Mathri.AltMode64`): the faithful program of every mode
(`Mathri.Log.lnmFn`, printed as `mathri_log_p0_any`) runs on every input in the directed modes,
the ends included, with no change of mode; round-to-nearest keeps `p0`'s program. No FMA-free
variant: TwoProd without FMA is not exact in the directed modes.
-/
module

public import Mathri.Log.F64.AnyMode.Fn
public import Mathri.Log.F64.Inst
public import Mathri.Log.Promise
public import Mathri.Log2.F64.AnyMode.Inst

@[expose] public section

namespace Mathri.Log.F64.AnyMode.Inst

open Mathri.Log Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all lhOK)

/-- The program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lnmFn Log2.F64.Data.W name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    LogSpec64 ((any name).runM m) 0 :=
  lnmFn_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst lhOK name hm

/-- The promise of `mathri_log_<acc>`, of the function a program computes. -/
def logOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => LogSpec64CR g
  | .p n => LogSpec64 g n

/-- A program of `log` within `2^p` ulp, `p ≥ 0`, run as the faithful `g` outside
round-to-nearest (`Mathri.AltMode64`). -/
def altLog (c : CertifiedLog) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → LogSpec64 (g.runM m) 0)
    (thm : String) : AltMode64 :=
  ⟨log, logOn64, fun _ a => by cases a <;> exact Iff.rfl, ofLog c, g, wAll,
    fun m hm => alt64_all (P := (LogSpec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((hg m hm).1 x hx hl) hp, (hg m hm).2⟩) m hm,
    thm⟩

/-- `mathri_log_p0`, `any` (as `mathri_log_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altLog F64.Inst.p0 le_rfl (any "mathri_log_p0_any") (fun _ hm => any_spec _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p0"

end Mathri.Log.F64.AnyMode.Inst
