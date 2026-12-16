/-
`sinhf`, `coshf` and `tanhf` programs run in round-to-nearest and a faithful one elsewhere
(`Mathri.AltMode32`), as `Mathri.Exp.altExpf` for `expf`.
-/
module

public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem sinhf_alt (c c0 : CertifiedSinhf) (h0 : ∀ m : IR.Mode, SinhSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : SinhSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest. -/
def altSinhf (c c0 : CertifiedSinhf) (h0 : ∀ m : IR.Mode, SinhSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, SinhSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨sinhf, sinhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofSinhf c, anySinhf c0 h0 thm0, h, thm⟩

theorem coshf_alt (c c0 : CertifiedCoshf) (h0 : ∀ m : IR.Mode, CoshSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : CoshSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

def altCoshf (c c0 : CertifiedCoshf) (h0 : ∀ m : IR.Mode, CoshSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, CoshSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨coshf, coshfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCoshf c, anyCoshf c0 h0 thm0, h, thm⟩

theorem tanhf_alt (c c0 : CertifiedTanhf) (h0 : ∀ m : IR.Mode, TanhSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : TanhSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

def altTanhf (c c0 : CertifiedTanhf) (h0 : ∀ m : IR.Mode, TanhSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, TanhSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨tanhf, tanhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofTanhf c, anyTanhf c0 h0 thm0, h, thm⟩

end Mathri.Sinh
