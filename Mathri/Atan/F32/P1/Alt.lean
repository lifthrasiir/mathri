/-
A binary32 `asinf`, `acosf` or `atanf` program in binary32 arithmetic, run in round-to-nearest
only, with a program proved in every rounding mode in the other modes (`Mathri.AltMode32`,
`MATHRI_RM_ALT`), as `Mathri.Tan.tanf_alt` and `Mathri.Tan.altTanf` for `tanf`.
-/
module

public import Mathri.Atan.Promise

@[expose] public section

namespace Mathri.Atan

/-- `c` in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode when `c0` keeps
its own, at least as strong, in every mode. -/
theorem asinf_alt (c c0 : CertifiedAsinf) (h0 : ∀ m : IR.Mode, AsinSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AsinSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

theorem acosf_alt (c c0 : CertifiedAcosf) (h0 : ∀ m : IR.Mode, AcosSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AcosSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

theorem atanf_alt (c c0 : CertifiedAtanf) (h0 : ∀ m : IR.Mode, AtanSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : AtanSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altAsinf (c c0 : CertifiedAsinf) (h0 : ∀ m : IR.Mode, AsinSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AsinSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨asinf, asinfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinf c, anyAsinf c0 h0 thm0, h, thm⟩

def altAcosf (c c0 : CertifiedAcosf) (h0 : ∀ m : IR.Mode, AcosSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AcosSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨acosf, acosfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcosf c, anyAcosf c0 h0 thm0, h, thm⟩

def altAtanf (c c0 : CertifiedAtanf) (h0 : ∀ m : IR.Mode, AtanSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, AtanSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨atanf, atanfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtanf c, anyAtanf c0 h0 thm0, h, thm⟩

end Mathri.Atan
