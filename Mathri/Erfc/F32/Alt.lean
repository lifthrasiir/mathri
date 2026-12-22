/-
A binary32 `erfcf` program in binary32 arithmetic, run in round-to-nearest only, with a program
proved in every rounding mode in the other modes (`Mathri.AltMode32`, `MATHRI_RM_ALT`), as
`Mathri.Erf.erff_alt` for `erff`.
-/
module

public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc

/-- `c` in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode when `c0` keeps
its own, at least as strong, in every mode. -/
theorem erfcf_alt (c c0 : CertifiedErfcf) (h0 : ∀ m : IR.Mode, ErfcSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : ErfcSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altErfcf (c c0 : CertifiedErfcf) (h0 : ∀ m : IR.Mode, ErfcSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, ErfcSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨erfcf, erfcfOn, fun _ a => by cases a <;> exact Iff.rfl, ofErfcf c, anyErfcf c0 h0 thm0, h,
    thm⟩

end Mathri.Erfc
