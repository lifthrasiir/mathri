/-
A binary32 `atan2f` program in binary32 arithmetic, run in round-to-nearest only, with a program
proved in every rounding mode in the other modes (`Mathri.AltMode32Of2`, `MATHRI_RM_ALT`), as
`Mathri.Atan.atanf_alt` and `Mathri.Atan.altAtanf` for `atanf`.
-/
module

public import Mathri.Atan2.Promise
public import Mathri.Promise.Alt2

@[expose] public section

namespace Mathri.Atan2

/-- `c` in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode when `c0` keeps
its own, at least as strong, in every mode. -/
theorem atan2f_alt (c c0 : CertifiedAtan2f) (h0 : ∀ m : IR.Mode, Atan2Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Atan2Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn2.runAlt_nearest]; exact c.sound
  · rw [IR.Fn2.runAlt_ne _ _ h]
    exact ⟨fun y x hy hx hy0 hx0 => F32.close_mono ((h0 m).1 y x hy hx hy0 hx0) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32Of2`). -/
def altAtan2f (c c0 : CertifiedAtan2f) (h0 : ∀ m : IR.Mode, Atan2Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, Atan2Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32Of2 :=
  ⟨atan2f, atan2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtan2f c, anyAtan2f c0 h0 thm0, h,
    thm⟩

end Mathri.Atan2
