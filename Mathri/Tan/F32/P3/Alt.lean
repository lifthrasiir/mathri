/-
A binary32 `tanf` program in binary32 arithmetic, run in round-to-nearest only, with a program of
`tanf` proved in every rounding mode in the other modes (`Mathri.AltMode32`, `MATHRI_RM_ALT`), as
`Mathri.Sin.sinf_alt` and `Mathri.Sin.altSinf` for `sinf`.
-/
module

public import Mathri.Tan.Promise

@[expose] public section

namespace Mathri.Tan

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem tanf_alt (c c0 : CertifiedTanFull) (h0 : ∀ m : IR.Mode, TanSpecFull (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : TanSpecFull (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altTanf (c c0 : CertifiedTanFull) (h0 : ∀ m : IR.Mode, TanSpecFull (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, TanSpecFull (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨tanf, tanfOn, fun _ a => by cases a <;> exact Iff.rfl, ofTanf c, anyTanf c0 h0 thm0, h, thm⟩

end Mathri.Tan
