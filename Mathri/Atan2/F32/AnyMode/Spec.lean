/-
`mathri_atan2f_p0` (`Mathri.Atan2.atan2fFnW`) is faithful in every rounding mode
(`atan2fFnW_p0`), with no axiom, and so in round-to-nearest (`atan2fFnW_p0_rn`): the general case
gives the word of a binary32 within an ulp of the magnitude of `atan2`
(`Mathri.Atan2.F32.AnyMode.Kernel`), and the shell, words only, is that of the other programs
(`atan2fG_ends`, `shell_close`).
-/
module

public import Mathri.Atan2.F32.AnyMode.Kernel
public import Mathri.Atan2.F32.Spec

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (AtWords AtInst)

/-- **`atan2f` within an ulp in the mode `m`**, with no axiom. -/
private theorem atan2fGM_p0 (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) :
    Atan2Spec32 (atan2fG (a2fGenM m W)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨z, zf, ze, hz⟩ := a2fGenM_cases m hI hx hy hx0 hy0
  obtain ⟨f, e, hu⟩ := shell_close _ hy hx hy0 hx0 zf hz
  refine ⟨f, ?_⟩
  rw [e, hu, zpow_zero, one_mul]
  exact ze

/-- **`mathri_atan2f_p0` in every rounding mode.** -/
theorem atan2fFnW_p0 (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : Atan2Spec32 ((atan2fFnW W name).runM m) 0 := by
  have h : (atan2fFnW W name).runM m = atan2fG (a2fGenM m W) :=
    funext fun y => funext fun x => atan2fFnW_runM m W name y x
  rw [h]
  exact atan2fGM_p0 m hI

/-- The same in round-to-nearest. -/
theorem atan2fFnW_p0_rn {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : Atan2Spec32 (atan2fFnW W name).run 0 := by
  have h : (atan2fFnW W name).run = (atan2fFnW W name).runM .nearest :=
    funext fun y => funext fun x => (Fn2.runM_nearest _ y x).symm
  rw [h]
  exact atan2fFnW_p0 .nearest hI name

end Mathri.Atan2
