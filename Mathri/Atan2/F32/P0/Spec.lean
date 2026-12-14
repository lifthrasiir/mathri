/-
The binary32 `atan2` `p0` programs are faithful in every rounding mode, with no axiom: around any
core of `Mathri.Atan.AtCoreOK` (`atan2fGB_p0`; the general case `Mathri.Atan2.a2fGenGM_cases`, the
shell that of the other programs), so `mathri_atan2f_p0` around the core with FMA
(`atan2fFnFma_p0`) and its FMA-free variant (`atan2fFnB_p0`).
-/
module

public import Mathri.Atan2.F32.P0.Kernel
public import Mathri.Atan2.F32.Spec

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (AtWords AtInst AtCoreOK atKFmaM_ok atKM_ok)

/-- **`atan2f` around a core of `AtCoreOK`, within an ulp in the mode `m`.** -/
private theorem atan2fGB_p0 (m : Mode) {K : Binary64 → Binary64} (hK : AtCoreOK K) :
    Atan2Spec32 (atan2fG (a2fGenGM m K)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨z, zf, ze, hz⟩ := a2fGenGM_cases m hK hx hy hx0 hy0
  obtain ⟨f, e, hu⟩ := shell_close _ hy hx hy0 hx0 zf hz
  refine ⟨f, ?_⟩
  rw [e, hu, zpow_zero, one_mul]
  exact ze

/-- **`mathri_atan2f_p0` in every rounding mode.** -/
theorem atan2fFnFma_p0 (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : Atan2Spec32 ((atan2fFnFma W name).runM m) 0 := by
  have h : (atan2fFnFma W name).runM m = atan2fG (a2fGenGM m (Mathri.Atan.atKFmaM m W)) :=
    funext fun y => funext fun x => atan2fFnFma_runM m W name y x
  rw [h]
  exact atan2fGB_p0 m (atKFmaM_ok m hI)

/-- **Its FMA-free variant in every rounding mode.** -/
theorem atan2fFnB_p0 (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : Atan2Spec32 ((atan2fFnB W name).runM m) 0 := by
  have h : (atan2fFnB W name).runM m = atan2fG (a2fGenGM m (Mathri.Atan.atKM m W)) :=
    funext fun y => funext fun x => atan2fFnB_runM m W name y x
  rw [h]
  exact atan2fGB_p0 m (atKM_ok m hI)

/-- A two-argument program faithful in every mode is in round-to-nearest. -/
theorem atan2f_rn {f : Fn2} (h : Atan2Spec32 (f.runM .nearest) 0) : Atan2Spec32 f.run 0 := by
  have e : f.run = f.runM .nearest := funext fun y => funext fun x => (Fn2.runM_nearest _ y x).symm
  rw [e]; exact h

end Mathri.Atan2
