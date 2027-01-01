/-
`mathri_{sin,cos,tan}pif_p0`, faithful in every rounding mode with no axiom: what the programs for round-to-nearest
run in the other modes, in scalar code on targets with FMA. The row kernels in the caller's mode, each rounded to 24
bits to nearest before the conversion (`Mathri.Pi.F32.AnyRow.P0Spec`), with the programs of
`Mathri.Pi.F32.P0.Inst` in the slow path.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.P0.Inst
import Mathri.Pi.F32.AnyRow.P0Spec

@[expose] public section

namespace Mathri.Pi.F32.P0.AnyInst

open Mathri.Pi Mathri.Pi.AnyRow

def sinpif_fn : Mathri.IR.Fn1 :=
  ⟨"mathri_sinpif_p0", arIR .sin (.any 6 3) kSin0 true none (hiOf .sin) P0.Inst.sinpif_p0.fn "sinpif_p0_any_slow"⟩

/-- **`mathri_sinpif_p0` is faithful in every rounding mode.** -/
theorem sinpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .sin (sinpif_fn.runM m) (some 0) := by
  have h : sinpif_fn.runM m = arG .sin (.any 6 3) kSin0 true none (hiOf .sin) m (P0.Inst.sinpif_p0.fn.runM m) :=
    funext fun x => arIR_evalM m _ _ _ _ _ _ _ _ x
  rw [h]
  exact sinG (Q := Q0) (any_sRed_sin m) (P0.Inst.sinpif_p0_any m) (sin_main_p0 (any_sRed_sin m)) (sin_tiny_p0 m)

def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any"
  sound := (funext sinpif_fn.runM_nearest : sinpif_fn.runM .nearest = sinpif_fn.run) ▸ sinpif_p0_any .nearest

def cospif_fn : Mathri.IR.Fn1 :=
  ⟨"mathri_cospif_p0", arIR .cos (.anyO 6 3 32#32) kSin0 true none (hiOf .cos) P0.Inst.cospif_p0.fn "cospif_p0_any_slow"⟩

/-- **`mathri_cospif_p0` is faithful in every rounding mode.** -/
theorem cospif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .cos (cospif_fn.runM m) (some 0) := by
  have h : cospif_fn.runM m = arG .cos (.anyO 6 3 32#32) kSin0 true none (hiOf .cos) m (P0.Inst.cospif_p0.fn.runM m) :=
    funext fun x => arIR_evalM m _ _ _ _ _ _ _ _ x
  rw [h]
  exact cosG (Q := Q0) (any_sRed_cos m) (P0.Inst.cospif_p0_any m) (acc_one _ rfl) (cos_main_p0 (any_sRed_cos m)) (cos_tiny_p0 m)

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any"
  sound := (funext cospif_fn.runM_nearest : cospif_fn.runM .nearest = cospif_fn.run) ▸ cospif_p0_any .nearest

def tanpif_fn : Mathri.IR.Fn1 :=
  ⟨"mathri_tanpif_p0", arIR .tan (.any 7 2) kTan0 true none (hiOf .tan) P0.Inst.tanpif_p0.fn "tanpif_p0_any_slow"⟩

/-- **`mathri_tanpif_p0` is faithful in every rounding mode.** -/
theorem tanpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .tan (tanpif_fn.runM m) (some 0) := by
  have h : tanpif_fn.runM m = arG .tan (.any 7 2) kTan0 true none (hiOf .tan) m (P0.Inst.tanpif_p0.fn.runM m) :=
    funext fun x => arIR_evalM m _ _ _ _ _ _ _ _ x
  rw [h]
  exact tanG (Q := Q0) (any_tRed m) (P0.Inst.tanpif_p0_any m) (tan_main_p0 (any_tRed m)) (tan_tiny_p0 m)

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any"
  sound := (funext tanpif_fn.runM_nearest : tanpif_fn.runM .nearest = tanpif_fn.run) ▸ tanpif_p0_any .nearest

end Mathri.Pi.F32.P0.AnyInst
