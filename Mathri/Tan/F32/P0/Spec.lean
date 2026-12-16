/-
`mathri_tanf_p0` (`tfFnG`) is faithful in every rounding mode, with no axiom, with any kernel `k`
with the rounding error of `Mathri.Sin.crK_roundM` (`tfFnG_faithful`): with FMA and without.
In the mode `m` the quotient is within `2^-45·|tan x| + 2·η·(1 + |tan x|)/|cos x|` of `tan x`
(`tfQGM_spec`), within the bound the shell `Mathri.Tan.tfFKM` asks for (`tf_ker`), and the
program is that shell around it (`Mathri.Tan.F32.P0.Shell`: within `2^-25·|tan x|`, the last
rounding within one ulp; `x` below `2^-12`).
-/
module

public import Mathri.Tan.F32.P0.Fn
public import Mathri.Tan.F32.P0.Shell

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The table kernel `k` has the bound of the shell. -/
theorem tf_ker (k : KerImpl) {P : CRTab} {W : CRWords} (hI : CRInst P W) :
    TanKer (fun m => tfQGM m (k.F m) W) := by
  intro m x K i hi t ht δ hδ0 hδ hT htT η hη hS hC hηC hηS
  obtain ⟨f, e⟩ := tfQGM_spec m (k.round m) hI hi ht hδ0 hδ hT htT hη hS hC hηC hηS
  refine ⟨f, e.trans ?_⟩
  have : 1 / 2 ^ 45 * |Real.tan x| ≤ 1 / 2 ^ 26 * |Real.tan x| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith only [this]

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem tfFnG_faithful (k : KerImpl) {P : CRTab} {W : CRWords} (hI : CRInst P W) (name : String)
    (m : Mode) : TanSpecFull ((tfFnG k W name).runM m) 0 := by
  have hrun : (tfFnG k W name).runM m = tfFKM m (fun m => tfQGM m (k.F m) W) W :=
    funext (tfFnG_runM m k W name)
  rw [hrun]
  exact tfFKM_faithful (tf_ker k hI) hI m

/-- The same in round-to-nearest. -/
theorem tfFnG_faithful_rn (k : KerImpl) {P : CRTab} {W : CRWords} (hI : CRInst P W)
    (name : String) : TanSpecFull (tfFnG k W name).run 0 := by
  have h := tfFnG_faithful k hI name .nearest
  rwa [show (tfFnG k W name).runM .nearest = (tfFnG k W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Tan