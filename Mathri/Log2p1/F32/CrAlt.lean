/-
`log2p1f` correctly rounded in every mode is faithful in every mode: `mathri_log2p1f_cr` with FMA
as a `p0` program proved in every mode (`Log2p1Spec32` at `0`). `mathri_log2p1f_p6` and `_p16` with
FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_log2p1f_p0`.
-/
module

public import Mathri.Log2p1.Promise
public import Mathri.Log2p1.F32.CR.LK.Gen
public import Mathri.Log2p1.F32.P6.Gen
public import Mathri.Log2p1.F32.P16.Gen
import Mathri.Log2p1.F32.P0.Spec
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Log2p1.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `log2p1f` correctly rounded in a mode is faithful. -/
theorem log2p1Spec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : Log2p1Spec32RM m f) :
    Log2p1Spec32 f 0 := by
  refine ⟨fun x hx hl h0 => ?_, h.2⟩
  have hmax : (130 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx hl h0) ((abs_log2p1_le hx hl).trans hmax)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_log2p1f_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def log2p1fFma : CertifiedLog2p1f where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    log2p1Spec32_of_RM (CR.LK.Gen.spec .nearest)

theorem log2p1fFma_any (m : Mathri.IR.Mode) : Log2p1Spec32 (log2p1fFma.fn.runM m) log2p1fFma.p :=
  log2p1Spec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem log2p1f_p6_any (m : Mathri.IR.Mode) :
    Log2p1Spec32 (P6.Gen.p6.fn.runAlt log2p1fFma.fn m) 6 :=
  log2p1f_alt P6.Gen.p6 log2p1fFma log2p1fFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log2p1f_p16_any (m : Mathri.IR.Mode) :
    Log2p1Spec32 (P16.Gen.p16.fn.runAlt log2p1fFma.fn m) 16 :=
  log2p1f_alt P16.Gen.p16 log2p1fFma log2p1fFma_any (show (0 : ℤ) ≤ 16 by decide) m


end Mathri.Log2p1.F32.CrAlt
