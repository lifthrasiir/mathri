/-
The FMA-free `mathri_cbrt_cr` as a program within one ulp of `∛x` in every rounding mode (`any`): what
the tiers on the table (`Mathri.Cbrt.F64.tabFn`) run outside round-to-nearest (`Mathri.AltMode64`), and,
within one ulp in round-to-nearest (`near`), their slow path.
-/
module

public import Mathri.Cbrt.F64.CR.Spec
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Cbrt.F64.CR.Any

open Mathri Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem rpow (m : Mode) : Model.roundAt fmt ((2 : ℝ) ^ (342 : ℤ)) m = 2 ^ (342 : ℤ) :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 ⟨1, 342, by norm_num, by norm_num, by norm_num⟩) m

private theorem rneg (m : Mode) : Model.roundAt fmt (-(2 : ℝ) ^ (342 : ℤ)) m = -2 ^ (342 : ℤ) :=
  Model.roundAt_of_genericFormat fmt
    ((onGrid_iff _).2 ⟨-1, 342, by norm_num, by norm_num, by norm_num⟩) m

/-- **Within one ulp in every mode.** -/
theorem any_ulp (m : Mode) : CbrtSpec64 (Mathri.Cbrt.F64.fn.runM m) 0 := by
  obtain ⟨h1, h2⟩ := Mathri.Cbrt.F64.fn_spec m
  refine ⟨fun x hx => ?_, h2⟩
  rw [zpow_zero, one_mul]
  by_cases h0 : val x = 0
  · rw [h2.2.2.2 x hx h0, h0, cbrt_zero, sub_zero, abs_zero]
    exact ⟨hx, le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)⟩
  have hv : |cbrt (val x)| ≤ 2 ^ (342 : ℤ) := by
    rw [← cbrt_abs, ← cbrt_two_zpow_three 342]
    refine cbrt_le_cbrt ((abs_val_le_max hx).trans ?_)
    norm_num [posMax_eq]
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have r1 : Model.roundAt fmt (cbrt (val x)) m ≤ 2 ^ (342 : ℤ) := rpow m ▸ Model.roundAt_mono fmt v2 m
  have r2 : -2 ^ (342 : ℤ) ≤ Model.roundAt fmt (cbrt (val x)) m := rneg m ▸ Model.roundAt_mono fmt v1 m
  have hr : |Model.roundAt fmt (cbrt (val x)) m| ≤ maxR := by
    refine (abs_le.2 ⟨r2, r1⟩).trans ?_
    rw [maxR, posMax_eq]; norm_num
  have h := h1 x hx h0
  unfold IsRound at h
  rw [ite_eq_left hr] at h
  obtain ⟨hf, hy, -⟩ := h
  refine ⟨hf, ?_⟩
  rw [hy, Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _

/-- **Within `2^p` ulp, `p ≥ 0`, in every mode.** -/
theorem any {p : ℤ} (hp : 0 ≤ p) (m : Mode) : CbrtSpec64 (Mathri.Cbrt.F64.fn.runM m) p :=
  ⟨fun x hx => ⟨((any_ulp m).1 x hx).1, ((any_ulp m).1 x hx).2.trans
    (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)))⟩, (any_ulp m).2⟩

/-- **Within `2^p` ulp, `p ≥ 0`, in round-to-nearest.** -/
theorem near {p : ℤ} (hp : 0 ≤ p) : CbrtSpec64 Mathri.Cbrt.F64.fn.run p := by
  have e : fn.run = fn.runM .nearest := funext fun x => (Mathri.IR.Fn1D.runM_nearest _ x).symm
  rw [e]; exact any hp .nearest

end Mathri.Cbrt.F64.CR.Any
