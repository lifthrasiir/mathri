/-
**The binary32 `comp_ellint_2f` is faithful** (`efF_spec`), with no axiom: the binary64 program on the
binary32 argument, within `55000·2^-53`, relative (`Mathri.Special.CompEllint2.eV_rel`), rounded once.
-/
module

public import Mathri.Special.CompEllint2.F64.Spec
import Mathri.Special.F32.Via64
import Mathri.F32.LastRnd
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.CompEllint2

open Mathri.F32 FloatLib.Floats

/-- **`comp_ellint_2f`** is faithful. -/
theorem efF_spec : ESpec32 (fun x => F64.rndF (eF (F64.extF x))) 0 := by
  obtain ⟨-, e1, e2, e3⟩ := eF_spec
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => rndF_nan (e3 _ ?_)⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨f, k, k1, k2⟩ := eV_rel fx (by rw [vx]; exact h)
    rw [← eF_lt fx (by rw [vx]; exact h)] at f k
    rw [vx] at k k1 k2
    have e := abs_sub_abs_le_abs_sub (F64.val (eF (F64.extF x))) (Real.ellE (val x))
    have p0 : 0 < Real.ellE (val x) := by linarith only [k1]
    rw [abs_of_pos p0] at e
    rw [zpow_zero, one_mul]
    refine rndF_near.faithful f ?_ ?_
    · refine le_trans ?_ (show (2 : ℝ) ^ 29 ≤ 16777215 * 2 ^ (104 : ℤ) by norm_num)
      linarith only [e, k, k2, p0]
    · rw [abs_of_pos p0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      linarith only [k, p0]
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    show F64.rndF (eF (F64.extF x)) = _
    rw [e1 _ fx (by rw [vx]; exact h)]; decide +kernel
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    exact rndF_nan (e2 _ fx (by rw [vx]; exact h))
  · rcases cases32 x with h | rfl | rfl | h
    · exact absurd h hx
    · decide +kernel
    · decide +kernel
    · exact F64.nan_not_fin (extF_nan h)

end Mathri.Special.CompEllint2
