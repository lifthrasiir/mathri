/-
`mathri_cbrt_cr` without FMA (`Mathri.Cbrt.F64.n6Fn`) is correctly rounded in every rounding mode: the fast
path by `n6_rn` or `Directed.agree`, the rest by the integer program (`Mathri.Cbrt.F64.fn_spec`). No axiom.
-/
module

public import Mathri.Cbrt.F64.CR.FastNoFma
public import Mathri.Cbrt.F64.CR.Spec
import Mathri.Cbrt.F64.CR.FastNoFmaErr
import Mathri.Cbrt.F64.CR.D6Spec
import Mathri.F64.Special
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real

/-- **`mathri_cbrt_cr` without FMA in every mode.** -/
theorem n6Fn_spec (m : Mode) : CbrtSpec64RM m (n6Fn.runM m) := by
  rw [show n6Fn.runM m = cbN6F m from funext (n6Fn_runM m)]
  have off : ∀ {x : Binary64}, ¬ (Fin64 x ∧ val x ≠ 0) → cbN6F m x = cbF m x := fun h => by
    unfold cbN6F
    rw [ite_eq_right (fun hn => h ⟨(nP_err hn).1, (nP_err hn).2.1⟩)]
  obtain ⟨i1, i2⟩ := cbF_inf m
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold cbN6F
    split_ifs with hr hm hc
    · obtain ⟨f, v⟩ := n6_rn hr hc
      subst hm
      have hle : |Model.roundAt fmt (cbrt (val x))| ≤ maxR := v ▸ abs_val_le_max f
      unfold IsRound
      rw [ite_eq_left hle]
      exact ⟨f, v, fun h => absurd h (rn_ne_zero hr)⟩
    · exact (cbF_isRound m hx h0).2
    · exact (Directed.trial_spec m false hx h0 hr).2
    · exact (cbF_isRound m hx h0).2
  · rw [off (fun h => absurd h.1 (by decide))]; exact i1
  · rw [off (fun h => absurd h.1 (by decide))]; exact i2
  · rw [off (fun h => sp64_nan_not_fin hx h.1)]; exact cbF_nan m hx
  · rw [off (fun h => h.2 h0)]; exact cbF_zero m hx h0

/-- **`mathri_cbrt_cr` without FMA in round-to-nearest**, as the family promises. -/
theorem n6Fn_cr : CbrtSpec64CR n6Fn.run := by
  have e : n6Fn.run = cbN6F .nearest :=
    funext fun x => (Fn1D.runM_nearest _ x).symm.trans (n6Fn_runM .nearest x)
  refine ⟨fun x hx => ?_, ?_⟩
  · have hF : Fin64 (cbF .nearest x) ∧ val (cbF .nearest x) = Model.roundAt fmt (cbrt (val x)) := by
      have := fn_cr.1 x hx
      rwa [show fn.run x = cbF .nearest x from (Fn1D.runM_nearest _ x).symm.trans (fn_runM _ x)] at this
    rw [e]
    unfold cbN6F
    simp only [ite_true]
    split_ifs with hr hc
    · exact n6_rn hr hc
    · exact hF
    · exact hF
  · rw [show n6Fn.run = n6Fn.runM .nearest from funext fun x => (Fn1D.runM_nearest _ x).symm]
    exact (n6Fn_spec .nearest).2

end Mathri.Cbrt.F64
