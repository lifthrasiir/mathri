/-
**`mathri_cbrt_cr` with FMA rounds `∛x` correctly in every mode** (`d6Fn_spec`), with no axiom: the fast
path uses `d6_rn` or `Directed.agree` on agreement, and the integer program (`cbF_isRound`) otherwise.
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Cbrt.F64.CR.Spec
import Mathri.Cbrt.F64.CR.D6Err
import Mathri.Cbrt.F64.CR.Directed
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.Cbrt Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real

set_option exponentiation.threshold 2000

/-- Off the normal numbers the program is the integer program. -/
theorem cbD6F_eq (m : Mode) {x : Binary64} (h : ¬ dNormal (bits64 x)) : cbD6F m x = cbF m x := by
  unfold cbD6F; rw [ite_eq_right h]

/-- On normal inputs the cube root rounds to a nonzero value in every mode. -/
theorem rn_ne_zero {x : Binary64} (h : dNormal (bits64 x)) (m : Mode := .nearest) :
    Model.roundAt fmt (cbrt (val x)) m ≠ 0 := by
  obtain ⟨h1, h2⟩ := (dNormal_iff (toNatBits_lt64 _)).1 h
  have fx := (fin_iff_word64 x).2 (by omega)
  have hv := val_word fx h1
  have hb := (wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)).1
  have hlow : cbrt ((2 : ℝ) ^ (-1023 : ℤ)) = 2 ^ (-341 : ℤ) := by
    have := cbrt_two_zpow_three (-341)
    rwa [show (3 : ℤ) * -341 = -1023 by norm_num] at this
  have hc : (2 : ℝ) ^ (-341 : ℤ) ≤ cbrt (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    rw [← hlow]
    exact cbrt_le_cbrt ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hb)
  have hg : OnGrid ((2 : ℝ) ^ (-341 : ℤ)) := ⟨1, -341, by norm_num, by norm_num, by norm_num⟩
  have hp := two_zpow_pos (-341)
  rw [hv]
  split_ifs
  · rw [one_mul]
    have h' := Model.roundAt_mono fmt hc m
    rw [roundAtM_of_onGrid m hg] at h'
    exact (hp.trans_le h').ne'
  · rw [neg_one_mul, cbrt_neg]
    have h' := Model.roundAt_mono fmt (neg_le_neg hc) m
    rw [roundAtM_of_onGrid m (onGrid_neg hg)] at h'
    exact (h'.trans_lt (neg_neg_of_pos hp)).ne

theorem Directed.trial_spec (m : Mode) (fma : Bool) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hr : dNormal (bits64 x)) :
    Fin64 (Directed.trial m fma x) ∧ IsRound m (cbrt (val x)) (Directed.trial m fma x) := by
  unfold Directed.trial
  split
  next hc =>
    obtain ⟨f, v⟩ := Directed.agree m fma hr hc
    have hle : |Model.roundAt fmt (cbrt (val x)) m| ≤ maxR := v ▸ abs_val_le_max f
    unfold IsRound
    rw [ite_eq_left hle]
    exact ⟨f, f, v, fun h => absurd h (rn_ne_zero hr m)⟩
  exact cbF_isRound m hx h0

/-- **The program on finite nonzero inputs.** -/
theorem cbD6F_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (cbD6F m x) ∧ IsRound m (cbrt (val x)) (cbD6F m x) := by
  unfold cbD6F
  split_ifs with hr hm hc
  · obtain ⟨-, -, f, v⟩ := d6_rn hr hc
    subst hm
    have hle : |Model.roundAt fmt (cbrt (val x))| ≤ maxR := v ▸ abs_val_le_max f
    unfold IsRound
    rw [ite_eq_left hle]
    exact ⟨f, f, v, fun h => absurd h (rn_ne_zero hr)⟩
  · exact cbF_isRound m hx h0
  · exact Directed.trial_spec m true hx h0 hr
  · exact cbF_isRound m hx h0

/-- The ends are those of the integer program. -/
theorem cbD6F_ends (m : Mode) : CbrtEnds64 (cbD6F m) := by
  have hz : ∀ {x : Binary64}, dNormal (bits64 x) → Fin64 x ∧ val x ≠ 0 := fun {x} h => by
    obtain ⟨h1, h2⟩ := (dNormal_iff (toNatBits_lt64 _)).1 h
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    exact ⟨fx, (val_word_sign x fx).2.2.1 (by omega)⟩
  obtain ⟨i1, i2⟩ := cbF_inf m
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [cbD6F_eq m (by unfold dNormal inf64; decide)]; exact i1
  · rw [cbD6F_eq m (by unfold dNormal ninf64; decide)]; exact i2
  · rw [cbD6F_eq m (fun h => sp64_nan_not_fin hx (hz h).1)]; exact cbF_nan m hx
  · rw [cbD6F_eq m (fun h => (hz h).2 h0)]; exact cbF_zero m hx h0

/-- **`mathri_cbrt_cr` with FMA in every mode.** -/
theorem d6Fn_spec (m : Mode) : CbrtSpec64RM m (d6Fn.runM m) := by
  rw [show d6Fn.runM m = cbD6F m from funext (d6Fn_runM m)]
  exact ⟨fun x hx h0 => (cbD6F_isRound m hx h0).2, cbD6F_ends m⟩

/-- **`mathri_cbrt_cr` with FMA in round-to-nearest**, as the family promises. -/
theorem d6Fn_cr : CbrtSpec64CR d6Fn.run := by
  have e : d6Fn.run = cbD6F .nearest :=
    funext fun x => (Fn1D.runM_nearest _ x).symm.trans (d6Fn_runM .nearest x)
  rw [e]
  refine ⟨fun x hx => ?_, cbD6F_ends .nearest⟩
  have cbF_cr : Fin64 (cbF .nearest x) ∧ val (cbF .nearest x) = Model.roundAt fmt (cbrt (val x)) := by
    have := fn_cr.1 x hx
    rwa [show fn.run x = cbF .nearest x from (Fn1D.runM_nearest _ x).symm.trans (fn_runM _ x)] at this
  unfold cbD6F
  simp only [ite_true]
  split_ifs with hr hc
  · exact (d6_rn hr hc).2.2
  · exact cbF_cr
  · exact cbF_cr

end Mathri.Cbrt.F64
