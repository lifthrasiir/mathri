/-
Round-to-nearest: a function that rounds `sinh`, `cosh` or `tanh` in `.nearest` on every finite
input (`SinhSpec32RM .nearest` and the like) keeps the family's promise `.cr`
(`SinhSpec32CR` and the like): where `|F(x)| < 2^128` the input lies below the overflow threshold,
so `|F(x)| ≤ 2^128 - 2^107` and its rounding is finite; from `2^128` up the rounding overflows to
`±∞`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.F32.Grid
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

private theorem gB (m : Mode) :
    Model.roundAt F32.fmt ((2 : ℝ) ^ 128 - 2 ^ 107) m = 2 ^ 128 - 2 ^ 107 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨2 ^ 24 - 8, 104, by norm_num, by norm_num, by norm_num⟩) m

private theorem gmB (m : Mode) :
    Model.roundAt F32.fmt (-((2 : ℝ) ^ 128 - 2 ^ 107)) m = -(2 ^ 128 - 2 ^ 107) :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨-(2 ^ 24 - 8), 104, by norm_num, by norm_num, by norm_num⟩) m

private theorem g0 : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _

/-- A rounding in `.nearest` of a `v` with `|v| ≤ 2^128 - 2^107` is finite. -/
theorem hcp_rn {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y)
    (hv : |v| ≤ 2 ^ 128 - 2 ^ 107) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v .nearest := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have u := gB .nearest ▸ Model.roundAt_mono F32.fmt h2 .nearest
  have l := gmB .nearest ▸ Model.roundAt_mono F32.fmt h1 .nearest
  have hM : (2 : ℝ) ^ 128 - 2 ^ 107 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [l, hM], by linarith only [u, hM]⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

private theorem maxR_lt : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num

/-- From `2^128` up, the rounding in `.nearest` is `+∞`. -/
theorem hcp_rn_ovf {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : 2 ^ 128 ≤ v) :
    y = inf32 := by
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
  have hr' := hg ▸ Model.roundAt_mono F32.fmt hv .nearest
  have hmax := maxR_lt
  unfold F32.IsRound at hr
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
    ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
  exact hr

/-- Down from `-2^128`, the rounding in `.nearest` is `-∞`. -/
theorem hcp_rn_novf {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : v ≤ -2 ^ 128) :
    y = ninf32 := by
  have hg : Model.roundAt F32.fmt (-(2 : ℝ) ^ 128) .nearest = -2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 128, by norm_num, by norm_num, by norm_num⟩) _
  have hr' := hg ▸ Model.roundAt_mono F32.fmt hv .nearest
  have hmax := maxR_lt
  unfold F32.IsRound at hr
  rw [ite_eq_right (by rw [abs_of_neg (by linarith only [hr'])]; linarith only [hr', hmax]),
    ite_eq_right (by linarith only [hr']), ite_eq_right (by decide)] at hr
  exact hr

/-- Where `cosh x < 2^128` (so `|sinh x| < 2^128`), `cosh |x| ≤ 2^128 - 2^107`. -/
private theorem hcp_below {x : Binary32} (hx : F32.Fin32 x) (h : Real.cosh (F32.val x) < 2 ^ 128) :
    Real.cosh |F32.val x| ≤ 2 ^ 128 - 2 ^ 107 := by
  have hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim .cosh := by
    by_contra hc
    have := (hcp_ovf (hcp_big_word hx hc)).2
    rw [Real.cosh_abs] at this
    linarith only [this, h]
  exact hcpFunR_le .cosh (abs_nonneg _) (hcp_word_hi .cosh hx hk)

private theorem rn_zero_eq (x : Binary32) {f : Binary32 → Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) (hfx : f x = x) {F : ℝ → ℝ} (hF : F 0 = 0) :
    F32.Fin32 (f x) ∧ F32.val (f x) = Model.roundAt F32.fmt (F (F32.val x)) := by
  rw [hfx, h0, hF]
  exact ⟨hx, g0.symm⟩

/-- **sinh**, round-to-nearest. -/
theorem sinhSpec32CR_of_RM {f : Binary32 → Binary32} (h : SinhSpec32RM .nearest f) :
    SinhSpec32CR f := by
  obtain ⟨hr, hi, hn, hnan, hz⟩ := h
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx hle => ?_, hi, hn, hnan, hz⟩
  · by_cases h0 : F32.val x = 0
    · exact rn_zero_eq x hx h0 (hz x hx h0) Real.sinh_zero
    · refine hcp_rn (hr x hx h0) ?_
      have hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim .sinh := by
        by_contra hk
        have := (hcp_ovf (hcp_big_word hx hk)).1
        rw [← Real.abs_sinh] at this
        linarith only [this, hlt]
      rw [Real.abs_sinh]
      exact hcpFunR_le .sinh (abs_nonneg _) (hcp_word_hi .sinh hx hk)
  · have h0 : F32.val x ≠ 0 := by
      intro h0; rw [h0, Real.sinh_zero] at hge; norm_num at hge
    exact hcp_rn_ovf (hr x hx h0) hge
  · have h0 : F32.val x ≠ 0 := by
      intro h0; rw [h0, Real.sinh_zero] at hle; norm_num at hle
    exact hcp_rn_novf (hr x hx h0) hle

/-- **cosh**, round-to-nearest. -/
theorem coshSpec32CR_of_RM {f : Binary32 → Binary32} (h : CoshSpec32RM .nearest f) :
    CoshSpec32CR f := by
  obtain ⟨hr, hnan, hi, hn⟩ := h
  refine ⟨fun x hx hlt => ?_, fun x hx hge => hcp_rn_ovf (hr x hx) hge, hnan, hi, hn⟩
  refine hcp_rn (hr x hx) ?_
  rw [abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs]
  exact hcp_below hx hlt

/-- **tanh**, round-to-nearest. -/
theorem tanhSpec32CR_of_RM {f : Binary32 → Binary32} (h : TanhSpec32RM .nearest f) :
    TanhSpec32CR f := by
  obtain ⟨hr, hi, hn, hnan, hz⟩ := h
  refine ⟨fun x hx => ?_, hi, hn, hnan, hz⟩
  by_cases h0 : F32.val x = 0
  · exact rn_zero_eq x hx h0 (hz x hx h0) Real.tanh_zero
  · refine hcp_rn (hr x hx h0) ?_
    have := Real.abs_tanh_lt_one (F32.val x)
    linarith only [this]

end Mathri.Sinh
