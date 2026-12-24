/-
The fast path of the binary64 `log` (`Mathri.Log.F64.CR.FastFn`, base `e`) rounds correctly on every
normal `x ≠ 1`, given that the slow path does (`lfLn_spec`).

With `G(v) = log(1 + v) - v`, `log x` is `s + v + lo + G(v)` but for the error of the tables
(`Mathri.Log.LFRed`).
-/
module

public import Mathri.Log.F64.CR.FastFn
public import Mathri.Log.F64.CR.FastPoly

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An error with no part in `v²`. -/
theorem no_kappa {E X W : ℝ} (h : E ≤ X) : E ≤ X + ((0 : ℚ) : ℝ) / 2 ^ 53 * W := by
  push_cast; linarith only [h]

/-- An instance: its tables, and its polynomial for `lfG L`. -/
structure LFAll (P : LFWords) (L : ℝ) : Prop where
  tab : ∃ Llo Lhi ch cl c0h c0l : ℚ, LFInst P L Llo Lhi ch cl c0h c0l
  poly : ∃ B φ cE p0 p1 p2 p3 p4 p5 : ℚ, LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5

/-- Base `e`, `x ≠ 1`. -/
theorem lfLn_spec {P : LFWords} (hP : LFAll P 1) {x slow : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (val x))) :
    Fin64 (lfLn P x slow) ∧ val (lfLn P x slow) = Model.roundAt fmt (Real.log (val x)) := by
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, ⟨_, _, _, _, _, _, _, _, _, hQ⟩⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  have hlog := h.hlog
  have hv := h.hv
  have hG : lfG 1 (val (lfV P x)) = Real.log (1 + val (lfV P x)) - val (lfV P x) := by
    rw [lfG, div_one]
  have hvv : val (lfV P x) = 0 ∨ 1 / 2 ^ 100 ≤ |val (lfV P x)| :=
    h.v0.imp_right fun h => le_trans (by norm_num) h
  unfold lfLn
  rcases h.hs with ⟨s0, l0, hk, hv0⟩ | ⟨s1, l1, e1⟩
  · have hv1 : 1 / 2 ^ 53 ≤ |val (lfV P x)| := by
      refine hv0.resolve_left fun h0 => h1 ?_
      have hl : Real.log (val x) = 0 := by rw [hlog, hk, h0]; simp
      exact Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le (two_zpow_pos _) hn) hl
    refine lfEnd_of (lfOut_spec hQ h.fv h.fs h.fv h.flo hv h.hsg h.hsb (by linarith only [hv]) hvv ?_ ?_ ?_) hs
    · rw [s0, zero_add]; exact le_trans (by norm_num) hv1
    · rw [l0, abs_zero]; positivity
    · refine no_kappa ?_
      rw [s0, l0, hG, hlog, hk]
      refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      rw [abs_eq_zero]; ring
  · rw [mul_one] at s1 e1
    have hM : |val (lfS P x)| / 4 ≤ |val (lfS P x) + val (lfV P x)| := by
      have := abs_sub_abs_le_abs_sub (val (lfS P x)) (-val (lfV P x))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, s1, hv]
    refine lfEnd_of (lfOut_spec hQ h.fv h.fs h.fv h.flo hv h.hsg h.hsb (by linarith only [hv]) hvv
      (by linarith only [hM, s1]) (by linarith only [hM, l1, s1]) ?_) hs
    refine no_kappa ?_
    rw [hG, hlog, show ∀ s v l g K : ℝ, s + v + l + (g - v) - (K + g) = s + l - K from
      fun _ _ _ _ _ => by ring]
    linarith only [e1, hM, s1]

end Mathri.Log
