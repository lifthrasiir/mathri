/-
Exact differences of binary64 values: Sterbenz's lemma (`sterbenz`), and the error term of
Fast2Sum, `small - (s - big) = big + small - s` with `s = RN(big + small)`, exactly, when `small`
is nonnegative and at most `big` (or `big` is zero) (`f2s`).
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem onGrid_two_mul {v : ℝ} (h : OnGrid v) : OnGrid (2 * v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

theorem sterbenz {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v) (h2 : v ≤ 2 * u) :
    Model.roundAt fmt (u - v) = u - v :=
  Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 hu) ((onGrid_iff _).2 hv) h1 h2

set_option maxRecDepth 8000 in
theorem pow1000 : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) ∧
    4 * (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) ∧ OnGrid ((2 : ℝ) ^ (1001 : ℤ)) := by
  refine ⟨by rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring, ?_, ?_⟩
  · rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  · simpa using onGrid_of_int 1 1001 (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
/-- **Fast2Sum**, the error term: `small - (s - big)` with `s = RN(big + small)`. -/
theorem f2s {big small s : Binary64} (fb : Fin64 big) (fsm : Fin64 small) (fs : Fin64 s)
    (hs : val s = Model.roundAt fmt (val big + val small)) (h0 : 0 ≤ val small)
    (hle : val small ≤ val big ∨ val big = 0)
    (hB : val big ≤ 2 ^ (1000 : ℤ)) (hS : val small ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (small - (s - big)) ∧ val (small - (s - big)) = val big + val small - val s := by
  obtain ⟨e1, e2, g1⟩ := pow1000
  have T0 := two_zpow_pos (1000 : ℤ)
  generalize (2 : ℝ) ^ (1000 : ℤ) = T at hB hS e1 e2 T0
  have gb := onGrid_val fb
  have gs := onGrid_val fsm
  have hb0 : 0 ≤ val big := by
    rcases hle with h | h
    · exact h0.trans h
    · exact h.ge
  have hsb : val big ≤ val s :=
    calc val big = Model.roundAt fmt (val big) := (roundAt_of_onGrid gb).symm
      _ ≤ Model.roundAt fmt (val big + val small) := Model.roundAt_mono fmt (by linarith only [h0])
      _ = val s := hs.symm
  have hsu : val s ≤ 2 ^ (1001 : ℤ) :=
    calc val s = Model.roundAt fmt (val big + val small) := hs
      _ ≤ Model.roundAt fmt (2 ^ (1001 : ℤ)) := Model.roundAt_mono fmt (by
          rw [e1]; linarith only [hB, hS])
      _ = 2 ^ (1001 : ℤ) := roundAt_of_onGrid g1
  have hd1 : Model.roundAt fmt (val s - val big) = val s - val big := by
    rcases hle with hle | hz
    · refine sterbenz (onGrid_val fs) gb ?_ (by linarith only [hsb, hb0])
      calc val s = Model.roundAt fmt (val big + val small) := hs
        _ ≤ Model.roundAt fmt (2 * val big) := Model.roundAt_mono fmt (by linarith only [hle])
        _ = 2 * val big := roundAt_of_onGrid (onGrid_two_mul gb)
    · rw [hz, sub_zero]; exact roundAt_of_onGrid (onGrid_val fs)
  have f1 : Fin64 (s - big) := sub_fin fs fb (by
    rw [abs_of_nonneg (by linarith only [hsb])]
    rw [e1] at hsu; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    linarith only [hsu, hb0, e2, T0])
  have v1 : val (s - big) = val s - val big := by rw [sub_val f1, hd1]
  have hg : OnGrid (val small - val (s - big)) := by
    rw [v1, show val small - (val s - val big) = val big + val small - val s by ring, hs]
    exact add_err_onGrid gb gs
  have f2 : Fin64 (small - (s - big)) := sub_fin fsm f1 (by
    rw [v1, abs_le]; rw [e1] at hsu; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> linarith only [hsu, hsb, hb0, h0, hS, e2, T0])
  exact ⟨f2, by rw [sub_exact f2 hg, v1]; ring⟩

end Mathri.F64
