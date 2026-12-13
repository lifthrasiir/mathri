/-
The table-maker's dilemma of the binary32 `log2` for one input, checked directly: `log2 x` lies in
one rounding cell of the output (`Mathri.Log.F32.CR.cellOK_sound` with `two`).

* `Good v`: `log2 v - b(v)` and `log2 v + b(v)` round alike (the claim of `Mathri.TMD.Log2fTMD`).
* `good_cell`: an input checked by `Mathri.Log2.F32.CR.goodCellOK` is `Good`.
-/
module

public import Mathri.Log.F32.CR.TMDCell
public import Mathri.Log2.F32.CR.Cell

@[expose] public section

namespace Mathri.Log2.F32.CR

open Mathri.F32 Mathri.Log.F32.CR Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.Log2fTMD` for an input `v` outside the hard cases. -/
def Good (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.logb 2 v - log2fB v) = Model.roundAt fmt (Real.logb 2 v + log2fB v)

theorem logb_eq (v : ℝ) : Real.logb 2 v = Real.log v / lam true := by
  simp [Real.logb, lam]

/-- `|v - 1| < 1/32` only for `|log2 v| < 1/20`. -/
private theorem abs_logb_lt {v : ℝ} (hv : 0 < v) (h : |v - 1| < 1 / 32) : |Real.logb 2 v| < 1 / 20 := by
  have h1 := abs_log_lt hv h
  have l2 := Real.log_two_gt_d9
  rw [Real.logb, abs_div, abs_of_pos (Real.log_pos one_lt_two), div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith only [h1, l2]

/-- `b(v) ≤ c·2^-53·|log2 v|`, with `c = 2` far from 1. -/
theorem log2fB_le {v : ℝ} (hv : 0 < v) {c : ℝ} (hc : c = 8 ∨ (c = 2 ∧ 1 / 20 ≤ |Real.logb 2 v|)) :
    log2fB v ≤ c / 2 ^ 53 * |Real.logb 2 v| := by
  unfold log2fB
  have ha := abs_nonneg (Real.logb 2 v)
  split_ifs with h1
  · rcases hc with rfl | ⟨rfl, h⟩
    · exact le_rfl
    · exact absurd (abs_logb_lt hv h1) (not_lt.2 h)
  · rcases hc with rfl | ⟨rfl, h⟩
    · gcongr; norm_num
    · exact le_rfl

/-- **Any other input near an excepted lane**, checked directly. -/
theorem good_cell {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : goodCellOK c = true) :
    Good (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) := by
  obtain ⟨w, neg, Ng, kk, cc⟩ := c
  simp only [goodCellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hw, hk31⟩, hcc⟩, hc⟩ := h
  rw [Good, (val_wordOK hw).2]
  set x : ℝ := ((wordQ w).1 : ℝ) / (wordQ w).2
  have hx : 0 < x := by
    obtain ⟨a, b⟩ := wordQ_pos hw
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast b)
  have h0 := cellOK_sound hc le_rfl (by positivity)
  simp only [sub_zero, add_zero] at h0
  rw [← logb_eq] at h0
  obtain ⟨hA1, hA2⟩ := abs_log_cell h0
  have h' := hc
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hk⟩, -⟩, -⟩, -⟩, -⟩ := h'
  -- `b(x) ≤ c·(Ng + 1)·2^(kk-100)`
  have hb : log2fB x ≤ ((cc * (Ng + 1) : ℕ) : ℝ) / ((2 ^ (100 - kk) : ℕ) : ℝ) := by
    have hc' : (cc : ℝ) = 8 ∨ ((cc : ℝ) = 2 ∧ 1 / 20 ≤ |Real.logb 2 x|) := by
      rcases hcc with rfl | ⟨rfl, h20⟩
      · left; norm_num
      · right; refine ⟨by norm_num, le_trans ?_ hA1.le⟩
        unfold cellLo
        have e2 : (2 : ℝ) ^ 19 ≤ 2 ^ (kk - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2 : ℝ) ^ 20 ≤ 2 ^ kk := pow_le_pow_right₀ (by norm_num) (by omega)
        have hNg : (2 : ℝ) ^ 23 ≤ Ng := by exact_mod_cast h1
        split_ifs
        · push_cast; rw [le_div_iff₀ (by norm_num)]; nlinarith only [e2]
        · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
          rw [le_div_iff₀ (by norm_num)]; nlinarith only [e3, hNg]
    refine (log2fB_le hx hc').trans ?_
    have hH : (cellHi Ng kk : ℝ) / 2 ^ 48 ≤ 2 * ((Ng : ℝ) + 1) * 2 ^ kk / 2 ^ 48 := by
      unfold cellHi; push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : (0 : ℝ) < 2 ^ kk := by positivity
      nlinarith only [this]
    have e : ((2 ^ (100 - kk) : ℕ) : ℝ) * 2 ^ kk = 2 ^ 100 := by
      push_cast; rw [← pow_add]; congr 1; omega
    have hcc0 : (0 : ℝ) ≤ cc := Nat.cast_nonneg _
    calc (cc : ℝ) / 2 ^ 53 * |Real.logb 2 x|
        ≤ cc / 2 ^ 53 * (2 * ((Ng : ℝ) + 1) * 2 ^ kk / 2 ^ 48) := by
          gcongr; exact hA2.le.trans hH
      _ = (cc * ((Ng : ℝ) + 1)) * 2 ^ kk / 2 ^ 100 := by ring
      _ = _ := by
          rw [← e]; push_cast; field_simp
  have hb0 : 0 ≤ log2fB x := by unfold log2fB; positivity
  rw [round_of_cell hc hb0 hb (Or.inl (by rw [logb_eq])),
    round_of_cell hc hb0 hb (Or.inr (by rw [logb_eq]))]

end Mathri.Log2.F32.CR
