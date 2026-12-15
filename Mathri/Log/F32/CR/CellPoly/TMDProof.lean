/-
The statement of the axiom `Mathri.TMD.logf_cell`, proved in the kernel (`logf_cell_proved`): every
positive finite binary32 `x ≠ 1` is listed in `Mathri.TMD.logfCellNear`, its `log` checked directly
in its cell (`Cert.near_ok`), or has `|log x| ± b(x)` in one cell of the 25-bit grid: otherwise a
point of the grid lies within `b(x)` of `|log x|` and `x` is `Near`
(`Mathri.Log.F32.CR.CellPoly.near_of_not_cell`), an input near an excepted lane, checked directly
(`Cert.good_ok`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Log.F32.CR.CellPoly.TMDNear
import Mathri.Log.F32.CR.TMDMid
import Mathri.F32.Hard
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Log.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD Mathri.Log.F32.CR FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

private theorem log_eq (x : ℝ) : Real.log x = Real.log x / lam false := by simp [lam]

/-- **A listed input**, checked directly: `|log x|` lies in its listed cell. -/
private theorem near_word (x : Binary32) {n : ℕ}
    (hl : logfCellNear.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < |Real.log (val x)| ∧ |Real.log (val x)| < g25 (n + 1) := by
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 (List.all_eq_true.1 Cert.near_cover _ (lookup_mem hl))
  have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hok := List.all_eq_true.1 Cert.near_ok c hc
  obtain ⟨w, neg, N, kk⟩ := c
  simp only [Mathri.Log.F32.CR.CellPoly.nearCellOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hw, hg⟩, hl'⟩ := hok
  dsimp only at hcw hx'
  rw [hcw, hl] at hl'
  obtain rfl : n = cellN N kk := Option.some.inj hl'
  rw [hx', (val_wordOK hw).2, log_eq]
  have h := gcellOK_cell hg (t := 0) le_rfl (by simp)
  simpa only [sub_zero, add_zero] using h

/-- `b(x) ≤ c·(N + 1)·2^(kk-98)` for the room of `Mathri.Log.F32.CR.CellPoly.goodCellOK`. -/
private theorem room_le {x : ℝ} {N kk cc : ℕ} (hk : kk ≤ 98)
    (hcc : cc = 4 ∨ cc = 1 ∧ ¬ |x - 1| < 1 / 32)
    (hL : |Real.log x| < ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) :
    lam false * logfCellB x ≤ ((cc * (N + 1) : ℕ) : ℝ) / ((2 ^ (98 - kk) : ℕ) : ℝ) := by
  have hb : logfCellB x ≤ cc * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) / 2 ^ 50 := by
    have ha := abs_nonneg (Real.log x)
    unfold logfCellB
    rcases hcc with rfl | ⟨rfl, hf⟩
    · have : (if |x - 1| < 1 / 32 then 1 / 2 ^ 48 else 1 / 2 ^ 50 : ℝ) ≤ 4 / 2 ^ 50 := by
        split_ifs <;> norm_num
      calc _ ≤ 4 / 2 ^ 50 * |Real.log x| := mul_le_mul_of_nonneg_right this ha
        _ ≤ 4 / 2 ^ 50 * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) := by gcongr
        _ = _ := by push_cast; ring
    · simp only [hf, ↓reduceIte]
      calc _ ≤ 1 / 2 ^ 50 * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) := by gcongr
        _ = _ := by push_cast; ring
  have e : ((cc * (N + 1) : ℕ) : ℝ) / ((2 ^ (98 - kk) : ℕ) : ℝ) =
      cc * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) / 2 ^ 50 := by
    have : (2 : ℝ) ^ (98 - kk) * 2 ^ kk = 2 ^ 98 := by rw [← pow_add]; congr 1; omega
    push_cast
    field_simp
    rw [← this]; ring
  rw [e]; simpa [lam] using hb

/-- **Any other input near an excepted lane**, checked directly: `|log x| ± b(x)` lie in one
cell. -/
private theorem good_cell {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : Mathri.Log.F32.CR.CellPoly.goodCellOK c = true) :
    ∃ n : ℕ, g25 n < |Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| -
        logfCellB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) ∧
      |Real.log (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| +
        logfCellB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) < g25 (n + 1) := by
  obtain ⟨w, neg, N, kk, cc⟩ := c
  simp only [Mathri.Log.F32.CR.CellPoly.goodCellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hw, hk⟩, hcc⟩, hg⟩ := h
  dsimp only
  rw [(val_wordOK hw).2]
  obtain ⟨-, b⟩ := wordQ_pos hw
  have h0 := gcellOK_sound hg (t := 0) le_rfl (by rw [mul_zero]; positivity)
  rw [← log_eq, sub_zero, add_zero] at h0
  have hcc' : cc = 4 ∨ cc = 1 ∧ ¬ |((wordQ w).1 : ℝ) / (wordQ w).2 - 1| < 1 / 32 :=
    hcc.imp_right fun ⟨h1, h2⟩ => ⟨h1, farOne_sound h2 b⟩
  have hb0 : 0 ≤ logfCellB (((wordQ w).1 : ℝ) / (wordQ w).2) := by unfold logfCellB; positivity
  have hc := gcellOK_cell hg hb0 (room_le hk hcc' h0.2)
  rw [← log_eq] at hc
  exact ⟨_, hc⟩

end Mathri.Log.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.F32 Mathri.Log.F32.CR Mathri.Log.F32.CR.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000 in
/-- **The statement of the axiom `logf_cell`, proved**, with no axiom beyond Lean's. -/
theorem logf_cell_proved : LogfCell logfCellNear := by
  intro x hx hpos h1
  split
  · rename_i n hn; exact Mathri.Log.F32.CR.CellPoly.near_word x hn
  · rename_i hn
    by_contra hno
    obtain ⟨N, E, dd, h1', h2, h3, h4⟩ :=
      near_of_not_cell (onGrid_val hx) hpos (val_lt_128 x hx) h1 hno
    rw [← word_of_near x hx hpos h1' h2 h3] at h4
    simp only [Cert.listed, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, beq_iff_eq] at h4
    rcases h4 with (h4 | h4) | ⟨c, hc, hcw⟩
    · have := (word_pos hx hpos).2; omega
    · rw [hn] at h4; exact absurd h4 (by simp)
    · apply hno
      have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
        rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hx']; exact Mathri.Log.F32.CR.CellPoly.good_cell (List.all_eq_true.1 Cert.good_ok c hc)

end Mathri.TMD
