/-
The statement of the axiom `Mathri.TMD.log2f_cell`, proved in the kernel (`log2f_cell_proved`):
every positive finite binary32 `x` that is no power of two is listed in
`Mathri.TMD.log2fCellNear`, its `log2` checked directly in its cell (`Cert.near_ok`), or has
`|log2 x| ± b(x)` in one cell of the 25-bit grid: otherwise a point of the grid lies within `b(x)`
of `|log2 x|` and `x` is `Near` (`Mathri.Log2.F32.CR.CellPoly.near_of_not_cell`), a power of two or
an input near an excepted lane, checked directly (`Cert.good_ok`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.TMDNear
import Mathri.Log.F32.CR.TMDMid
import Mathri.Log2.F32.CR.TMDCell
import Mathri.F32.Hard
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Log2.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD Mathri.Log.F32.CR Mathri.Log.F32.CR.CellPoly
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **A listed input**, checked directly: `|log2 x|` lies in its listed cell. -/
private theorem near_word (x : Binary32) {n : ℕ}
    (hl : log2fCellNear.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < |Real.logb 2 (val x)| ∧ |Real.logb 2 (val x)| < g25 (n + 1) := by
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 (List.all_eq_true.1 Cert.near_cover _ (lookup_mem hl))
  have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hok := List.all_eq_true.1 Cert.near_ok c hc
  obtain ⟨w, neg, N, kk⟩ := c
  simp only [Mathri.Log2.F32.CR.CellPoly.nearCellOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hw, hg⟩, hl'⟩ := hok
  dsimp only at hcw hx'
  rw [hcw, hl] at hl'
  obtain rfl : n = cellN N kk := Option.some.inj hl'
  rw [hx', (val_wordOK hw).2, logb_eq]
  have h := gcellOK_cell hg (t := 0) le_rfl (by simp)
  simpa only [sub_zero, add_zero] using h

/-- `log 2·b(x) ≤ 0.6931471808·c·(N + 1)·2^(kk-98)` for the room of `Mathri.Log2.F32.CR.CellPoly.goodCellOK`. -/
private theorem room_le {x L : ℝ} {N kk cc : ℕ} (hk : kk ≤ 98)
    (hcc : cc = 4 ∨ cc = 1 ∧ ¬ |x - 1| < 1 / 32) (hL : |L| < ((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48))
    (hLx : L = Real.logb 2 x) :
    lam true * log2fCellB x ≤
      ((cc * (N + 1) * 6931471808 : ℕ) : ℝ) / ((10 ^ 10 * 2 ^ (98 - kk) : ℕ) : ℝ) := by
  subst hLx
  have hb : log2fCellB x ≤ cc * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) / 2 ^ 50 := by
    have ha := abs_nonneg (Real.logb 2 x)
    unfold log2fCellB
    rcases hcc with rfl | ⟨rfl, hf⟩
    · have : (if |x - 1| < 1 / 32 then 1 / 2 ^ 48 else 1 / 2 ^ 50 : ℝ) ≤ 4 / 2 ^ 50 := by
        split_ifs <;> norm_num
      calc _ ≤ 4 / 2 ^ 50 * |Real.logb 2 x| := mul_le_mul_of_nonneg_right this ha
        _ ≤ 4 / 2 ^ 50 * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) := by gcongr
        _ = _ := by push_cast; ring
    · simp only [hf, ↓reduceIte]
      calc _ ≤ 1 / 2 ^ 50 * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) := by gcongr
        _ = _ := by push_cast; ring
  have hb0 : 0 ≤ log2fCellB x := by unfold log2fCellB; positivity
  have hl : lam true ≤ 0.6931471808 := by
    have := Real.log_two_lt_d9; simp only [lam, ↓reduceIte]; linarith only [this]
  have e : ((cc * (N + 1) * 6931471808 : ℕ) : ℝ) / ((10 ^ 10 * 2 ^ (98 - kk) : ℕ) : ℝ) =
      0.6931471808 * (cc * (((N : ℝ) + 1) * (2 ^ kk / 2 ^ 48)) / 2 ^ 50) := by
    have : (2 : ℝ) ^ (98 - kk) * 2 ^ kk = 2 ^ 98 := by rw [← pow_add]; congr 1; omega
    push_cast
    field_simp
    rw [← this]; ring
  rw [e]
  calc lam true * log2fCellB x ≤ 0.6931471808 * log2fCellB x := by gcongr
    _ ≤ _ := by gcongr

/-- **Any other input near an excepted lane**, checked directly: `|log2 x| ± b(x)` lie in one
cell. -/
private theorem good_cell {c : ℕ × Bool × ℕ × ℕ × ℕ} (h : Mathri.Log2.F32.CR.CellPoly.goodCellOK c = true) :
    ∃ n : ℕ, g25 n < |Real.logb 2 (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| -
        log2fCellB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) ∧
      |Real.logb 2 (val (ExecFloat.Binary.ofNatBits c.1 : Binary32))| +
        log2fCellB (val (ExecFloat.Binary.ofNatBits c.1 : Binary32)) < g25 (n + 1) := by
  obtain ⟨w, neg, N, kk, cc⟩ := c
  simp only [Mathri.Log2.F32.CR.CellPoly.goodCellOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hw, hk⟩, hcc⟩, hg⟩ := h
  dsimp only
  rw [(val_wordOK hw).2]
  obtain ⟨-, b⟩ := wordQ_pos hw
  have h0 := gcellOK_sound hg (t := 0) le_rfl (by rw [mul_zero]; positivity)
  rw [← logb_eq, sub_zero, add_zero] at h0
  have hcc' : cc = 4 ∨ cc = 1 ∧ ¬ |((wordQ w).1 : ℝ) / (wordQ w).2 - 1| < 1 / 32 :=
    hcc.imp_right fun ⟨h1, h2⟩ => ⟨h1, farOne_sound h2 b⟩
  have hb0 : 0 ≤ log2fCellB (((wordQ w).1 : ℝ) / (wordQ w).2) := by unfold log2fCellB; positivity
  have hc := gcellOK_cell hg hb0 (room_le hk hcc' h0.2 rfl)
  rw [← logb_eq] at hc
  exact ⟨_, hc⟩

/-- The words `pw i` are the powers of two `2^(i-149)`. -/
private theorem pow2_ok : (List.range 277).all (fun i =>
    Mathri.F32.decodes (pw i) ((2 : ℚ) ^ ((i : ℤ) - 149))) = true := by
  decide +kernel

end Mathri.Log2.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.F32 Mathri.Log.F32.CR Mathri.Log2.F32.CR.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000 in
/-- **The statement of the axiom `log2f_cell`, proved**, with no axiom beyond Lean's. -/
theorem log2f_cell_proved : Log2fCell log2fCellNear := by
  intro x hx hpos hp2
  split
  · rename_i n hn; exact Mathri.Log2.F32.CR.CellPoly.near_word x hn
  · rename_i hn
    by_contra hno
    have hv1 : val x ≠ 1 := fun h => hp2 0 (by rw [h]; norm_num)
    rcases near_of_not_cell (onGrid_val hx) hpos (val_lt_128 x hx) hv1 hno with
      ⟨t, ht⟩ | ⟨N, E, dd, h1, h2, h3, h4⟩
    · exact hp2 t ht
    rw [← word_of_near x hx hpos h1 h2 h3] at h4
    simp only [Cert.listed, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, beq_iff_eq,
      List.mem_range] at h4
    rcases h4 with ((h4 | h4) | ⟨c, hc, hcw⟩) | ⟨i, hi, hiw⟩
    · have := (word_pos hx hpos).2; omega
    · rw [hn] at h4; exact absurd h4 (by simp)
    · apply hno
      have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
        rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hx']; exact Mathri.Log2.F32.CR.CellPoly.good_cell (List.all_eq_true.1 Cert.good_ok c hc)
    · have hd := List.all_eq_true.1 pow2_ok i (List.mem_range.2 hi)
      obtain ⟨-, vw⟩ := Mathri.F32.of_decodes hd
      apply hp2 ((i : ℤ) - 149)
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← hiw, vw]; push_cast; rfl

end Mathri.TMD
