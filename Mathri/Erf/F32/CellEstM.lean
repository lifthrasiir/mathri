/-
The check of a cell (`Mathri.Erf.F32.CellEst`) for a scheme of degree 7 in any rounding mode: `cellOKM`, with
the same data. The rounding errors get the fraction φ of the bound, as their unit is twice that of round-to-nearest.
-/
module

public import Mathri.Erf.EstrinFmaM
public import Mathri.Erf.F32.CellEst

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)

/-- The check of a cell of radius `r`: on each piece the rounding errors take at most
the fraction φ of the bound, and the polynomial, on each of its parts, the rest. -/
def cellOKM (S : Tr) (φ κ σ B : ℚ) (low : ℚ → ℚ → ℚ) (ws : List ℕ) (C : CellC) (e₀ r : ℚ) : Bool :=
  ws.all isFinW && decide (ws.length = 8) && decide (0 < C.m) && decide (0 < C.q) &&
    decide (r = (C.m * C.q : ℕ) / 2 ^ C.s) &&
    isZ 160 (cellD κ σ ws C.S) && decide (toZ 160 (cellD κ σ ws C.S) = C.A) && decide (0 ≤ B) &&
    (List.range C.m).all fun p =>
      decide (C.lo p ≤ low (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1))) &&
      S.okFM (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1)) (ws.map dq) &&
      decide ((S.bndFM (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1))
        (ws.map dq)).e + |σ| * e₀ ≤ φ * (B * C.lo p)) &&
      (List.range C.q).all fun t =>
        chebZOK C.A 160 C.s (C.m * C.q) ((1 - φ) * (B * C.lo p)) (p * C.q + t)

/-- **A cell**, in any mode: some piece holds `h`, and there the computed value is close. -/
theorem cellOKM_spec (m₀ : Mode) {S : Tr} (hS : ∀ (h : ℝ) {cs : List ℚ}, cs.length = 8 → S.real h cs = pv cs h)
    {φ κ σ B c r e₀ : ℚ} {low : ℚ → ℚ → ℚ} {ws : List ℕ} {C : CellC}
    {M n : ℕ} (htay : tayOK c r M n C.S e₀ = true)
    (hok : cellOKM S φ κ σ B low ws C e₀ r = true) {h : Binary64} (hf : Fin64 h) (hr : |val h| ≤ r) :
    Fin64 (S.fltFM m₀ h ws) ∧ ∃ a b : ℚ, a ≤ val h ∧ val h ≤ b ∧
      |val (S.fltFM m₀ h ws) - (κ + σ * erf (c + val h))| ≤ B * low a b := by
  simp only [cellOKM, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfin, hl⟩, hm⟩, hq⟩, hrs⟩, hz⟩, hA⟩, hB⟩, hp⟩ := hok
  obtain ⟨s, m, q, Sz, A, L⟩ := C
  dsimp only at hm hq hrs hz hA hp htay
  have hN : 0 < m * q := Nat.mul_pos hm hq
  set N := m * q with hNd
  have hs0 : (0 : ℝ) < 2 ^ s := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rw [hrs] at h1 h2
  push_cast at h1 h2
  rw [neg_le_iff_add_nonneg] at h1
  -- the part
  obtain ⟨T, hT, t1, t2⟩ : ∃ T < N, (2 * T - N : ℝ) / 2 ^ s ≤ val h ∧
      val h ≤ (2 * T + 2 - N) / 2 ^ s := by
    have h2' := (le_div_iff₀ hs0).1 h2
    have h1' : 0 ≤ val h * 2 ^ s + N := by
      have := mul_nonneg h1 hs0.le
      rwa [add_mul, div_mul_cancel₀ _ hs0.ne'] at this
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rcases h2'.eq_or_lt with h3 | h3
    · refine ⟨N - 1, by omega, ?_, ?_⟩
      · rw [div_le_iff₀ hs0, h3]; push_cast [Nat.cast_sub hN]; linarith only
      · rw [le_div_iff₀ hs0, h3]; push_cast [Nat.cast_sub hN]; linarith only
    · have h0 : 0 ≤ (val h * 2 ^ s + N) / 2 := by linarith only [h1']
      refine ⟨⌊(val h * 2 ^ s + N) / 2⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt h0]; linarith only [h3]
      · rw [div_le_iff₀ hs0]; linarith only [Nat.floor_le h0]
      · rw [le_div_iff₀ hs0]; linarith only [Nat.lt_floor_add_one ((val h * 2 ^ s + N) / 2)]
  have hpm : T / q < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hT)
  have hTq : T / q * q + T % q = T := by rw [mul_comm]; exact Nat.div_add_mod T q
  have htq := Nat.mod_lt T hq
  have ha : (pieceLo s N q (T / q) : ℝ) ≤ val h := by
    refine le_trans ?_ t1
    unfold pieceLo; push_cast
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have : ((T / q * q : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : T / q * q ≤ T)
    push_cast at this; linarith only [this]
  have hb : val h ≤ (pieceLo s N q (T / q + 1) : ℝ) := by
    refine t2.trans ?_
    unfold pieceLo; push_cast
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have : ((T + 1 : ℕ) : ℝ) ≤ ((T / q * q + q : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this; linarith only [this]
  have hc := List.all_eq_true.1 hp (T / q) (List.mem_range.2 hpm)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlo, hTok⟩, he⟩, hall⟩ := hc
  generalize CellC.lo _ (T / q) = lp at hlo he hall
  rw [← hA] at hall
  obtain ⟨yf, -, -, ye⟩ := Tr.specFM m₀ hf ha hb (getD_dq hfin) S hTok
  rw [hS _ (by simpa using hl)] at ye
  have hD := chebZOK_spec hz (List.all_eq_true.1 hall (T % q) (List.mem_range.2 htq)) (x := val h)
    (by rw [hTq]; exact t1) (by rw [hTq]; exact t2)
  refine ⟨yf, _, _, ha, hb, ?_⟩
  have hTy := tayOK_spec htay hr
  have hsT : |(σ : ℝ) * pv (fixP Sz) (val h) - σ * erf (c + val h)| ≤ |(σ : ℝ)| * e₀ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hTy (abs_nonneg _)
  rw [cellD, pv_padd, pv_padd, pv_psmul] at hD
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at hD
  push_cast at hD
  have e : val (S.fltFM m₀ h ws) - (κ + σ * erf (c + val h)) =
      (val (S.fltFM m₀ h ws) - pv (ws.map dq) (val h)) +
      (pv (ws.map dq) (val h) + -(κ : ℝ) + -(σ : ℝ) * pv (fixP Sz) (val h)) +
      (σ * pv (fixP Sz) (val h) - σ * erf (c + val h)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have he' := (Rat.cast_le (K := ℝ)).2 he
  have hlo' := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).2 hlo)
    (by exact_mod_cast hB : (0 : ℝ) ≤ B)
  push_cast at he'
  linarith only [ye, hD, hsT, he', hlo']

end Mathri.Erf
