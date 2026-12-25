/-
A cell of a function `κ + σ·erf` (`erf` itself, or `erfc = 1 - erf`) evaluated in binary32 by a
scheme `t` of low degree (`Mathri.Erf.Tr.quad`, `Mathri.Erf.Tr.lin`), to nearest: `cell32OK` decides that on
each of `m` pieces of the cell the computed value lies within `ρ·low a b` of the function, `low a b` a
lower bound of the function's magnitude on the piece. As `Mathri.Erf.cellOK` for binary64, but the
rounding errors (`Mathri.Erf.Tr.bnd32`) and the distance of the coefficients to `erf` share the bound as
they come.
-/
module

public import Mathri.Erf.F32.CellEst
public import Mathri.Erf.F32.Row.Tr

@[expose] public section

namespace Mathri.Erf

open Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.F32 (Fin32 val)

/-- The distance of the coefficients to the function's, as a polynomial. -/
def cellD32 (κ σ : ℚ) (ws : List ℕ) (S : List ℤ) : List ℚ :=
  padd (padd (ws.map dq32) [-κ]) (psmul (-σ) (fixP S))

/-- What is left of the bound on the piece `p` for the polynomial. -/
def cellRest (t : Tr) (σ ρ : ℚ) (ws : List ℕ) (C : CellC) (e₀ : ℚ) (p : ℕ) : ℚ :=
  ρ * C.lo p - |σ| * e₀ -
    (t.bnd32 (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1)) (ws.map dq32)).e

/-- The check of a cell of radius `r`. -/
def cell32OK (t : Tr) (κ σ ρ : ℚ) (low : ℚ → ℚ → ℚ) (ws : List ℕ) (C : CellC) (e₀ r : ℚ) : Bool :=
  ws.all isFinW32 && decide (0 < C.m) && decide (0 < C.q) &&
    decide (r = (C.m * C.q : ℕ) / 2 ^ C.s) &&
    isZ 160 (cellD32 κ σ ws C.S) && decide (toZ 160 (cellD32 κ σ ws C.S) = C.A) && decide (0 ≤ ρ) &&
    (List.range C.m).all fun p =>
      decide (C.lo p ≤ low (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1))) &&
      t.ok32 (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1)) (ws.map dq32) &&
      (List.range C.q).all fun i =>
        chebZOK C.A 160 C.s (C.m * C.q) (cellRest t σ ρ ws C e₀ p) (p * C.q + i)

/-- **A cell**: some piece holds `h`, and there the computed value is close. -/
theorem cell32OK_spec {t : Tr} {κ σ ρ c r e₀ : ℚ} {low : ℚ → ℚ → ℚ} {ws : List ℕ} {C : CellC}
    {M n : ℕ} (ht : ∀ h : ℝ, t.real h (ws.map dq32) = pv (ws.map dq32) h)
    (htay : tayOK c r M n C.S e₀ = true)
    (hok : cell32OK t κ σ ρ low ws C e₀ r = true) {h : Binary32} (hf : Fin32 h) (hr : |val h| ≤ r) :
    Fin32 (t.flt32 h ws) ∧ ∃ a b : ℚ, a ≤ val h ∧ val h ≤ b ∧
      |val (t.flt32 h ws) - (κ + σ * erf (c + val h))| ≤ ρ * low a b := by
  simp only [cell32OK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hfin, hm⟩, hq⟩, hrs⟩, hz⟩, hA⟩, hB⟩, hp⟩ := hok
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
  obtain ⟨⟨hlo, hTok⟩, hall⟩ := hc
  unfold cellRest at hall
  generalize CellC.lo _ (T / q) = lp at hlo hall
  rw [← hA] at hall
  obtain ⟨yf, -, -, ye⟩ := Tr.spec32 hf ha hb (getD_dq32 hfin) t hTok
  rw [ht] at ye
  have hD := chebZOK_spec hz (List.all_eq_true.1 hall (T % q) (List.mem_range.2 htq)) (x := val h)
    (by rw [hTq]; exact t1) (by rw [hTq]; exact t2)
  refine ⟨yf, _, _, ha, hb, ?_⟩
  have hTy := tayOK_spec htay hr
  have hsT : |(σ : ℝ) * pv (fixP Sz) (val h) - σ * erf (c + val h)| ≤ |(σ : ℝ)| * e₀ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hTy (abs_nonneg _)
  rw [cellD32, pv_padd, pv_padd, pv_psmul] at hD
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at hD
  push_cast at hD
  have e : val (t.flt32 h ws) - (κ + σ * erf (c + val h)) =
      (val (t.flt32 h ws) - pv (ws.map dq32) (val h)) +
      (pv (ws.map dq32) (val h) + -(κ : ℝ) + -(σ : ℝ) * pv (fixP Sz) (val h)) +
      (σ * pv (fixP Sz) (val h) - σ * erf (c + val h)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hlo' := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).2 hlo)
    (by exact_mod_cast hB : (0 : ℝ) ≤ ρ)
  linarith only [ye, hD, hsT, hlo']

/-- From a relative error to ulps. -/
theorem to_ulp32 {ρ : ℚ} {p : ℕ} (h0 : 0 ≤ ρ) (h : ρ * 2 ^ 24 ≤ 2 ^ p) {E d : ℝ}
    (hd : d ≤ ρ * |E|) : d ≤ 2 ^ (p : ℤ) * F32.ulp E := by
  have h' : (ρ : ℝ) * 2 ^ 24 ≤ 2 ^ p := by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have h0' : (0 : ℝ) ≤ ρ := by exact_mod_cast h0
  have u1 := F32.ulp_ge E
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
  have hu : 0 ≤ F32.ulp E := le_trans (by positivity) u1
  have e1 : |E| ≤ 2 ^ 24 * F32.ulp E := by linarith only [u1]
  have e2 := mul_le_mul_of_nonneg_left e1 h0'
  have e3 := mul_le_mul_of_nonneg_right h' hu
  rw [zpow_natCast]
  linarith only [hd, e2, e3]

end Mathri.Erf
