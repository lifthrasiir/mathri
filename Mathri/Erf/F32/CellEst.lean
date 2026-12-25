/-
A cell of a function `κ + σ·erf` (`erf` itself, or `erfc = 1 - erf`) evaluated by Estrin's scheme of
degree 7, with FMA or without (`Mathri.Erf.Tr.fltF`), to nearest: `cellOK` decides that on each of `m` pieces of the cell the computed
value lies within `B·low a b` of the function, `low a b` a lower bound of the function's magnitude on
the piece `[a, b]` that the caller supplies. It adds the rounding errors (`Mathri.Erf.Tr.bnd2`, of both forms) and the
distance of the coefficients to `erf` around the center, given as multiples `S` of `2^-100`
(`Mathri.Erf.chebZOK`), which `tayOK` compares with Taylor's polynomial (`erfTay`), within `e₀`.
-/
module

public import Mathri.Erf.EstrinF
public import Mathri.Erf.ChebBnd
public import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- Taylor's polynomial of `erf (c + h)`, of degree `M`, from enclosures of precision `n`. -/
def erfTay (c : ℚ) (M n : ℕ) : List ℚ :=
  padd [(enclMid (Enclosure.erf c n)).1]
    (psmul (enclMid (erfKEncl c n)).1 (pint (pexpT (erfU c) M)))

/-- The error of Taylor's polynomial on `[-r, r]`. -/
def erfTayErr (c r : ℚ) (M n : ℕ) : ℚ := erfCellErr c r (erfTay c M n) M n 1

theorem erfTay_err {c r : ℚ} {M n : ℕ} (hM : 0 < M) (hU : pabs (erfU c) r ≤ 1) {h : ℝ}
    (hh : |h| ≤ r) : |pv (erfTay c M n) h - erf (c + h)| ≤ erfTayErr c r M n :=
  abs_sub_erf_le_cellErr hM one_pos hU hh

/-- A polynomial given by multiples of `2^-100`. -/
def fixP (S : List ℤ) : List ℚ := S.map fun z : ℤ => (z : ℚ) / 2 ^ 100

/-- `S` is `erf (c + h)` within `e₀` on `[-r, r]`. -/
def tayOK (c r : ℚ) (M n : ℕ) (S : List ℤ) (e₀ : ℚ) : Bool :=
  decide (0 < M) && decide (pabs (erfU c) r ≤ 1) &&
    decide (pabs (padd (fixP S) (psmul (-1) (erfTay c M n))) r + erfTayErr c r M n ≤ e₀)

theorem tayOK_spec {c r e₀ : ℚ} {M n : ℕ} {S : List ℤ} (hok : tayOK c r M n S e₀ = true) {h : ℝ}
    (hh : |h| ≤ r) : |pv (fixP S) h - erf (c + h)| ≤ e₀ := by
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hM, hU⟩, he⟩ := hok
  have h1 := erfTay_err (n := n) hM hU hh
  have h2 := abs_pv_le hh (padd (fixP S) (psmul (-1) (erfTay c M n)))
  rw [pv_padd, pv_psmul] at h2
  have he' := (Rat.cast_le (K := ℝ)).2 he
  have h3 := abs_sub_le (pv (fixP S) h) (pv (erfTay c M n) h) (erf (c + h))
  push_cast at h2 he'
  rw [show pv (fixP S) h + -1 * pv (erfTay c M n) h = pv (fixP S) h - pv (erfTay c M n) h by ring]
    at h2
  linarith only [h1, h2, h3, he']

/-- The ends of the piece `p`, `q` parts of width `2/2^s` of the `n` of `[-n/2^s, n/2^s]`. -/
def pieceLo (s n q p : ℕ) : ℚ := (2 * (p * q) - n) / 2 ^ s

/-- The distance of the coefficients to the function's, as a polynomial. -/
def cellD (κ σ : ℚ) (ws : List ℕ) (S : List ℤ) : List ℚ :=
  padd (padd (ws.map dq) [-κ]) (psmul (-σ) (fixP S))

/-- What a cell's check is given, so that the kernel evaluates nothing twice: the function around the
center (`tayOK`), the polynomial `cellD` in multiples of `2^-160`, and a lower bound of the function's
magnitude on each piece, a multiple of `2^-80`; the cell is `m` pieces of `q` parts of width
`2/2^s`. -/
structure CellC where
  s : ℕ
  m : ℕ
  q : ℕ
  S : List ℤ
  A : List ℤ
  L : List ℕ

/-- The bound on the piece `p`. -/
def CellC.lo (C : CellC) (p : ℕ) : ℚ := C.L.getD p 0 / 2 ^ 80

/-- The check of a cell of radius `r`: on each piece the rounding errors take at most
9/16 of the bound, and the polynomial, on each of its parts, the rest. -/
def cellOK (κ σ B : ℚ) (low : ℚ → ℚ → ℚ) (ws : List ℕ) (C : CellC) (e₀ r : ℚ) : Bool :=
  ws.all isFinW && decide (ws.length = 8) && decide (0 < C.m) && decide (0 < C.q) &&
    decide (r = (C.m * C.q : ℕ) / 2 ^ C.s) &&
    isZ 160 (cellD κ σ ws C.S) && decide (toZ 160 (cellD κ σ ws C.S) = C.A) && decide (0 ≤ B) &&
    (List.range C.m).all fun p =>
      decide (C.lo p ≤ low (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1))) &&
      Tr.est8.ok2 (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1)) (ws.map dq) &&
      decide ((Tr.est8.bnd2 (pieceLo C.s (C.m * C.q) C.q p) (pieceLo C.s (C.m * C.q) C.q (p + 1))
        (ws.map dq)).e + |σ| * e₀ ≤ 9 / 16 * (B * C.lo p)) &&
      (List.range C.q).all fun t =>
        chebZOK C.A 160 C.s (C.m * C.q) (7 / 16 * (B * C.lo p)) (p * C.q + t)

/-- **A cell**: some piece holds `h`, and there the computed value is close. -/
theorem cellOK_spec (f : Bool) {κ σ B c r e₀ : ℚ} {low : ℚ → ℚ → ℚ} {ws : List ℕ} {C : CellC}
    {M n : ℕ} (htay : tayOK c r M n C.S e₀ = true)
    (hok : cellOK κ σ B low ws C e₀ r = true) {h : Binary64} (hf : Fin64 h) (hr : |val h| ≤ r) :
    Fin64 (Tr.est8.fltF f h ws) ∧ ∃ a b : ℚ, a ≤ val h ∧ val h ≤ b ∧
      |val (Tr.est8.fltF f h ws) - (κ + σ * erf (c + val h))| ≤ B * low a b := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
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
  obtain ⟨yf, -, -, ye⟩ := Tr.spec2 f hf ha hb (getD_dq hfin) Tr.est8 hTok
  rw [Tr.est8_real _ (by simpa using hl)] at ye
  have hD := chebZOK_spec hz (List.all_eq_true.1 hall (T % q) (List.mem_range.2 htq)) (x := val h)
    (by rw [hTq]; exact t1) (by rw [hTq]; exact t2)
  refine ⟨yf, _, _, ha, hb, ?_⟩
  have hTy := tayOK_spec htay hr
  have hsT : |(σ : ℝ) * pv (fixP Sz) (val h) - σ * erf (c + val h)| ≤ |(σ : ℝ)| * e₀ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hTy (abs_nonneg _)
  rw [cellD, pv_padd, pv_padd, pv_psmul] at hD
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at hD
  push_cast at hD
  have e : val (Tr.est8.fltF f h ws) - (κ + σ * erf (c + val h)) =
      (val (Tr.est8.fltF f h ws) - pv (ws.map dq) (val h)) +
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
