/-
The check of a cell of `erfc` for the binary32 rows (`Mathri.Erf.Row32`, docs/erfcf.md), relative to `erfc`
however small it is: `erf (c + h)` for `|h| ≤ r` is given by a polynomial in multiples of `2^-b`, within `2^-e`
(`CellR.tay`), with as many bits as the cell needs, and one such polynomial serves several schemes
(`CellR.part`): the rounding errors of the scheme (`Mathri.Erf.Tr.bnd32`) and the distance of its polynomial to
`1 - erf`, by Chebyshev coefficients on `q` parts, stay below `ρ` times a lower bound of `erfc`.
-/
module

public import Mathri.Erf.F32.CellEst
public import Mathri.Real.ErfK
public import Mathri.Erf.F32.Row.Tr
public import Mathri.Erf.ChebBnd

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.Erf Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- The data of a cell: the scale `b`, the error `2^-e`, the precision `n` of the enclosures, and the
polynomial. -/
structure CellR where
  b : ℕ
  e : ℕ
  n : ℕ
  S : List ℤ

/-- The polynomial of `erf`. -/
def CellR.pol (C : CellR) : List ℚ := C.S.map fun z : ℤ => (z : ℚ) / 2 ^ C.b

/-- It is `erf (c + h)` within `2^-e` for `|h| ≤ r`. -/
def CellR.tay (C : CellR) (c r : ℚ) : Bool :=
  decide (pabs (erfU c) r ≤ 1) &&
    decide (erfCellErrK C.n c r C.pol 9 C.n 1 ≤ 1 / 2 ^ C.e)

/-- A lower bound of `erfc` on the cell. -/
def CellR.low (C : CellR) (r : ℚ) : ℚ :=
  1 - C.pol.headD 0 - pabs (0 :: C.pol.tail) r - 1 / 2 ^ C.e

/-- The scheme `t` on the words `ws` is within `ρ·erfc`, on `q` parts of `[-r, r]`, `r = q/2^s`. -/
def CellR.part (C : CellR) (t : Tr) (ws : List ℕ) (r ρ : ℚ) (s q : ℕ) : Bool :=
  ws.all isFinW32 && decide (0 < q) && decide (r = q / 2 ^ s) && decide (0 ≤ ρ) &&
    t.ok32 (-r) r (ws.map dq32) && isZ 160 (padd (padd (ws.map dq32) [-1]) C.pol) &&
    (List.range q).all (chebZOK (toZ 160 (padd (padd (ws.map dq32) [-1]) C.pol)) 160 s q
      (ρ * C.low r - 1 / 2 ^ C.e - (t.bnd32 (-r) r (ws.map dq32)).e))

/-- Some part holds `h`. -/
private theorem exists_part {s q : ℕ} (hq : 0 < q) {h : ℝ} (hr : |h| ≤ (q : ℝ) / 2 ^ s) :
    ∃ T < q, (2 * T - q : ℝ) / 2 ^ s ≤ h ∧ h ≤ (2 * T + 2 - q) / 2 ^ s := by
  have hs0 : (0 : ℝ) < 2 ^ s := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h2' := (le_div_iff₀ hs0).1 h2
  have h1' : -(q : ℝ) ≤ h * 2 ^ s := by rwa [neg_div', div_le_iff₀ hs0] at h1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rcases h2'.eq_or_lt with h3 | h3
  · refine ⟨q - 1, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hs0, h3]; push_cast [Nat.cast_sub hq]; linarith only
    · rw [le_div_iff₀ hs0, h3]; push_cast [Nat.cast_sub hq]; linarith only
  · have h0 : 0 ≤ (h * 2 ^ s + q) / 2 := by linarith only [h1']
    refine ⟨⌊(h * 2 ^ s + q) / 2⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0]; linarith only [h3]
    · rw [div_le_iff₀ hs0]; linarith only [Nat.floor_le h0]
    · rw [le_div_iff₀ hs0]; linarith only [Nat.lt_floor_add_one ((h * 2 ^ s + q) / 2)]

/-- **A cell**: the computed value is within `ρ·erfc (c + h)`. -/
theorem CellR.spec (f : Bool) {C : CellR} {c r ρ : ℚ} {t : Tr} {ws : List ℕ} {s q : ℕ} (htay : C.tay c r = true)
    (hok : C.part t ws r ρ s q = true) (ht : ∀ h : ℝ, t.real h (ws.map dq32) = pv (ws.map dq32) h)
    {h : Binary32} (hf : Fin32 h) (hr : |val h| ≤ r) :
    Fin32 (t.flt32 f h ws) ∧ |val (t.flt32 f h ws) - erfc (c + val h)| ≤ ρ * erfc (c + val h) := by
  simp only [CellR.tay, Bool.and_eq_true, decide_eq_true_eq] at htay
  obtain ⟨hU, hT⟩ := htay
  simp only [CellR.part, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfin, hq⟩, hrq⟩, hρ⟩, hTok⟩, hz⟩, hall⟩ := hok
  -- the polynomial of `erf`
  have hS : |pv C.pol (val h) - erf (c + val h)| ≤ 1 / 2 ^ C.e := by
    have k1 := abs_sub_erf_le_cellErrK (P := C.pol) (n := C.n) C.n (by norm_num : 0 < 9) one_pos hU hr
    have k3 := (Rat.cast_le (K := ℝ)).2 hT
    push_cast at k3
    exact k1.trans k3
  -- the lower bound
  have hl : (C.low r : ℝ) ≤ erfc (c + val h) := by
    have h1 := (abs_le.1 (abs_pv_le hr (0 :: C.pol.tail))).2
    have h2 : pv C.pol (val h) = C.pol.headD 0 + pv (0 :: C.pol.tail) (val h) := by
      cases C.pol with
      | nil => simp
      | cons a l => simp only [List.tail_cons, List.headD_cons, pv_cons]; push_cast; ring
    rw [h2] at hS
    unfold CellR.low erfc; push_cast
    linarith only [(abs_le.1 hS).1, h1]
  -- the scheme
  obtain ⟨n1, n2⟩ := abs_le.1 hr
  obtain ⟨yf, -, -, ye⟩ := Tr.spec32 f hf (by push_cast; exact n1) n2 (getD_dq32 hfin) t hTok
  rw [ht] at ye
  obtain ⟨T, hT', t1, t2⟩ := exists_part (s := s) hq (h := val h) (by
    rw [hrq] at hr; push_cast at hr; exact hr)
  have hD := chebZOK_spec hz (List.all_eq_true.1 hall T (List.mem_range.2 hT')) t1 t2
  rw [pv_padd, pv_padd] at hD
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at hD
  push_cast at hD
  refine ⟨yf, ?_⟩
  have e : val (t.flt32 f h ws) - erfc (c + val h) =
      (val (t.flt32 f h ws) - pv (ws.map dq32) (val h)) + (pv (ws.map dq32) (val h) + -1 + pv C.pol (val h)) +
        -(pv C.pol (val h) - erf (c + val h)) := by unfold erfc; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  have h3 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ ρ by exact_mod_cast hρ)
  linarith only [ye, hD, hS, h3]

end Mathri.Erfc
