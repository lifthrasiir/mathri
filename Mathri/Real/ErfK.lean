/-
`Mathri.Real.erfCellErr` with the centres of the enclosures rounded to multiples of `2^-k` instead
of `2^-96` (`erfCellErrK k`), for the cells of the correctly rounded binary64 `erf`, which need
bounds near `2^-126`: `abs_sub_erf_le_cellErrK`.
-/
module

public import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Real

open FloatLib.Numerics

/-- `q` rounded down to a multiple of `2^-k`. -/
def rdyK (k : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ k⌋ : ℚ) / 2 ^ k

/-- A center (a multiple of `2^-k`) and a radius of an enclosure. -/
def enclMidK (k : ℕ) (I : RationalInterval) : ℚ × ℚ :=
  let e := rdyK k ((I.lo + I.hi) / 2)
  (e, max (I.hi - e) (e - I.lo))

theorem abs_sub_enclMidK (k : ℕ) {I : RationalInterval} {x : ℝ} (h : I.Contains x) :
    |x - (enclMidK k I).1| ≤ (enclMidK k I).2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [enclMidK]
  push_cast
  rw [abs_le]; constructor
  · have := le_max_right ((I.hi : ℝ) - (rdyK k ((I.lo + I.hi) / 2) : ℚ))
      ((rdyK k ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith only [this, h1, h2]
  · have := le_max_left ((I.hi : ℝ) - (rdyK k ((I.lo + I.hi) / 2) : ℚ))
      ((rdyK k ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith only [this, h1, h2]

/-- The polynomial left after the enclosures: `P - e₀ - K₀·J`. -/
def erfCellDK (k : ℕ) (c : ℚ) (P : List ℚ) (M n : ℕ) : List ℚ :=
  padd P (psmul (-1) (padd [(enclMidK k (Enclosure.erf c n)).1]
    (psmul (enclMidK k (erfKEncl c n)).1 (pint (pexpT (erfU c) M)))))

/-- **The bound on a cell**: `|P(h) - erf (c + h)|` for `|h| ≤ r`. -/
def erfCellErrK (k : ℕ) (c r : ℚ) (P : List ℚ) (M n m : ℕ) : ℚ :=
  let E := enclMidK k (Enclosure.erf c n)
  let K := enclMidK k (erfKEncl c n)
  let J := pint (pexpT (erfU c) M)
  let U := pabs (erfU c) r
  pbnd (erfCellDK k c P M n) (-r) (2 * r / m) m + E.2 + K.2 * pabs J r +
    (|K.1| + K.2) * (U ^ M * ((M + 1) / (M.factorial * M)) * r)

theorem abs_sub_erf_le_cellErrK (k : ℕ) {c r : ℚ} {P : List ℚ} {M n m : ℕ} (hM : 0 < M)
    (hm : 0 < m) (hU : pabs (erfU c) r ≤ 1) {h : ℝ} (hh : |h| ≤ r) :
    |pv P h - erf (c + h)| ≤ erfCellErrK k c r P M n m := by
  have hr0 : (0 : ℝ) ≤ r := (abs_nonneg h).trans hh
  set E := enclMidK k (Enclosure.erf c n) with hE
  set K := enclMidK k (erfKEncl c n) with hK
  set J := pint (pexpT (erfU c) M) with hJ
  set U := pabs (erfU c) r with hUd
  set I := ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s) with hI
  set kk := 2 / √Real.pi * Real.exp (-(c : ℝ) ^ 2) with hk
  have hE1 : |erf c - E.1| ≤ E.2 := abs_sub_enclMidK k ((Enclosure.converges_erf c).contains n)
  have hK1 : |kk - K.1| ≤ K.2 := abs_sub_enclMidK k (erfKEncl_contains c n)
  have hD : pv (erfCellDK k c P M n) h = pv P h - (E.1 + K.1 * pv J h) := by
    simp only [erfCellDK, pv_padd, pv_psmul, pv_cons, pv_nil]; push_cast; ring
  have hpb : |pv (erfCellDK k c P M n) h| ≤ pbnd (erfCellDK k c P M n) (-r) (2 * r / m) m := by
    have hw : (0 : ℚ) ≤ 2 * r / m := by
      have : (0 : ℚ) ≤ r := by exact_mod_cast hr0
      positivity
    refine abs_pv_le_pbnd _ hw m (-r) ?_ ?_
    · push_cast; linarith only [neg_abs_le h, hh]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp; linarith only [le_abs_self h, hh]
  have hJI : |I - pv J h| ≤ (U : ℝ) ^ M * ((M + 1 : ℝ) / (M.factorial * M)) * r := by
    have := abs_integral_exp_pv_sub_le (erfU c) hM (U := U) (h := h) (fun s hs => by
      refine abs_pv_le ?_ _
      rcases Set.mem_uIcc.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_le]; constructor <;> linarith only [le_abs_self h, neg_abs_le h, hh, a, b, hr0]
      · rw [abs_le]; constructor <;> linarith only [le_abs_self h, neg_abs_le h, hh, a, b, hr0])
      (by exact_mod_cast hU)
    refine this.trans ?_
    have : (0 : ℝ) ≤ (U : ℝ) ^ M * ((M + 1 : ℝ) / (M.factorial * M)) := by
      have : (0 : ℝ) ≤ U := by exact_mod_cast pabs_nonneg (by exact_mod_cast hr0) _
      positivity
    exact mul_le_mul_of_nonneg_left hh this
  have hJb : |pv J h| ≤ pabs J r := abs_pv_le hh J
  have hkb : |kk| ≤ |K.1| + K.2 := by
    have := abs_sub_abs_le_abs_sub kk K.1; push_cast at this ⊢; linarith only [this, hK1]
  rw [erf_add, ← hk]
  have hsplit : pv P h - (erf c + kk * I) = pv (erfCellDK k c P M n) h + (E.1 - erf c) +
      ((K.1 - kk) * pv J h + kk * (pv J h - I)) := by rw [hD]; ring
  rw [hsplit]
  simp only [erfCellErrK]
  push_cast
  have t1 : |(E.1 : ℝ) - erf c| ≤ E.2 := by rw [abs_sub_comm]; exact hE1
  have t2 : |((K.1 : ℝ) - kk) * pv J h| ≤ K.2 * pabs J r := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hK1 hJb (abs_nonneg _) ((abs_nonneg _).trans hK1)
  have t3 : |kk * (pv J h - I)| ≤ (|K.1| + K.2) * (U ^ M * ((M + 1) / (M.factorial * M)) * r) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hkb hJI (abs_nonneg _) ((abs_nonneg _).trans hkb)
  push_cast at t2 t3
  have t4 := abs_add_le (pv (erfCellDK k c P M n) h + (E.1 - erf c))
    ((K.1 - kk) * pv J h + kk * (pv J h - I))
  have t5 := abs_add_le (pv (erfCellDK k c P M n) h) (E.1 - erf c)
  have t6 := abs_add_le ((K.1 - kk) * pv J h) (kk * (pv J h - I))
  linarith only [t1, t2, t3, t4, t5, t6, hpb]

end Mathri.Real
