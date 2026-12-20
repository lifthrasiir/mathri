/-
The error function on a cell `[c - r, c + r]`, for the piecewise polynomial kernels of `erf` and
`erfc`. The function itself is FloatLib's (`FloatLib.Numerics.erf = 2/√π ∫₀ˣ e^(-t²)`, `erfc`,
`erfcx`), with its enclosures at rational points (`FloatLib.Numerics.Enclosure`).

* `erf_add`: `erf (c + h) = erf c + 2/√π·e^(-c²)·∫₀ʰ e^(u(s))`, `u(s) = -2cs - s²` (`erfU c`).
* `erfCellErr`: a computable bound on `|P(h) - erf (c + h)|` for `|h| ≤ r`, from the enclosures of
  `erf c` and `2/√π·e^(-c²)` at precision `n`, Taylor's polynomial of `exp` of degree `M - 1`
  composed with `u` and integrated (`Mathri.Real.abs_integral_exp_pv_sub_le`), and the remaining
  polynomial bounded on `m` pieces of `[-r, r]` (`Mathri.Real.pbnd`): `abs_sub_erf_le_cellErr`.
-/
module

public import Mathri.Real.ListPoly
public import FloatLib.Numerics.Enclosure.Special.Erf
public import FloatLib.Numerics.Enclosure.Elementary.LogAddExp

@[expose] public section

namespace Mathri.Real

open FloatLib.Numerics

/-- `-2cs - s²`. -/
def erfU (c : ℚ) : List ℚ := [0, -2 * c, -1]

theorem pv_erfU (c : ℚ) (s : ℝ) : pv (erfU c) s = -(2 * c * s) - s ^ 2 := by
  simp [erfU]; ring

private theorem integral_add_shift (c h : ℝ) :
    (∫ t in (0 : ℝ)..c + h, Real.exp (-t ^ 2)) =
      (∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) + ∫ s in (0 : ℝ)..h, Real.exp (-(s + c) ^ 2) := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_comp_add_right (fun t => Real.exp (-t ^ 2)) c, zero_add,
    add_comm h c, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

/-- **The error function around `c`.** -/
theorem erf_add (c : ℚ) (h : ℝ) :
    erf (c + h) = erf c + 2 / √Real.pi * Real.exp (-(c : ℝ) ^ 2) *
      ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s) := by
  unfold erf
  rw [integral_add_shift]
  have hfun : (fun s : ℝ => Real.exp (-(s + c) ^ 2)) =
      fun s => Real.exp (-(c : ℝ) ^ 2) * Real.exp (pv (erfU c) s) := by
    funext s; rw [pv_erfU, ← Real.exp_add]; congr 1; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-! ## The bound on a cell -/

/-- `q` rounded down to a multiple of `2^-96`. -/
def rdy (q : ℚ) : ℚ := (⌊q * 2 ^ 96⌋ : ℚ) / 2 ^ 96

/-- The enclosure of `2/√π·e^(-c²)` at precision `n`. -/
def erfKEncl (c : ℚ) (n : ℕ) : RationalInterval :=
  (Enclosure.expNeg (c ^ 2) n).divPositive (Enclosure.sqrtPiQuarter n)

/-- A center and a radius of an enclosure. -/
def enclMid (I : RationalInterval) : ℚ × ℚ :=
  let e := rdy ((I.lo + I.hi) / 2)
  (e, max (I.hi - e) (e - I.lo))

theorem abs_sub_enclMid {I : RationalInterval} {x : ℝ} (h : I.Contains x) :
    |x - (enclMid I).1| ≤ (enclMid I).2 := by
  obtain ⟨h1, h2⟩ := h
  simp only [enclMid]
  push_cast
  rw [abs_le]; constructor
  · have := le_max_right ((I.hi : ℝ) - (rdy ((I.lo + I.hi) / 2) : ℚ))
      ((rdy ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith
  · have := le_max_left ((I.hi : ℝ) - (rdy ((I.lo + I.hi) / 2) : ℚ))
      ((rdy ((I.lo + I.hi) / 2) : ℚ) - I.lo)
    linarith

theorem erfKEncl_contains (c : ℚ) (n : ℕ) :
    (erfKEncl c n).Contains (2 / √Real.pi * Real.exp (-(c : ℝ) ^ 2)) := by
  have h1 := (Enclosure.converges_expNeg (sq_nonneg c)).contains n
  have h2 := Enclosure.converges_sqrtPiQuarter.contains n
  have h := RationalInterval.contains_divPositive h1 h2 (Enclosure.sqrtPiQuarter_lo_pos n)
  have heq : Real.exp (-((c ^ 2 : ℚ) : ℝ)) / √(Real.pi / 4) =
      2 / √Real.pi * Real.exp (-(c : ℝ) ^ 2) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast
    have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
  rw [heq] at h
  exact h

/-- The polynomial left after the enclosures: `P - e₀ - K₀·J`. -/
def erfCellD (c : ℚ) (P : List ℚ) (M n : ℕ) : List ℚ :=
  padd P (psmul (-1) (padd [(enclMid (Enclosure.erf c n)).1]
    (psmul (enclMid (erfKEncl c n)).1 (pint (pexpT (erfU c) M)))))

/-- **The bound on a cell**: `|P(h) - erf (c + h)|` for `|h| ≤ r`. -/
def erfCellErr (c r : ℚ) (P : List ℚ) (M n m : ℕ) : ℚ :=
  let E := enclMid (Enclosure.erf c n)
  let K := enclMid (erfKEncl c n)
  let J := pint (pexpT (erfU c) M)
  let U := pabs (erfU c) r
  pbnd (erfCellD c P M n) (-r) (2 * r / m) m + E.2 + K.2 * pabs J r +
    (|K.1| + K.2) * (U ^ M * ((M + 1) / (M.factorial * M)) * r)

theorem abs_sub_erf_le_cellErr {c r : ℚ} {P : List ℚ} {M n m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (hU : pabs (erfU c) r ≤ 1) {h : ℝ} (hh : |h| ≤ r) :
    |pv P h - erf (c + h)| ≤ erfCellErr c r P M n m := by
  have hr0 : (0 : ℝ) ≤ r := (abs_nonneg h).trans hh
  set E := enclMid (Enclosure.erf c n) with hE
  set K := enclMid (erfKEncl c n) with hK
  set J := pint (pexpT (erfU c) M) with hJ
  set U := pabs (erfU c) r with hUd
  set I := ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s) with hI
  set k := 2 / √Real.pi * Real.exp (-(c : ℝ) ^ 2) with hk
  have hE1 : |erf c - E.1| ≤ E.2 := abs_sub_enclMid ((Enclosure.converges_erf c).contains n)
  have hK1 : |k - K.1| ≤ K.2 := abs_sub_enclMid (erfKEncl_contains c n)
  have hD : pv (erfCellD c P M n) h = pv P h - (E.1 + K.1 * pv J h) := by
    simp only [erfCellD, pv_padd, pv_psmul, pv_cons, pv_nil]; push_cast; ring
  -- the polynomial on the pieces
  have hpb : |pv (erfCellD c P M n) h| ≤ pbnd (erfCellD c P M n) (-r) (2 * r / m) m := by
    have hw : (0 : ℚ) ≤ 2 * r / m := by
      have : (0 : ℚ) ≤ r := by exact_mod_cast hr0
      positivity
    refine abs_pv_le_pbnd _ hw m (-r) ?_ ?_
    · push_cast; linarith [neg_abs_le h]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp; linarith [le_abs_self h]
  -- the integral
  have hJI : |I - pv J h| ≤ (U : ℝ) ^ M * ((M + 1 : ℝ) / (M.factorial * M)) * r := by
    have := abs_integral_exp_pv_sub_le (erfU c) hM (U := U) (h := h) (fun s hs => by
      refine abs_pv_le ?_ _
      rcases Set.mem_uIcc.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_le]; constructor <;> linarith [le_abs_self h]
      · rw [abs_le]; constructor <;> linarith [neg_abs_le h]) (by exact_mod_cast hU)
    refine this.trans ?_
    have : (0 : ℝ) ≤ (U : ℝ) ^ M * ((M + 1 : ℝ) / (M.factorial * M)) := by
      have : (0 : ℝ) ≤ U := by exact_mod_cast pabs_nonneg (by exact_mod_cast hr0) _
      positivity
    exact mul_le_mul_of_nonneg_left hh this
  have hJb : |pv J h| ≤ pabs J r := abs_pv_le hh J
  have hkb : |k| ≤ |K.1| + K.2 := by
    have := abs_sub_abs_le_abs_sub k K.1; push_cast at this ⊢; linarith
  -- the sum
  rw [erf_add, ← hk]
  have hsplit : pv P h - (erf c + k * I) = pv (erfCellD c P M n) h + (E.1 - erf c) +
      ((K.1 - k) * pv J h + k * (pv J h - I)) := by rw [hD]; ring
  rw [hsplit]
  simp only [erfCellErr]
  push_cast
  have t1 : |(E.1 : ℝ) - erf c| ≤ E.2 := by rw [abs_sub_comm]; exact hE1
  have t2 : |((K.1 : ℝ) - k) * pv J h| ≤ K.2 * pabs J r := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hK1 hJb (abs_nonneg _) ((abs_nonneg _).trans hK1)
  have t3 : |k * (pv J h - I)| ≤ (|K.1| + K.2) * (U ^ M * ((M + 1) / (M.factorial * M)) * r) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hkb hJI (abs_nonneg _) ((abs_nonneg _).trans hkb)
  push_cast at t2 t3
  calc _ ≤ |pv (erfCellD c P M n) h| + |(E.1 : ℝ) - erf c| +
        (|((K.1 : ℝ) - k) * pv J h| + |k * (pv J h - I)|) := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        · exact abs_add_le _ _
        · exact abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## Near zero -/

/-- The coefficients of `∫₀ᵃ e^(-t²)/a` in `w = a²`: `(-1)^j/(j!·(2j + 1))`, `j < N`. -/
def erfT (N : ℕ) : List ℚ :=
  (List.range N).map fun j : ℕ => (-1 : ℚ) ^ j / ((j.factorial : ℚ) * (2 * j + 1))

/-- The enclosure of `2/√π` at precision `n`. -/
def erfK0Encl (n : ℕ) : RationalInterval :=
  (⟨1, 1⟩ : RationalInterval).divPositive (Enclosure.sqrtPiQuarter n)

theorem erfK0Encl_contains (n : ℕ) : (erfK0Encl n).Contains (2 / √Real.pi) := by
  have h1 : (⟨1, 1⟩ : RationalInterval).Contains 1 := ⟨by simp, by simp⟩
  have h := RationalInterval.contains_divPositive h1
    (Enclosure.converges_sqrtPiQuarter.contains n) (Enclosure.sqrtPiQuarter_lo_pos n)
  have heq : (1 : ℝ) / √(Real.pi / 4) = 2 / √Real.pi := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
  rw [heq] at h
  exact h

/-- **The bound near zero**: `|Q(a²) - erf a/a|` for `0 < a`, `a² ≤ W`. -/
def erfSmallErr (qs : List ℚ) (W : ℚ) (N n m : ℕ) : ℚ :=
  let K := enclMid (erfK0Encl n)
  pbnd (padd qs (psmul (-K.1) (erfT N))) 0 (W / m) m + K.2 * pabs (erfT N) W +
    (|K.1| + K.2) * (W ^ N / (N.factorial * (2 * N + 1)))

theorem erf_div_series {a : ℝ} (ha : 0 < a) (N : ℕ) :
    |(∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - pv (erfT N) (a ^ 2)| ≤
      a ^ (2 * N) / (N.factorial * (2 * N + 1)) := by
  have h := abs_integral_exp_neg_sq_sub_sum_le N ha.le
  have hs : ∑ k ∈ Finset.range N, (-1) ^ k * a ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)) =
      a * pv (erfT N) (a ^ 2) := by
    rw [erfT, pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [pow_succ, ← pow_mul]; ring
  rw [hs] at h
  have e : (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - pv (erfT N) (a ^ 2) =
      ((∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) - a * pv (erfT N) (a ^ 2)) / a := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

theorem abs_sub_erf_div_le {qs : List ℚ} {W : ℚ} {N n m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a)
    (hW : a ^ 2 ≤ W) : |pv qs (a ^ 2) - erf a / a| ≤ erfSmallErr qs W N n m := by
  set K := enclMid (erfK0Encl n) with hK
  set T := erfT N with hT
  set k := 2 / √Real.pi with hk
  set G := (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a with hG
  have hK1 : |k - K.1| ≤ K.2 := abs_sub_enclMid (erfK0Encl_contains n)
  have hkb : |k| ≤ |K.1| + K.2 := by
    have := abs_sub_abs_le_abs_sub k K.1; push_cast at this ⊢; linarith
  have hser := erf_div_series ha N
  have hw0 : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
  have hW0 : (0 : ℝ) ≤ W := hw0.trans hW
  have herf : erf a / a = k * G := by unfold erf; rw [hG, hk]; ring
  have hD : pv (padd qs (psmul (-K.1) T)) (a ^ 2) = pv qs (a ^ 2) - K.1 * pv T (a ^ 2) := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  have hpb : |pv (padd qs (psmul (-K.1) T)) (a ^ 2)| ≤ pbnd (padd qs (psmul (-K.1) T)) 0 (W / m) m := by
    have hw : (0 : ℚ) ≤ W / m := by
      have : (0 : ℚ) ≤ W := by exact_mod_cast hW0
      positivity
    refine abs_pv_le_pbnd _ hw m 0 (by push_cast; exact hw0) ?_
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast; field_simp; linarith
  have hTb : |pv T (a ^ 2)| ≤ pabs T W := abs_pv_le (by rw [abs_of_nonneg hw0]; exact hW) T
  have hR : a ^ (2 * N) / (N.factorial * (2 * N + 1)) ≤ (W : ℝ) ^ N / (N.factorial * (2 * N + 1)) := by
    rw [pow_mul]; gcongr
  rw [herf]
  have hsplit : pv qs (a ^ 2) - k * G = pv (padd qs (psmul (-K.1) T)) (a ^ 2) +
      (K.1 - k) * pv T (a ^ 2) + k * (pv T (a ^ 2) - G) := by rw [hD]; ring
  rw [hsplit]
  simp only [erfSmallErr]
  push_cast
  have t2 : |((K.1 : ℝ) - k) * pv T (a ^ 2)| ≤ K.2 * pabs T W := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hK1 hTb (abs_nonneg _) ((abs_nonneg _).trans hK1)
  have t3 : |k * (pv T (a ^ 2) - G)| ≤ (|K.1| + K.2) * (W ^ N / (N.factorial * (2 * N + 1))) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hkb (hser.trans hR) (abs_nonneg _) ((abs_nonneg _).trans hkb)
  push_cast at t2 t3
  calc _ ≤ |pv (padd qs (psmul (-K.1) T)) (a ^ 2)| + |((K.1 : ℝ) - k) * pv T (a ^ 2)| +
        |k * (pv T (a ^ 2) - G)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith

end Mathri.Real
