/-
The scaled complementary error function `erfcx x = e^(x²)·erfc x` on a cell `[c - r, c + r]`, for
the piecewise polynomial kernel of `erfc` (`erfc x = e^(-x²)·erfcx x`).

* `erfcx_add`: `erfcx (c + h) = e^(v(h))·(erfcx c - 2/√π·∫₀ʰ e^(u(s)))`, `v(h) = 2ch + h²`
  (`erfcxV c`), `u(s) = -2cs - s²` (`Mathri.Real.erfU c`).
* `erfcxCellErr`: a computable bound on `|P(h) - erfcx (c + h)|` for `|h| ≤ r`, from the enclosures of
  `erfcx c` and `2/√π`, Taylor's polynomials of `exp` of degree `M - 1` composed with `v` and with
  `u` (integrated), and the remaining polynomial bounded on `m` pieces of `[-r, r]`:
  `abs_sub_erfcx_le_cellErr`.
-/
module

public import Mathri.Real.Erf
public import FloatLib.Numerics.Enclosure.Special.Erfcx

@[expose] public section

namespace Mathri.Real

open FloatLib.Numerics

/-- `2cs + s²`. -/
def erfcxV (c : ℚ) : List ℚ := [0, 2 * c, 1]

theorem pv_erfcxV (c : ℚ) (s : ℝ) : pv (erfcxV c) s = 2 * c * s + s ^ 2 := by
  simp [erfcxV]; ring

theorem erfc_eq_exp_mul_erfcx (x : ℝ) : erfc x = Real.exp (-x ^ 2) * erfcx x := by
  rw [erfcx, ← mul_assoc, ← Real.exp_add]; simp

/-- **The scaled complementary error function around `c`.** -/
theorem erfcx_add (c : ℚ) (h : ℝ) :
    erfcx (c + h) = Real.exp (pv (erfcxV c) h) *
      (erfcx c - 2 / √Real.pi * ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s)) := by
  unfold erfcx erfc
  rw [erf_add, pv_erfcxV]
  have e1 : Real.exp (((c : ℝ) + h) ^ 2) = Real.exp (2 * c * h + h ^ 2) * Real.exp ((c : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((c : ℝ) ^ 2) * Real.exp (-(c : ℝ) ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1]
  linear_combination (-(Real.exp (2 * ↑c * h + h ^ 2) * (2 / √Real.pi) *
    ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s))) * e2

/-- The approximation of `erfcx (c + h)` after the enclosures: `E_M(v)·(A₀ - B₀·J)`. -/
def erfcxCellQ (c : ℚ) (M n : ℕ) : List ℚ :=
  pmul (pexpT (erfcxV c) M)
    (padd [(enclMid (Enclosure.erfcx c n)).1]
      (psmul (-(enclMid (erfK0Encl (n + 64))).1) (pint (pexpT (erfU c) M))))

/-- The polynomial left: `P` minus the terms of `erfcxCellQ` below the degree `K`. -/
def erfcxCellD (c : ℚ) (P : List ℚ) (M n K : ℕ) : List ℚ :=
  padd P (psmul (-1) ((erfcxCellQ c M n).take K))

/-- **The bound on a cell**: `|P(h) - erfcx (c + h)|` for `|h| ≤ r`. -/
def erfcxCellErr (c r : ℚ) (P : List ℚ) (M n m K : ℕ) : ℚ :=
  let A := enclMid (Enclosure.erfcx c n)
  let B := enclMid (erfK0Encl (n + 64))
  let J := pint (pexpT (erfU c) M)
  let T : ℚ := (M + 1) / (M.factorial * M)
  let dI := pabs (erfU c) r ^ M * T * r
  let eV := pabs (erfcxV c) r ^ M * T
  let S := |A.1| + A.2 + (|B.1| + B.2) * (pabs J r + dI)
  let Q := erfcxCellQ c M n
  pbnd (erfcxCellD c P M n K) (-r) (2 * r / m) m + r ^ (Q.take K).length * pabs (Q.drop K) r +
    eV * S +
    pabs (pexpT (erfcxV c) M) r * (A.2 + B.2 * pabs J r + (|B.1| + B.2) * dI)

theorem abs_sub_erfcx_le_cellErr {c r : ℚ} {P : List ℚ} {M n m K : ℕ} (hM : 0 < M) (hm : 0 < m)
    (hU : pabs (erfU c) r ≤ 1) (hV : pabs (erfcxV c) r ≤ 1) {h : ℝ} (hh : |h| ≤ r) :
    |pv P h - erfcx (c + h)| ≤ erfcxCellErr c r P M n m K := by
  have hr0 : (0 : ℝ) ≤ r := (abs_nonneg h).trans hh
  have hr0' : (0 : ℚ) ≤ r := by exact_mod_cast hr0
  set A := enclMid (Enclosure.erfcx c n) with hA
  set B := enclMid (erfK0Encl (n + 64)) with hB
  set J := pint (pexpT (erfU c) M) with hJ
  set Ev := pexpT (erfcxV c) M with hEv
  set T : ℚ := (M + 1) / (M.factorial * M) with hT
  set dI := pabs (erfU c) r ^ M * T * r with hdI
  set eV := pabs (erfcxV c) r ^ M * T with heV
  set I := ∫ s in (0 : ℝ)..h, Real.exp (pv (erfU c) s) with hI
  set b := 2 / √Real.pi with hb
  set a := erfcx c with ha
  have hA1 : |a - A.1| ≤ A.2 := abs_sub_enclMid ((Enclosure.converges_erfcx c).contains n)
  have hB1 : |b - B.1| ≤ B.2 := abs_sub_enclMid (erfK0Encl_contains (n + 64))
  have hT0 : (0 : ℚ) ≤ T := by rw [hT]; positivity
  set Q := erfcxCellQ c M n with hQd
  have hQ : pv Q h = pv Ev h * (A.1 - B.1 * pv J h) := by
    simp only [hQd, erfcxCellQ, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil]; push_cast; ring
  have hD : pv (erfcxCellD c P M n K) h = pv P h - pv (Q.take K) h := by
    simp only [erfcxCellD, pv_padd, pv_psmul]; push_cast; ring
  have hdrop : |pv Q h - pv (Q.take K) h| ≤ r ^ (Q.take K).length * pabs (Q.drop K) r := by
    have e := pv_append h (Q.take K) (Q.drop K)
    rw [List.take_append_drop] at e
    rw [e, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh _) (abs_pv_le hh _) (abs_nonneg _)
      (by positivity)
  -- the polynomial on the pieces
  have hpb : |pv (erfcxCellD c P M n K) h| ≤ pbnd (erfcxCellD c P M n K) (-r) (2 * r / m) m := by
    have hw : (0 : ℚ) ≤ 2 * r / m := by positivity
    refine abs_pv_le_pbnd _ hw m (-r) ?_ ?_
    · push_cast; linarith [neg_abs_le h]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp; linarith [le_abs_self h]
  -- the integral
  have hJI : |I - pv J h| ≤ (dI : ℝ) := by
    have := abs_integral_exp_pv_sub_le (erfU c) hM (U := pabs (erfU c) r) (h := h) (fun s hs => by
      refine abs_pv_le ?_ _
      rcases Set.mem_uIcc.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_le]; constructor <;> linarith [le_abs_self h]
      · rw [abs_le]; constructor <;> linarith [neg_abs_le h]) (by exact_mod_cast hU)
    refine this.trans ?_
    rw [hdI, hT]; push_cast
    have : (0 : ℝ) ≤ ((pabs (erfU c) r : ℚ) : ℝ) ^ M * ((M + 1 : ℝ) / (M.factorial * M)) := by
      have : (0 : ℝ) ≤ ((pabs (erfU c) r : ℚ) : ℝ) := by exact_mod_cast pabs_nonneg hr0' _
      positivity
    exact mul_le_mul_of_nonneg_left hh this
  -- the exponential
  have hVh : |pv (erfcxV c) h| ≤ 1 := (abs_pv_le hh _).trans (by exact_mod_cast hV)
  have hEV : |Real.exp (pv (erfcxV c) h) - pv Ev h| ≤ (eV : ℝ) := by
    have e := Real.exp_bound hVh hM
    rw [hEv, pv_pexpT]
    refine e.trans ?_
    rw [heV, hT]; push_cast
    have hk : (0 : ℝ) ≤ ((M : ℝ) + 1) / (M.factorial * M) := by positivity
    have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_pv_le hh (erfcxV c)) M
    exact mul_le_mul_of_nonneg_right hp hk
  have hJb : |pv J h| ≤ pabs J r := abs_pv_le hh J
  have hEvb : |pv Ev h| ≤ pabs Ev r := abs_pv_le hh Ev
  have hIb : |I| ≤ pabs J r + dI := by
    have := abs_sub_abs_le_abs_sub I (pv J h); linarith
  have hab : |a| ≤ |A.1| + A.2 := by
    have := abs_sub_abs_le_abs_sub a A.1; push_cast at this ⊢; linarith
  have hbb : |b| ≤ |B.1| + B.2 := by
    have := abs_sub_abs_le_abs_sub b B.1; push_cast at this ⊢; linarith
  -- the sum
  rw [erfcx_add, ← hI, ← hb, ← ha]
  set ev := Real.exp (pv (erfcxV c) h) with hev
  have hsplit : pv P h - ev * (a - b * I) = pv (erfcxCellD c P M n K) h +
      (pv (Q.take K) h - pv Q h) + ((pv Ev h - ev) * (a - b * I) +
        pv Ev h * ((A.1 - a) - ((B.1 - b) * pv J h + b * (pv J h - I)))) := by rw [hD, hQ]; ring
  rw [hsplit]
  have hS : |a - b * I| ≤ |A.1| + A.2 + (|B.1| + B.2) * (pabs J r + dI) := by
    calc |a - b * I| ≤ |a| + |b| * |I| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ _ := add_le_add hab (mul_le_mul hbb hIb (abs_nonneg _) ((abs_nonneg _).trans hbb))
  have hinner : |(A.1 - a) - ((B.1 - b) * pv J h + b * (pv J h - I))| ≤
      A.2 + B.2 * pabs J r + (|B.1| + B.2) * dI := by
    have u1 : |(A.1 : ℝ) - a| ≤ A.2 := by rw [abs_sub_comm]; exact hA1
    have u2 : |((B.1 : ℝ) - b) * pv J h| ≤ B.2 * pabs J r := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hB1 hJb (abs_nonneg _) ((abs_nonneg _).trans hB1)
    have u3 : |b * (pv J h - I)| ≤ (|B.1| + B.2) * dI := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hbb hJI (abs_nonneg _) ((abs_nonneg _).trans hbb)
    calc _ ≤ |(A.1 : ℝ) - a| + (|((B.1 : ℝ) - b) * pv J h| + |b * (pv J h - I)|) := by
          refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
      _ ≤ _ := by push_cast at u2 u3 ⊢; linarith only [u1, u2, u3]
  have t2 : |(pv Ev h - ev) * (a - b * I)| ≤
      eV * (|A.1| + A.2 + (|B.1| + B.2) * (pabs J r + dI)) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hEV hS (abs_nonneg _) ((abs_nonneg _).trans hEV)
  have t3 : |pv Ev h * ((A.1 - a) - ((B.1 - b) * pv J h + b * (pv J h - I)))| ≤
      pabs Ev r * (A.2 + B.2 * pabs J r + (|B.1| + B.2) * dI) := by
    rw [abs_mul]
    exact mul_le_mul hEvb hinner (abs_nonneg _) ((abs_nonneg _).trans hEvb)
  have key : erfcxCellErr c r P M n m K = pbnd (erfcxCellD c P M n K) (-r) (2 * r / m) m +
      r ^ (Q.take K).length * pabs (Q.drop K) r + eV * (|A.1| + A.2 + (|B.1| + B.2) * (pabs J r + dI)) +
      pabs Ev r * (A.2 + B.2 * pabs J r + (|B.1| + B.2) * dI) := rfl
  rw [key]
  rw [abs_sub_comm] at hdrop
  push_cast at t2 t3 hpb hdrop ⊢
  calc _ ≤ |pv (erfcxCellD c P M n K) h| + |pv (Q.take K) h - pv Q h| +
        (|(pv Ev h - ev) * (a - b * I)| +
        |pv Ev h * ((A.1 - a) - ((B.1 - b) * pv J h + b * (pv J h - I)))|) := by
        refine (abs_add_le _ _).trans ?_; gcongr
        · exact abs_add_le _ _
        · exact abs_add_le _ _
    _ ≤ _ := by linarith only [t2, t3, hpb, hdrop]

end Mathri.Real
