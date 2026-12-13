/-
The Horner scheme of the binary64 `atan`/`asin`/`acos` accurate path: for `u ≤ F/8192`,
`arcHor u C` is within `2` of `F·S(u/F)` (`S` the truncated series, `Mathri.Atan.serS`), and at
most `F`.
-/
module

public import Mathri.Atan.F64.CR.AccThetaJ
public import Mathri.Atan.F64.CR.AccThetaSer

@[expose] public section

namespace Mathri.Atan

set_option maxRecDepth 20000

/-- One step of the scheme: `c - u·h/F` from `h`. -/
private theorem hor_step {u c h : ℕ} {k : ℕ} {H : ℝ} (hu : u * 8192 ≤ aF) (hk : k ≤ 9) (hh : h ≤ aF)
    (hc : |(c : ℝ) - 2 ^ 190 / (2 * k + 1)| ≤ 1 / 2) (hH : |(h : ℝ) - 2 ^ 190 * H| ≤ 2) :
    c - u * h / aF ≤ aF ∧
      |((c - u * h / aF : ℕ) : ℝ) - 2 ^ 190 * (1 / (2 * k + 1) + (-(u / 2 ^ 190)) * H)| ≤ 2 := by
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  have hm1 := nd_le2 (u * h) 190
  have hm2 := nd_gt2 (u * h) 190
  have hu' : (u : ℝ) * 8192 ≤ 2 ^ 190 := by exact_mod_cast hu
  have hh' : (h : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hh
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have hc' := abs_le.mp hc
  have hdiv1 : (2 : ℝ) ^ 190 / 19 ≤ 2 ^ 190 / (2 * k + 1) :=
    div_le_div_of_nonneg_left hF.le (by positivity) (by linarith only [hk'])
  have hdiv2 : (2 : ℝ) ^ 190 / (2 * k + 1) ≤ 2 ^ 190 :=
    div_le_self hF.le (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [Nat.cast_mul] at hm1 hm2
  have huh : (u : ℝ) * h ≤ u * 2 ^ 190 := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)
  -- `m ≤ u ≤ F/8192 < c`
  have hmc : u * h / aF ≤ c := by
    have : ((u * h / 2 ^ 190 : ℕ) : ℝ) ≤ c := by
      have := nd_le2 (u * h) 190
      rw [Nat.cast_mul] at this
      have h3 : ((u * h / 2 ^ 190 : ℕ) : ℝ) * 2 ^ 190 ≤ c * 2 ^ 190 := by
        nlinarith only [this, huh, hu', hc'.1, hdiv1, hF]
      exact le_of_mul_le_mul_right h3 hF
    exact_mod_cast this
  have hcF : c ≤ aF := by
    have : (c : ℝ) < 2 ^ 190 + 1 := by linarith only [hc'.2, hdiv2]
    have : c < 2 ^ 190 + 1 := by exact_mod_cast this
    exact Nat.lt_succ_iff.mp this
  refine ⟨le_trans (Nat.sub_le _ _) hcF, ?_⟩
  rw [Nat.cast_sub hmc]
  generalize ((u * h / 2 ^ 190 : ℕ) : ℝ) = m at hm1 hm2 ⊢
  have e : (2 : ℝ) ^ 190 * (1 / (2 * k + 1) + (-(u / 2 ^ 190)) * H) =
      2 ^ 190 / (2 * k + 1) - u * H := by field_simp; ring
  rw [e]
  have hq : |(u : ℝ) * h / 2 ^ 190 - u * H| ≤ 1 / 4096 := by
    have e2 : (u : ℝ) * h / 2 ^ 190 - u * H = u / 2 ^ 190 * (h - 2 ^ 190 * H) := by
      field_simp
    rw [e2, abs_mul, abs_of_nonneg (by positivity)]
    have hv : (u : ℝ) / 2 ^ 190 ≤ 1 / 8192 := by
      rw [div_le_div_iff₀ hF (by norm_num)]; linarith only [hu']
    calc (u : ℝ) / 2 ^ 190 * |(h : ℝ) - 2 ^ 190 * H| ≤ 1 / 8192 * 2 :=
          mul_le_mul hv hH (abs_nonneg _) (by norm_num)
      _ = 1 / 4096 := by norm_num
  have hm1' : m ≤ u * h / 2 ^ 190 := by rw [le_div_iff₀ hF]; exact hm1
  have hm2' : u * h / 2 ^ 190 < m + 1 := by rw [div_lt_iff₀ hF]; linarith only [hm2]
  have hq' := abs_le.mp hq
  rw [abs_le]
  constructor <;> linarith only [hq'.1, hq'.2, hm1', hm2', hc'.1, hc'.2]

/-- The scheme on a list of coefficients `c_{k+i} ≈ F/(2(k+i)+1)`, `k + length ≤ 11`. -/
private theorem hor_err {u : ℕ} (hu : u * 8192 ≤ aF) : ∀ (L : List ℕ) (k : ℕ), L ≠ [] → k + L.length ≤ 11 →
    (∀ i < L.length, |(L.getD i 0 : ℝ) - 2 ^ 190 / (2 * ((k + i : ℕ) : ℝ) + 1)| ≤ 1 / 2) →
    arcHor u L ≤ aF ∧ |(arcHor u L : ℝ) - 2 ^ 190 * serS (u / 2 ^ 190) k L.length| ≤ 2
  | [], _, h, _, _ => absurd rfl h
  | [c], k, _, hk, hc => by
      have h0 := hc 0 (by simp)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      have hs : serS (u / 2 ^ 190) k 1 = 1 / (2 * k + 1) := by simp [serS]
      show c ≤ aF ∧ |(c : ℝ) - 2 ^ 190 * serS (u / 2 ^ 190) k 1| ≤ 2
      rw [hs, mul_one_div]
      have hc' := abs_le.mp h0
      refine ⟨?_, by rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2]⟩
      have hdiv : (2 : ℝ) ^ 190 / (2 * k + 1) ≤ 2 ^ 190 :=
        div_le_self (by positivity) (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have : (c : ℝ) < 2 ^ 190 + 1 := by linarith only [hc'.2, hdiv]
      have : c < 2 ^ 190 + 1 := by exact_mod_cast this
      exact Nat.lt_succ_iff.mp this
  | c :: c' :: cs, k, _, hk, hc => by
      have hk' : k + 1 + (c' :: cs).length ≤ 11 := by simp at hk ⊢; omega
      have ih := hor_err hu (c' :: cs) (k + 1) (List.cons_ne_nil _ _) hk' (fun i hi => by
        have := hc (i + 1) (by simp at hi ⊢; omega)
        rwa [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at this)
      have h0 := hc 0 (by simp)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      have hstep := hor_step (c := c) (k := k) hu (by simp at hk; omega) ih.1 h0 ih.2
      show c - u * arcHor u (c' :: cs) / aF ≤ aF ∧
        |((c - u * arcHor u (c' :: cs) / aF : ℕ) : ℝ) -
          2 ^ 190 * serS (u / 2 ^ 190) k (c' :: cs).length.succ| ≤ 2
      rw [Nat.succ_eq_add_one, serS_succ]
      exact hstep

/-- The scheme on the coefficients `C`: within `2` of `F·S(u/F)`, and at most `F`. -/
theorem hor_C {D : ArcAccData} (hD : ArcAccInst D) {u : ℕ} (hu : u * 8192 ≤ aF) :
    arcHor u D.C ≤ aF ∧ |(arcHor u D.C : ℝ) - 2 ^ 190 * serS (u / 2 ^ 190) 0 11| ≤ 2 := by
  have hne : D.C ≠ [] := by
    intro h; have := hD.lenC; rw [h] at this; simp at this
  have := hor_err hu D.C 0 hne (by rw [hD.lenC]) (fun i hi => by
    rw [hD.lenC] at hi
    have := hD.coef i hi
    rwa [Nat.zero_add])
  rwa [hD.lenC] at this

end Mathri.Atan
