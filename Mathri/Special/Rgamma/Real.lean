/-
`1/Γ` over the reals: how large it is from `-64` on (`gamma_lb`) and below, on the numbers of a format
(`gamma_small`), and its sign on the negative numbers from the distance to an even integer
(`gamma_neg_even`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Real.GammaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Special.Rgamma

open _root_.Real

set_option exponentiation.threshold 400

/-- `1/Γ(v)`, `0` at the poles `0, -1, -2, …` of `Γ`. -/
noncomputable def rgammaR (v : ℝ) : ℝ := (Real.Gamma v)⁻¹

theorem rgammaR_pole (n : ℕ) : rgammaR (-(n : ℝ)) = 0 := by
  rw [rgammaR, Real.Gamma_neg_nat_eq_zero, inv_zero]

private theorem g65 : Real.Gamma 65 = (Nat.factorial 64 : ℝ) := by
  rw [show (65 : ℝ) = ((64 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- `|Γ(v)| ≥ 2^-300` from `-64` on, off the poles. -/
theorem gamma_lb {v : ℝ} (h : -64 ≤ v) (hr : ∀ n : ℕ, v ≠ -(n : ℝ)) :
    1 / 2 ^ 300 ≤ |Real.Gamma v| := by
  have h0 : v ≠ 0 := fun e => hr 0 (by rw [e]; simp)
  have b : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 := by norm_num
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hg : 0 < Real.Gamma (1 - v) := Real.Gamma_pos_of_pos (by linarith only [hn])
    have hM : Real.Gamma (1 - v) ≤ 2 ^ 300 := by
      rcases le_total 2 (1 - v) with h2 | h2
      · have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 h2)
          (Set.mem_Ici.2 (by norm_num : (2 : ℝ) ≤ 65)) (by linarith only [h])
        refine this.trans ?_
        rw [g65]
        have : Nat.factorial 64 ≤ 2 ^ 300 := by decide +kernel
        exact_mod_cast this
      · exact (Mathri.Real.gamma_le_one (by linarith only [hn]) h2).trans (by norm_num)
    have hrf := Real.Gamma_mul_Gamma_one_sub v
    have hs : Real.sin (π * v) ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨n, hn'⟩ := hs
      have e : v = n := mul_left_cancel₀ Real.pi_ne_zero (by rw [← hn']; ring)
      have hn0 : n < 0 := by rw [e] at hn; exact_mod_cast hn
      apply hr n.natAbs
      rw [e, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hn0), neg_neg]
    have h1 : 1 ≤ |Real.Gamma v| * Real.Gamma (1 - v) := by
      rw [← abs_of_pos hg, ← abs_mul, hrf, abs_div, abs_of_pos Real.pi_pos,
        le_div_iff₀ (abs_pos.2 hs)]
      linarith only [Real.abs_sin_le_one (π * v), Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    gcongr
  · have hg : 1 / 2 ≤ Real.Gamma v := by
      rcases le_total 1 v with h1 | h1
      · exact Mathri.Real.gamma_ge_half h1
      · have h2 := Mathri.Real.gamma_ge_half (y := v + 1) (by linarith only [hp])
        rw [Real.Gamma_add_one h0] at h2
        have h3 := Real.Gamma_pos_of_pos hp
        have h4 : v * Real.Gamma v ≤ 1 * Real.Gamma v := by gcongr
        linarith only [h2, h4]
    rw [abs_of_pos (by linarith only [hg])]
    linarith only [hg, b]

/-- `|Γ(v)| ≤ 2^-200` at a non-integer multiple `v ≤ -64` of `2^-17`. -/
theorem gamma_small {v : ℝ} {k : ℤ} (hk : v = k / 2 ^ 17) (hv : v ≤ -64) (hni : ∀ j : ℤ, v ≠ j) :
    |Real.Gamma v| ≤ 1 / 2 ^ 200 := by
  set m := ⌊v⌋ with hmd
  have hm1 : (m : ℝ) ≤ v := Int.floor_le v
  have hm2 : v < m + 1 := Int.lt_floor_add_one v
  have hmv : (m : ℝ) ≠ v := fun h => hni m h.symm
  have e1 : v - m = ((k - m * 2 ^ 17 : ℤ) : ℝ) / 2 ^ 17 := by rw [hk]; push_cast; ring
  have e2 : (m + 1) - v = ((m * 2 ^ 17 + 2 ^ 17 - k : ℤ) : ℝ) / 2 ^ 17 := by rw [hk]; push_cast; ring
  have low : ∀ {r : ℝ} {j : ℤ}, r = (j : ℝ) / 2 ^ 17 → 0 < r → 1 / 2 ^ 17 ≤ r := fun {r j} e h => by
    rw [e] at h ⊢
    have h0 : (0 : ℝ) < j := (div_pos_iff_of_pos_right (by norm_num)).1 h
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < j)
    exact div_le_div_of_nonneg_right this (by norm_num)
  have d1 := low e1 (lt_of_le_of_ne (by linarith only [hm1]) (fun h => hmv (by linarith only [h])))
  have d2 := low e2 (by linarith only [hm2])
  have hm0 : m ≤ -1 := by
    have : (m : ℝ) < 0 := by linarith only [hm1, hv]
    have : m < 0 := by exact_mod_cast this
    omega
  have hn : (((-m - 1).toNat : ℕ) : ℝ) = -m - 1 := by
    have : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hb := Mathri.Real.abs_gamma_le_refl (x := v) (d := 1 / 2 ^ 17) (n := (-m - 1).toNat) (by norm_num)
    (by norm_num) (by rw [hn]; linarith only [d1]) (by rw [hn]; linarith only [d2])
  have hG : (2 : ℝ) ^ 250 ≤ Real.Gamma (1 - v) := by
    have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by norm_num : (2 : ℝ) ≤ 65))
      (Set.mem_Ici.2 (by linarith only [hv] : 2 ≤ 1 - v)) (by linarith only [hv])
    refine le_trans ?_ this
    rw [g65]
    have : 2 ^ 250 ≤ Nat.factorial 64 := by decide +kernel
    exact_mod_cast this
  refine hb.trans ?_
  rw [div_le_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hG))]
  have h4 := Real.pi_lt_four
  have h5 : (1 : ℝ) / 2 ^ 200 * (2 * (1 / 2 ^ 17) * 2 ^ 250) ≤
      1 / 2 ^ 200 * (2 * (1 / 2 ^ 17) * Real.Gamma (1 - v)) := by gcongr
  refine le_trans ?_ h5
  norm_num
  linarith only [h4]

/-- The sign of `Γ` at a negative non-integer `v`, within `1` of the even integer `2M`: that of
`v - 2M`. -/
theorem gamma_neg_even {v : ℝ} (hv : v < 0) (hni : ∀ j : ℤ, v ≠ j) {M : ℤ} (hM : |v - 2 * M| ≤ 1) :
    Real.Gamma v < 0 ↔ v - 2 * M < 0 := by
  obtain ⟨a, b⟩ := abs_le.1 hM
  have n0 := hni (2 * M)
  have n1 := hni (2 * M + 1)
  have n2 := hni (2 * M - 1)
  push_cast at n0 n1 n2
  rcases lt_or_gt_of_ne n0 with h | h
  · have h1 : 2 * (M : ℝ) - 1 < v := lt_of_le_of_ne (by linarith only [a]) (Ne.symm n2)
    have hM0 : M ≤ 0 := by
      have : (M : ℝ) < 1 := by linarith only [h1, hv]
      have : M < 1 := by exact_mod_cast this
      omega
    have hn : (((-2 * M).toNat : ℕ) : ℝ) = -2 * M := by
      have : ((-2 * M).toNat : ℤ) = -2 * M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [Mathri.Real.gamma_neg_iff (n := (-2 * M).toNat) (by rw [hn]; linarith only [h1])
      (by rw [hn]; linarith only [h])]
    exact ⟨fun _ => by linarith only [h], fun _ => by omega⟩
  · have h1 : v < 2 * (M : ℝ) + 1 := lt_of_le_of_ne (by linarith only [b]) n1
    have hM0 : M ≤ -1 := by
      have : (M : ℝ) < 0 := by linarith only [h, hv]
      have : M < 0 := by exact_mod_cast this
      omega
    have hn : (((-2 * M - 1).toNat : ℕ) : ℝ) = -2 * M - 1 := by
      have : ((-2 * M - 1).toNat : ℤ) = -2 * M - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [Mathri.Real.gamma_neg_iff (n := (-2 * M - 1).toNat) (by rw [hn]; linarith only [h])
      (by rw [hn]; linarith only [h1])]
    exact ⟨fun h' => by omega, fun h' => by linarith only [h, h']⟩

end Mathri.Special.Rgamma
