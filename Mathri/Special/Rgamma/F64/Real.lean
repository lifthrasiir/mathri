/-
`Γ` over the binary64 numbers, as `rgamma` needs it: from below down to `-128` (`gamma_lb64`), from above at
the non-integers (`gamma_grid`), where it is beyond the largest finite value (`gamma_huge`), and near `0`
(`gamma_near0`).
-/
module

public import Mathri.Special.Rgamma.Real
import Mathri.Real.GammaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma

open _root_.Real

theorem gamma_mono {a b : ℝ} (ha : 2 ≤ a) (h : a ≤ b) : Real.Gamma a ≤ Real.Gamma b :=
  Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans h)) h

theorem gamma_succ (n : ℕ) {v : ℝ} (hv : v = n + 1) : Real.Gamma v = (Nat.factorial n : ℝ) := by
  rw [hv, Real.Gamma_nat_eq_factorial]

/-- `|Γ(v)| ≥ 2^-720` from `-128` on, off the poles. -/
theorem gamma_lb64 {v : ℝ} (h : -128 ≤ v) (hr : ∀ n : ℕ, v ≠ -(n : ℝ)) :
    1 / 2 ^ 720 ≤ |Real.Gamma v| := by
  by_cases h64 : -64 ≤ v
  · refine le_trans ?_ (gamma_lb h64 hr)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [not_le] at h64
    have hg : 0 < Real.Gamma (1 - v) := Real.Gamma_pos_of_pos (by linarith only [h64])
    have hM : Real.Gamma (1 - v) ≤ 2 ^ 720 := by
      refine (gamma_mono (b := 129) (by linarith only [h64]) (by linarith only [h])).trans ?_
      rw [gamma_succ 128 (by norm_num)]
      have : Nat.factorial 128 ≤ 2 ^ 720 := by decide +kernel
      exact_mod_cast this
    have hrf := Real.Gamma_mul_Gamma_one_sub v
    have hs : Real.sin (π * v) ≠ 0 := by
      intro hs
      rw [hs, div_zero] at hrf
      rcases mul_eq_zero.1 hrf with h' | h'
      · exact Real.Gamma_ne_zero hr h'
      · exact hg.ne' h'
    have h1 : 1 ≤ |Real.Gamma v| * Real.Gamma (1 - v) := by
      rw [← abs_of_pos hg, ← abs_mul, hrf, abs_div, abs_of_pos Real.pi_pos,
        le_div_iff₀ (abs_pos.2 hs)]
      linarith only [Real.abs_sin_le_one (π * v), Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    gcongr

/-- At a negative non-integer multiple of `2^-s`, `|Γ(v)|·Γ(1 - v) ≤ 2^(s+1)`. -/
theorem gamma_grid {v : ℝ} {k : ℤ} {s : ℕ} (hs : 1 ≤ s) (hk : v = k / 2 ^ s) (hv : v < 0)
    (hni : ∀ j : ℤ, v ≠ j) : |Real.Gamma v| * Real.Gamma (1 - v) ≤ 2 ^ (s + 1) := by
  have p0 : (0 : ℝ) < 2 ^ s := by positivity
  set m := ⌊v⌋ with hmd
  have hm1 : (m : ℝ) ≤ v := Int.floor_le v
  have hm2 : v < m + 1 := Int.lt_floor_add_one v
  have hmv : (m : ℝ) ≠ v := fun h => hni m h.symm
  have e1 : v - m = ((k - m * 2 ^ s : ℤ) : ℝ) / 2 ^ s := by rw [hk]; push_cast; field_simp
  have e2 : (m + 1) - v = ((m * 2 ^ s + 2 ^ s - k : ℤ) : ℝ) / 2 ^ s := by
    rw [hk]; push_cast; field_simp
  have low : ∀ {r : ℝ} {j : ℤ}, r = (j : ℝ) / 2 ^ s → 0 < r → 1 / 2 ^ s ≤ r := fun {r j} e h => by
    rw [e] at h ⊢
    have h0 : (0 : ℝ) < j := (div_pos_iff_of_pos_right p0).1 h
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < j)
    exact div_le_div_of_nonneg_right this p0.le
  have d1 := low e1 (lt_of_le_of_ne (by linarith only [hm1]) (fun h => hmv (by linarith only [h])))
  have d2 := low e2 (by linarith only [hm2])
  have hm0 : m ≤ -1 := by
    have : (m : ℝ) < 0 := by linarith only [hm1, hv]
    have : m < 0 := by exact_mod_cast this
    omega
  have hn : (((-m - 1).toNat : ℕ) : ℝ) = -m - 1 := by
    have : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hd : (1 : ℝ) / 2 ^ s ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hb := Mathri.Real.abs_gamma_le_refl (x := v) (d := 1 / 2 ^ s) (n := (-m - 1).toNat) (by positivity)
    hd (by rw [hn]; linarith only [d1]) (by rw [hn]; linarith only [d2])
  have hG : 0 < Real.Gamma (1 - v) := Real.Gamma_pos_of_pos (by linarith only [hv])
  have h4 := Real.pi_lt_four
  calc |Real.Gamma v| * Real.Gamma (1 - v)
      ≤ π / (2 * (1 / 2 ^ s) * Real.Gamma (1 - v)) * Real.Gamma (1 - v) := by gcongr
    _ = π / 2 * 2 ^ s := by field_simp
    _ ≤ 2 * 2 ^ s := by gcongr; linarith only [h4]
    _ = 2 ^ (s + 1) := by rw [pow_succ]; ring

/-- Below `-256`. -/
theorem gamma_far64 {v : ℝ} {k : ℤ} (hk : v = k / 2 ^ 44) (hv : v ≤ -256) (hni : ∀ j : ℤ, v ≠ j) :
    |Real.Gamma v| ≤ 1 / 2 ^ 1100 := by
  have h := gamma_grid (by norm_num) hk (by linarith only [hv]) hni
  have hG : (2 : ℝ) ^ 1600 ≤ Real.Gamma (1 - v) := by
    refine le_trans ?_ (gamma_mono (a := 257) (by norm_num) (by linarith only [hv]))
    rw [gamma_succ 256 (by norm_num)]
    have : 2 ^ 1600 ≤ Nat.factorial 256 := by decide +kernel
    exact_mod_cast this
  have h2 : |Real.Gamma v| * 2 ^ 1600 ≤ 2 ^ (44 + 1) := le_trans (by gcongr) h
  have e : (2 : ℝ) ^ 1600 = 2 ^ 1100 * 2 ^ 500 := by rw [← pow_add]
  have e3 : (2 : ℝ) ^ (44 + 1) ≤ 2 ^ 500 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have p : (0 : ℝ) < 2 ^ 500 := by positivity
  refine le_of_mul_le_mul_right ?_ p
  rw [mul_assoc, ← e, one_mul]
  exact h2.trans e3

/-- Below `-127`. -/
theorem gamma_le_one64 {v : ℝ} {k : ℤ} (hk : v = k / 2 ^ 46) (hv : v ≤ -127) (hni : ∀ j : ℤ, v ≠ j) :
    |Real.Gamma v| ≤ 1 := by
  have h := gamma_grid (by norm_num) hk (by linarith only [hv]) hni
  have hG : (2 : ℝ) ^ (46 + 1) ≤ Real.Gamma (1 - v) := by
    refine le_trans ?_ (gamma_mono (a := 128) (by norm_num) (by linarith only [hv]))
    rw [gamma_succ 127 (by norm_num)]
    have : 2 ^ (46 + 1) ≤ Nat.factorial 127 := by decide +kernel
    exact_mod_cast this
  have h2 : |Real.Gamma v| * 2 ^ (46 + 1) ≤ 1 * 2 ^ (46 + 1) := by
    rw [one_mul]; exact le_trans (by gcongr) h
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- From `1/4` on in magnitude, `|Γ(v)| > 2^1020` only past `171`. -/
theorem gamma_huge {v : ℝ} {k : ℤ} (hk : v = k / 2 ^ 54) (h4 : 1 / 4 ≤ |v|) (hni : ∀ j : ℤ, j ≤ 0 → v ≠ j)
    (h : 2 ^ 1020 < |Real.Gamma v|) : 171 < v := by
  have b : ∀ {m : ℕ}, m ≤ 1020 → (2 : ℝ) ^ m ≤ 2 ^ 1020 := fun h => pow_le_pow_right₀ (by norm_num) h
  by_contra hc
  rw [not_lt] at hc
  refine absurd h (not_lt.2 ?_)
  rcases lt_or_ge v 0 with hn | hp
  · have h1 := gamma_grid (by norm_num) hk hn (fun j hj => by
      by_cases h0 : j ≤ 0
      · exact hni j h0 hj
      · have : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        linarith only [this, hj, hn])
    have h2 := Mathri.Real.gamma_ge_half (y := 1 - v) (by linarith only [hn])
    have h3 : |Real.Gamma v| * (1 / 2) ≤ 2 ^ (54 + 1) := le_trans (by gcongr) h1
    refine le_trans ?_ (b (m := 56) (by norm_num))
    norm_num at h3 ⊢
    linarith only [h3]
  · rw [abs_of_nonneg hp] at h4
    have h0 : 0 < v := by linarith only [h4]
    rw [abs_of_pos (Real.Gamma_pos_of_pos h0)]
    rcases le_total v 1 with h1 | h1
    · refine (Mathri.Real.gamma_le_inv h0 h1).trans (le_trans ?_ (b (m := 2) (by norm_num)))
      rw [div_le_iff₀ h0]; norm_num; linarith only [h4]
    rcases le_total v 2 with h2 | h2
    · exact (Mathri.Real.gamma_le_one h1 h2).trans (one_le_pow₀ (by norm_num))
    · refine (gamma_mono h2 hc).trans ?_
      rw [gamma_succ 170 (by norm_num)]
      have : Nat.factorial 170 ≤ 2 ^ 1020 := by decide +kernel
      exact_mod_cast this

/-- From `179` on. -/
theorem gamma_ge179 {v : ℝ} (h : 179 ≤ v) : 2 ^ 1075 ≤ Real.Gamma v := by
  refine le_trans ?_ (gamma_mono (by norm_num) h)
  rw [gamma_succ 178 (by norm_num)]
  have : 2 ^ 1075 ≤ Nat.factorial 178 := by decide +kernel
  exact_mod_cast this

/-- Eight steps down. -/
theorem gamma_down8 {v : ℝ} (h : 171 < v) : Real.Gamma v = Real.Gamma (v - 8) *
    (((v - 1) * (v - 2)) * ((v - 3) * (v - 4)) * (((v - 5) * (v - 6)) * ((v - 7) * (v - 8)))) := by
  have s : ∀ k : ℝ, k ≤ 8 → Real.Gamma (v - k + 1) = (v - k) * Real.Gamma (v - k) := fun k hk =>
    Real.Gamma_add_one (by intro h0; linarith only [h0, h, hk])
  have h1 := s 1 (by norm_num)
  have h2 := s 2 (by norm_num)
  have h3 := s 3 (by norm_num)
  have h4 := s 4 (by norm_num)
  have h5 := s 5 (by norm_num)
  have h6 := s 6 (by norm_num)
  have h7 := s 7 (by norm_num)
  have h8 := s 8 (by norm_num)
  rw [show v - 1 + 1 = v by ring] at h1
  rw [show v - 2 + 1 = v - 1 by ring] at h2
  rw [show v - 3 + 1 = v - 2 by ring] at h3
  rw [show v - 4 + 1 = v - 3 by ring] at h4
  rw [show v - 5 + 1 = v - 4 by ring] at h5
  rw [show v - 6 + 1 = v - 5 by ring] at h6
  rw [show v - 7 + 1 = v - 6 by ring] at h7
  rw [show v - 8 + 1 = v - 7 by ring] at h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; ring

/-- Near `0`, where `Γ(v)` is beyond `2^1000`, `1/Γ(v)` is `v`. -/
theorem gamma_near0 {v : ℝ} (h0 : v ≠ 0) (h4 : |v| ≤ 1 / 4) (h : 2 ^ 1000 ≤ |Real.Gamma v|) :
    |v - rgammaR v| ≤ 1 / 2 ^ 900 * |rgammaR v| := by
  have ha : 0 < |v| := abs_pos.2 h0
  have hg0 : 0 < |Real.Gamma v| := lt_of_lt_of_le (by positivity) h
  have key : |Real.Gamma v - 1 / v| ≤ 2 ∧ |Real.Gamma v| ≤ 1 / |v| + 2 := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at h4 ⊢
      obtain ⟨a, b⟩ := Mathri.Real.gamma_small_neg hn (by linarith only [h4])
      have e : 1 / v = -(1 / -v) := by rw [div_neg, neg_neg]
      have p : 0 < 1 / -v := one_div_pos.2 (by linarith only [hn])
      constructor
      · rw [e, abs_le]; constructor <;> linarith only [a, b]
      · rw [abs_of_neg (by linarith only [b, p])]; linarith only [a]
    · rw [abs_of_pos hp] at h4 ⊢
      obtain ⟨a, b⟩ := Mathri.Real.gamma_small_pos hp h4
      constructor
      · rw [abs_le]; constructor <;> linarith only [a, b]
      · rw [abs_of_pos (Real.Gamma_pos_of_pos hp)]; linarith only [b]
  have hv : |v| ≤ 1 / 2 ^ 901 := by
    have h1 : (2 : ℝ) ^ 1000 - 2 ≤ 1 / |v| := by linarith only [h, key.2]
    have h2 : (2 : ℝ) ^ 901 ≤ 2 ^ 1000 - 2 := by
      have e1 : (2 : ℝ) ^ 1000 = 2 ^ 901 * 2 ^ 99 := by rw [← pow_add]
      have e2 : (2 : ℝ) ≤ 2 ^ 901 := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [e1]
      generalize (2 : ℝ) ^ 901 = P at *
      norm_num
      linarith only [e2]
    have h3 := h2.trans h1
    rw [le_div_iff₀ ha] at h3
    rw [le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hG0 : Real.Gamma v ≠ 0 := abs_pos.1 hg0
  have e : v - rgammaR v = (Real.Gamma v - 1 / v) * v * rgammaR v := by
    unfold rgammaR; field_simp
  rw [e, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |Real.Gamma v - 1 / v| * |v| ≤ 2 * (1 / 2 ^ 901) := by gcongr; exact key.1
    _ = 1 / 2 ^ 900 := by rw [pow_succ]; field_simp

end Mathri.Special.Rgamma
