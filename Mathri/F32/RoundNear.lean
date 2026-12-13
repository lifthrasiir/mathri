/-
Rounding to binary32 near a grid point.

* `roundAt_eq_of_near`: a real within less than half of `2^K` of a grid point `N·2^K` rounds to it,
  when its rounding is a multiple of `2^K` (`roundAt_mul_of_le`, `roundAt_mul_of_binade`);
* `roundAt_eq_pow`: the same at a power of two.
-/
module

public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A real within less than half of `2^K` of the grid point `N·2^K` rounds to it, when its
rounding is a multiple of `2^K`. -/
theorem roundAt_eq_of_near {z : ℝ} {N K : ℤ} (hmul : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K)
    (hg : OnGrid ((N : ℝ) * 2 ^ K)) (h : |z - N * 2 ^ K| < 2 ^ K / 2) :
    Model.roundAt fmt z = N * 2 ^ K := by
  obtain ⟨m, hm⟩ := hmul
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hr := round_nearest hg z
  have hd : |((m - N : ℤ) : ℝ)| * 2 ^ K < 2 ^ K := by
    have : |(m : ℝ) * 2 ^ K - N * 2 ^ K| < 2 ^ K := by
      calc |(m : ℝ) * 2 ^ K - N * 2 ^ K|
          ≤ |(m : ℝ) * 2 ^ K - z| + |z - N * 2 ^ K| := abs_sub_le _ _ _
        _ < 2 ^ K / 2 + 2 ^ K / 2 := by
          have : |(m : ℝ) * 2 ^ K - z| ≤ |N * 2 ^ K - z| := hm ▸ hr
          rw [abs_sub_comm (N * 2 ^ K : ℝ) z] at this
          linarith
        _ = 2 ^ K := by ring
    rwa [show (m : ℝ) * 2 ^ K - N * 2 ^ K = ((m - N : ℤ) : ℝ) * 2 ^ K by push_cast; ring,
      abs_mul, abs_of_pos hK] at this
  have h1 : |((m - N : ℤ) : ℝ)| < 1 := by
    by_contra hc; have hc := not_lt.1 hc; nlinarith
  have h2 : m - N = 0 := by
    have : |m - N| < 1 := by exact_mod_cast h1
    exact abs_lt.1 this |>.elim (fun a b => by omega)
  rw [hm, show m = N by omega]

/-- Below the normal range every rounding is a multiple of `2^-149`, so of any `2^K`, `K ≤ -149`. -/
theorem roundAt_mul_of_le (z : ℝ) {K : ℤ} (hK : K ≤ -149) :
    ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
  obtain ⟨m, e, he, -, he'⟩ := onGrid_roundAt z
  refine ⟨m * 2 ^ (e - K).toNat, ?_⟩
  rw [he]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- In `[2^(K+23), 2^(K+25))` (two binades) every rounding is a multiple of `2^K`. -/
theorem roundAt_mul_of_binade {z : ℝ} {K : ℤ} (hK : -148 ≤ K) (h1 : (2 : ℝ) ^ (K + 23) ≤ z)
    (h2 : z < 2 ^ (K + 25)) : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
  have hz : 0 < z := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
  by_cases h3 : z < 2 ^ (K + 24)
  · obtain ⟨-, n, hn⟩ := round_near z (K + 23) (by omega) (by rwa [abs_of_pos hz])
      (by rwa [abs_of_pos hz, show K + 23 + 1 = K + 24 by ring])
    exact ⟨n, by rw [hn]; congr 2; ring⟩
  · have h3 := not_lt.1 h3
    obtain ⟨-, n, hn⟩ := round_near z (K + 24) (by omega) (by rwa [abs_of_pos hz])
      (by rwa [abs_of_pos hz, show K + 24 + 1 = K + 25 by ring])
    refine ⟨2 * n, ?_⟩
    rw [hn, show K + 24 - 23 = K + 1 by ring, zpow_add_one₀ (by norm_num)]; push_cast; ring

/-- A real within less than half of `2^K` of `2^T`, `T ≥ K ≥ -149`, rounds to `2^T` when its
rounding is a multiple of `2^K`. -/
theorem roundAt_eq_pow {z : ℝ} {K T : ℤ} (hK : -149 ≤ K) (hKT : K ≤ T)
    (hmul : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K) (h : |z - 2 ^ T| < 2 ^ K / 2) :
    Model.roundAt fmt z = 2 ^ T := by
  have e : (2 : ℝ) ^ T = ((2 ^ (T - K).toNat : ℕ) : ℤ) * 2 ^ K := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hg : OnGrid ((2 : ℝ) ^ T) := by
    refine ⟨1, T, by simp, by norm_num, by omega⟩
  rw [e] at hg h ⊢
  exact roundAt_eq_of_near hmul hg h

end Mathri.F32
