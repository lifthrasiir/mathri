/-
The cubic of the rows (`Mathri.Sin.Row.kcub`) in the shell of the scalar `sinf` and `cosf`
(`Mathri.Sin.F32.RowShell`): its truncation is below half an ulp in every row, so the result is faithful
(`kcub_ok`).
-/
module

public import Mathri.Sin.F32.RowShell
public import Mathri.Sin.F32.P0.Row
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.Sin.F32.CR.RowKernel

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|S·cos φ + C·sin φ|` from below. -/
private theorem val_ge {S C φ : ℝ} (hC : |C| ≤ 1) (hφ : |φ| ≤ 0.02599) :
    0.9996 * |S| - |φ| ≤ |S * Real.cos φ + C * Real.sin φ| := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
  have h2 : φ ^ 2 ≤ 0.00068 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hφ 2).trans (by norm_num)
  have hc0 : 0 < Real.cos φ := by linarith only [hc, h2]
  have a : 0.9996 * |S| ≤ |S * Real.cos φ| := by
    rw [abs_mul, abs_of_pos hc0, mul_comm |S|]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc, h2]) (abs_nonneg _)
  have b : |C * Real.sin φ| ≤ |φ| := by
    rw [abs_mul]
    exact (mul_le_mul hC Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have c := abs_sub_abs_le_abs_sub (S * Real.cos φ) (-(C * Real.sin φ))
  rw [abs_neg, sub_neg_eq_add] at c
  linarith only [a, b, c]

/-- The errors added up: `V` the function, `W` the sine at the rounded `R`, `y` the kernel's value. -/
private theorem budget1 {y W V S C ρ R e : ℝ} (hC : |C| ≤ 1) (hV : V = S * Real.cos (Real.pi * ρ) +
      C * Real.sin (Real.pi * ρ))
    (h1 : |y - W| ≤ 1 / 2 ^ 48 * |W| + e + 1.7e-8 * |S| + 3.4e-9 * |C * (Real.pi * R)|)
    (h2 : |W - V| ≤ 1 / 2 ^ 35 * |V|) (hR : |Real.pi * R| ≤ 0.02527) (hp : |C * (Real.pi * R)| ≤ 1.15 * |W|)
    (hρ : |Real.pi * ρ| ≤ 0.02527) (he : e ≤ 1 / 2 ^ 190) (hVl : 1 / 2 ^ 32 ≤ |V|)
    (hS : S = 0 ∨ (0.04906 ≤ |S| ∧ |S| ≤ 0.04907) ∨ 0.098 ≤ |S|) :
    |y - V| ≤ F32.ulp V / 2 := by
  have hCR : |C * (Real.pi * R)| ≤ 0.02527 := by
    rw [abs_mul]; exact (mul_le_mul hC hR (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have t := abs_sub_le y W V
  have w := abs_sub_abs_le_abs_sub W V
  have hV1 := val_ge (S := S) hC (hρ.trans (by norm_num))
  rw [← hV] at hV1
  rcases hS with hS | ⟨hS, hS'⟩ | hS
  · refine le_trans ?_ (F32.half_ulp_rel V)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    rw [hS, abs_zero] at h1
    linarith only [h1, h2, hp, t, w, hVl, he]
  · have hV2 : |V| ≤ 0.1 := by
      have a : |S * Real.cos (Real.pi * ρ)| ≤ |S| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have b : |C * Real.sin (Real.pi * ρ)| ≤ |Real.pi * ρ| := by
        rw [abs_mul]
        exact (mul_le_mul hC Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have c := abs_add_le (S * Real.cos (Real.pi * ρ)) (C * Real.sin (Real.pi * ρ))
      rw [← hV] at c
      linarith only [a, b, c, hS', hρ]
    have hu := F32.ulp_ge_pow (v := V) (E := -6) (by
      rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [hV1, hS, hρ])
    rw [show (2 : ℝ) ^ ((-6 : ℤ) - 23) = 1 / 2 ^ 29 by norm_num] at hu
    linarith only [h1, h2, hCR, t, w, hS', hV2, he, hu]
  · refine le_trans ?_ (F32.half_ulp_rel V)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    linarith only [h1, h2, hCR, t, w, hS, hρ, hV1, he]

/-- **The cubic is faithful**, on operations with or without FMA. -/
theorem cub_ok {k : BitVec 32 → Binary64 → Binary64} (hk : CubErr k) : RowKerOK k 0 := by
  intro i j R ρ V hj hi hR hRb hρ hV hWV hl h1
  obtain ⟨kf, ke⟩ := hk hi hj hR (hRb.trans (by norm_num))
  have hη : 20 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  have hφρ := phi_le14 (hρ.trans (by norm_num))
  have hφR := phi_le14 (hRb.trans (by norm_num))
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  have hcl := sin_rows hj
  have hS0 : Real.sin (Real.pi * (j / 64)) = 0 ∨ 0.04906 ≤ |Real.sin (Real.pi * (j / 64))| := by
    rcases hcl with ⟨-, -, a⟩ | ⟨a, -⟩ | a
    exacts [.inl a, .inr a, .inr (by linarith only [a])]
  have q1 := (parts_le15 hsq hS0 (hφR.trans (by norm_num))).2
  rw [← Real.sin_add, ← mul_add] at q1
  have hb := budget1 (Real.abs_cos_le_one _) (by rw [← hV, mul_add, Real.sin_add]) ke hWV hφR q1 hφρ hη hl
    (hcl.imp_left fun ⟨_, _, a⟩ => a)
  have hv : |val (k i R)| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (k i R)) (Real.sin (Real.pi * (j / 64 + val R)))
    have b := Real.abs_sin_le_one (Real.pi * (j / 64 + val R))
    have d := Real.abs_sin_le_one (Real.pi * (j / 64))
    refine le_trans ?_ (by norm_num : (3 : ℝ) ≤ 2 ^ (127 : ℤ))
    linarith only [a, b, d, q1, ke, hη]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  exact ⟨f, by rw [Nat.cast_zero, zpow_zero, one_mul]; exact F32.faithful_of_le (by rw [v]) hb⟩

theorem kcub_ok : RowKerOK kcub 0 := cub_ok kcub_err

theorem kcubN_ok : RowKerOK kcubN 0 := cub_ok kcubN_err

end Mathri.Sin.Row
