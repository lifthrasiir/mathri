/-
The error of the middle tiers of the binary64 functions of `log(1 + x)` (`Mathri.Log1p.F64.DDMid`) on
real numbers.
-/
module

public import Mathri.Log.F64.CR.FastDD
import Mathri.Log.F64.CR.FastDDErr
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2

set_option exponentiation.threshold 2000

/-- The error on real numbers, `M = |s + v·c|`, `c` near `1/L`: `z` near `h + l`. The head is
within `β·2^-53·M`, `β = 1` where one rounding makes it. -/
theorem dm_real {L c Kk s lo v W v2 q Q φ Φ β δ d D h l0 l r G ℓ ℓ' M : ℝ}
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10) (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2)
    (hcL : |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99) (hM : M = |s + v * c|) (hv : |v| ≤ 23 / 4000)
    (hW : W = v * v) (hvM : |v| ≤ 297 / 100 * (M * L)) (hWM : W ≤ 17 / 1000 * (M * L))
    (hsM : |s| ≤ 4 * M) (hlo : |lo| ≤ |s| / 2 ^ 29) (hK : |(s + lo) * L - Kk| ≤ |s| / 2 ^ 72)
    (hδ : |δ| ≤ 203 / 100 / 2 ^ 53)
    (hδ' : |δ| ≤ 101 / 100 / 2 ^ 53 ∧ ℓ' = ℓ ∨ 30 ≤ |ℓ| ∧ |ℓ' - ℓ| ≤ 11 / 10 / 2 ^ 53) (hD : D = δ * (1 + v)) (rd : Rnd d D)
    (hβ : β ≤ 4) (rh : |h - (s + v * c)| ≤ β / 2 ^ 53 * M + 1 / 2 ^ 198)
    (r0 : |l0 - (lo + d * c)| ≤ |lo + d * c| / 2 ^ 53 + 4 / 2 ^ 106)
    (rv : Rnd v2 W) (hq : |q| ≤ 78 / 100) (hqQ : |q - Q| ≤ 4 / 2 ^ 53)
    (rl : |l - (v2 * q + l0)| ≤ 101 / 100 * (|v2 * q| + |v2 * q + l0|) / 2 ^ 53 + 1 / 2 ^ 198)
    (rr : Rnd r (h + l))
    (hG : G * L = Real.log (1 + v) - v) (hφ : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hφ0 : 0 ≤ φ)
    (hΦ : φ * L * (17 / 1000) ≤ Φ)
    (hℓ : ℓ = Kk + Real.log (1 + v) + Real.log (1 + δ)) (hℓ0 : 1 / 2 ^ 27 ≤ |ℓ|) :
    |r - ℓ' / L| ≤ (Φ + β + 51 / 10) / 2 ^ 53 * M ∧ 96 / 100 * M ≤ |ℓ' / L| ∧
      |h| ≤ 2 * M ∧ |l| ≤ M := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hM0 : 0 ≤ M := hM ▸ abs_nonneg _
  have hW0 : 0 ≤ W := hW ▸ mul_self_nonneg v
  have hW1 : W ≤ 1 / 2 ^ 14 := by
    rw [hW, ← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have hML : M * L ≤ 24 / 10 * M := by
    have := mul_le_mul_of_nonneg_left hL2 hM0; linarith only [this]
  have hv1 := abs_le.1 hv
  -- division by `L`
  have dv : ∀ {x e : ℝ}, |x| ≤ e * L → |x / L| ≤ e := fun h => by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]; exact h
  have hLe : ∀ {e : ℝ}, 0 ≤ e → e ≤ 3 / 2 * e * L := fun he => by
    have := mul_le_mul_of_nonneg_left hL1 he; linarith only [this, he]
  -- `log(1 + δ)`
  have hlin := log1p_lin (x := δ) (by linarith only [hδ])
  have hδ2 : 2 * δ ^ 2 ≤ 9 / 2 ^ 106 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    linarith only [this]
  have bD : |D| ≤ 205 / 100 / 2 ^ 53 := by
    rw [hD, abs_mul]
    have h1 : |1 + v| ≤ 1006 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [hv1.1, hv1.2]
    have := mul_le_mul hδ h1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ed, bd⟩ := rd.abs_le bD
  have hcL' : |c - 1 / L| ≤ 3 / 2 / 2 ^ 54 := by
    rw [show c - 1 / L = (c * L - 1) / L by field_simp]
    refine dv (hcL.trans ?_)
    linarith only [hL1]
  -- the exact parts
  have T2 : |v * (c - 1 / L)| ≤ 745 / 1000 / 2 ^ 53 * M := by
    rw [show v * (c - 1 / L) = v * (c * L - 1) / L by field_simp]
    refine dv ?_
    rw [abs_mul]
    have h1 := mul_le_mul hvM hcL (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ M * L := mul_nonneg hM0 hL0.le
    linarith only [h1, h2]
  have T3 : |((s + lo) * L - Kk) / L| ≤ 6 / 2 ^ 72 * M := by
    refine dv (hK.trans ?_)
    have := mul_le_mul_of_nonneg_left hL1 hM0
    linarith only [this, hsM, hM0]
  have T4 : φ / 2 ^ 53 * W ≤ Φ / 2 ^ 53 * M := by
    have h1 := mul_le_mul_of_nonneg_left hWM hφ0
    have h2 := mul_le_mul_of_nonneg_right hΦ hM0
    linarith only [h1, h2]
  -- the size of the result, and `M` from below
  have hdc : |d * c| ≤ 320 / 100 / 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul bd hc1 hc0 (by norm_num); linarith only [this]
  have hGb : |G| ≤ 18 / 1000 * M := by
    have h1 : |G * L| ≤ 58 / 10000 * |v| := by rw [hG]; exact log_rest hv
    rw [abs_mul, abs_of_pos hL0] at h1
    refine le_of_mul_le_mul_right ?_ hL0
    linarith only [h1, hvM, mul_nonneg hM0 hL0.le]
  have e2 : ℓ / L - (s + v * c) = lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L +
      Real.log (1 + δ) / L + G := by
    have : G = (Real.log (1 + v) - v) / L := by rw [← hG]; field_simp
    rw [hℓ, this]; field_simp; ring
  have E2 : |ℓ / L - (s + v * c)| ≤ 19 / 1000 * M + 4 / 2 ^ 53 := by
    rw [e2]
    have a1 := abs_add_le (lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L + Real.log (1 + δ) / L) G
    have a2 := abs_add_le (lo - v * (c - 1 / L) - ((s + lo) * L - Kk) / L) (Real.log (1 + δ) / L)
    have a3 := abs_sub (lo - v * (c - 1 / L)) (((s + lo) * L - Kk) / L)
    have a4 := abs_sub lo (v * (c - 1 / L))
    have m1 : |Real.log (1 + δ) / L| ≤ 3 / 2 * (205 / 100 / 2 ^ 53) := by
      refine dv (le_trans ?_ (hLe (by norm_num)))
      have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ
      linarith only [this, hlin, hδ2, hδ]
    linarith only [a1, a2, a3, a4, m1, T2, T3, hGb, hlo, hsM, hM0]
  have hM1 : 1 / 2 ^ 29 ≤ M := by
    have h1 : 1 / 2 ^ 27 ≤ |ℓ / L| * (24 / 10) := by
      rw [abs_div, abs_of_pos hL0, div_mul_eq_mul_div, le_div_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg ℓ)
      linarith only [this, hℓ0, hL2]
    have h2 := abs_sub_abs_le_abs_sub (ℓ / L) (s + v * c)
    rw [← hM] at h2
    linarith only [h1, h2, E2]
  have hM2 : 30 ≤ |ℓ| → 12 ≤ M := fun h30 => by
    have h1 : 30 ≤ |ℓ / L| * (24 / 10) := by
      rw [abs_div, abs_of_pos hL0, div_mul_eq_mul_div, le_div_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg ℓ)
      linarith only [this, h30, hL2]
    have h2 := abs_sub_abs_le_abs_sub (ℓ / L) (s + v * c)
    rw [← hM] at h2
    linarith only [h1, h2, E2]
  -- the part of `T`, and `ℓ'` for `ℓ`
  have T1 : |d * c - Real.log (1 + δ) / L| + |(ℓ' - ℓ) / L| ≤ 300 / 100 / 2 ^ 53 * M + 1 / 2 ^ 101 := by
    have e : d * c - Real.log (1 + δ) / L = (d - D) * c + D * (c - 1 / L) + δ * v / L +
        -((Real.log (1 + δ) - δ) / L) := by rw [hD]; field_simp; ring
    rw [e]
    have a1 := abs_add_le ((d - D) * c + D * (c - 1 / L) + δ * v / L)
      (-((Real.log (1 + δ) - δ) / L))
    have a2 := abs_add_le ((d - D) * c + D * (c - 1 / L)) (δ * v / L)
    have a3 := abs_add_le ((d - D) * c) (D * (c - 1 / L))
    rw [abs_neg] at a1
    rw [abs_mul, abs_mul, abs_of_nonneg hc0] at a3
    have m1 := mul_le_mul ed hc1 hc0 (by norm_num)
    have m2 := mul_le_mul bD hcL' (abs_nonneg _) (by norm_num)
    have m3 : |δ * v / L| + |(ℓ' - ℓ) / L| ≤ 300 / 100 / 2 ^ 53 * M := by
      have h2 : 0 ≤ M * L := mul_nonneg hM0 hL0.le
      rcases hδ' with ⟨h, rfl⟩ | ⟨h30, h⟩
      · rw [sub_self, zero_div, abs_zero, add_zero]
        refine dv ?_
        rw [abs_mul]
        have h1 := mul_le_mul h hvM (abs_nonneg _) (by norm_num)
        linarith only [h1, h2]
      · have hM12 := hM2 h30
        have i1 : |δ * v / L| ≤ 2 / 100 / 2 ^ 53 := dv (by
          rw [abs_mul]
          have h1 := mul_le_mul hδ hv (abs_nonneg _) (by norm_num)
          linarith only [h1, hL1])
        have i2 : |(ℓ' - ℓ) / L| ≤ 17 / 10 / 2 ^ 53 := dv (h.trans (by linarith only [hL1]))
        linarith only [i1, i2, hM12]
    have m4 : |(Real.log (1 + δ) - δ) / L| ≤ 3 / 2 * (9 / 2 ^ 106) :=
      dv ((hlin.trans hδ2).trans (hLe (by norm_num)))
    linarith only [a1, a2, a3, m1, m2, m3, m4]
  have e1 : s + v * c + lo + d * c + W * Q - ℓ / L = v * (c - 1 / L) + ((s + lo) * L - Kk) / L +
      (d * c - Real.log (1 + δ) / L) + (W * Q - G) := by
    have : G = (Real.log (1 + v) - v) / L := by rw [← hG]; field_simp
    rw [hℓ, this]; field_simp; ring
  have E1 : |s + v * c + lo + d * c + W * Q - ℓ / L| + |(ℓ' - ℓ) / L| ≤
      (Φ + 3746 / 1000) / 2 ^ 53 * M + 1 / 2 ^ 101 := by
    rw [e1]
    have a1 := abs_add_le (v * (c - 1 / L) + ((s + lo) * L - Kk) / L +
      (d * c - Real.log (1 + δ) / L)) (W * Q - G)
    have a2 := abs_add_le (v * (c - 1 / L) + ((s + lo) * L - Kk) / L) (d * c - Real.log (1 + δ) / L)
    have a3 := abs_add_le (v * (c - 1 / L)) (((s + lo) * L - Kk) / L)
    linarith only [a1, a2, a3, T1, T2, T3, T4, hφ, hM0]
  -- the roundings
  have hβM : β / 2 ^ 53 * M ≤ 4 / 2 ^ 53 * M :=
    mul_le_mul_of_nonneg_right (by linarith only [hβ]) hM0
  rw [Rnd, abs_of_nonneg hW0] at rv
  have hWM' : W ≤ 41 / 1000 * M := by linarith only [hWM, hML, hM0]
  have b0 : |lo + d * c| ≤ M / 2 ^ 20 := by
    have := abs_add_le lo (d * c); linarith only [this, hdc, hlo, hsM, hM1]
  have x0 : |l0 - (lo + d * c)| ≤ M / 2 ^ 72 := by linarith only [r0, b0, hM1]
  have y0 : |l0| ≤ 101 / 100 * M / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub l0 (lo + d * c); linarith only [this, x0, b0, hM0]
  have hv2 : |v2| ≤ 42 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    linarith only [this, rv, hWM', hM1]
  have bq : |v2 * q| ≤ 34 / 1000 * M := by
    rw [abs_mul]
    have := mul_le_mul hv2 hq (abs_nonneg _) (by positivity); linarith only [this, hM0]
  have bl : |v2 * q + l0| ≤ 35 / 1000 * M := by
    have := abs_add_le (v2 * q) l0; linarith only [this, bq, y0, hM1]
  have x1 : |l - (v2 * q + l0)| ≤ 72 / 1000 / 2 ^ 53 * M := by linarith only [rl, bq, bl, hM1]
  have y1 : |l| ≤ 36 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub l (v2 * q + l0); linarith only [this, x1, bl, hM0]
  have bh : |h| ≤ 1001 / 1000 * M := by
    have := abs_sub_abs_le_abs_sub h (s + v * c)
    rw [← hM] at this; linarith only [this, rh, hβM, hM1]
  have br : |h + l| ≤ 1038 / 1000 * M := by
    have := abs_add_le h l; linarith only [this, bh, y1, hM1]
  obtain ⟨x2, -⟩ := rr.abs_le br
  have x3 : |v2 * q - W * Q| ≤ 20 / 100 / 2 ^ 53 * M := by
    have e : v2 * q - W * Q = (v2 - W) * q + W * (q - Q) := by ring
    rw [e]
    have a1 := abs_add_le ((v2 - W) * q) (W * (q - Q))
    rw [abs_mul, abs_mul, abs_of_nonneg hW0] at a1
    have m1 := mul_le_mul rv hq (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left hqQ hW0
    have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 90 * M := by linarith only [hM1]
    linarith only [a1, m1, m2, hWM', h200, hM0]
  refine ⟨?_, ?_, by linarith only [bh, hM0], by linarith only [y1, hM1]⟩
  · have e : r - ℓ' / L = (r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q) + (l0 - (lo + d * c)) + (s + v * c + lo + d * c + W * Q - ℓ / L) + -((ℓ' - ℓ) / L) := by ring
    rw [e]
    have a0 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q) + (l0 - (lo + d * c)) + (s + v * c + lo + d * c + W * Q - ℓ / L)) (-((ℓ' - ℓ) / L))
    rw [abs_neg] at a0
    have a1 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q) + (l0 - (lo + d * c))) (s + v * c + lo + d * c + W * Q - ℓ / L)
    have a2 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0)) +
        (v2 * q - W * Q)) (l0 - (lo + d * c))
    have a3 := abs_add_le ((r - (h + l)) + (h - (s + v * c)) + (l - (v2 * q + l0))) (v2 * q - W * Q)
    have a4 := abs_add_le ((r - (h + l)) + (h - (s + v * c))) (l - (v2 * q + l0))
    have a5 := abs_add_le (r - (h + l)) (h - (s + v * c))
    linarith only [a0, a1, a2, a3, a4, a5, x0, x1, x2, x3, rh, E1, hM1]
  · have := abs_sub_abs_le_abs_sub (s + v * c) (ℓ / L)
    rw [abs_sub_comm, ← hM] at this
    have k : |(ℓ' - ℓ) / L| ≤ 1 / 2 ^ 50 * M := by
      rcases hδ' with ⟨-, rfl⟩ | ⟨h30, h⟩
      · rw [sub_self, zero_div, abs_zero]; positivity
      · exact dv (h.trans (by
          have := mul_le_mul_of_nonneg_left hL1 hM0
          linarith only [this, hM2 h30]))
    have k2 := abs_sub_abs_le_abs_sub (ℓ / L) (ℓ / L - ℓ' / L)
    rw [sub_sub_cancel, abs_sub_comm (ℓ / L) (ℓ' / L), ← sub_div] at k2
    linarith only [this, E2, hM1, k, k2]

end Mathri.Log1p
