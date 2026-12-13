/-
The arctangent of the binary64 `atan`/`asin`/`acos` accurate path: `arcTheta D X Y` within
`2^-140·arctan(Y/X)·F + 8` of `arctan(Y/X)·F`.

The rotation (`Mathri.Atan.arcJ_spec`, `Mathri.Atan.arc_rot`) leaves `ρ = Y1/X1 < 1/100`; the
reciprocal (`Mathri.Atan.arcR_spec`) gives `r` within `ρ·(F/10^43 + 5) + 1` of `ρ·F`; the Horner
scheme (`Mathri.Atan.hor_C`) is within `2` of `F·S(u/F)`, and the series (`Mathri.Atan.arctan_trunc`)
within `2ρ^23` of `arctan ρ`.
-/
module

public import Mathri.Atan.F64.CR.AccThetaRec
public import Mathri.Atan.F64.CR.AccThetaHor
public import Mathri.Atan.F64.CR.AccThetaFin

@[expose] public section

namespace Mathri.Atan

set_option maxRecDepth 20000

theorem arcTheta_spec {D : ArcAccData} (hD : ArcAccInst D) {X Y : ℕ} (hX : aF ≤ X) (hX2 : X < 2 * aF)
    (hY : 0 < Y) (hYX : Y ≤ X) :
    |(arcTheta D X Y : ℝ) - Real.arctan ((Y : ℝ) / X) * aF| ≤
      Real.arctan ((Y : ℝ) / X) * aF / 2 ^ 140 + 8 := by
  obtain ⟨hj1, hj2, hj3⟩ := arcJ_spec hD hX hX2 hYX
  dsimp only [arcTheta]
  generalize arcJ D X Y = j at hj1 hj2 hj3 ⊢
  have hjX : j * X ≤ Y * 128 := by rw [mul_comm Y]; exact hj1
  have hjY : j * Y ≤ 127 * X := Nat.mul_le_mul (by omega) hYX
  have hX1a : 2 ^ 197 ≤ X * 128 + j * Y := by
    have : 2 ^ 197 = 128 * aF := by norm_num [aF]
    omega
  have hX1b : X * 128 + j * Y < 2 ^ 199 := by
    have : 2 ^ 199 = 256 * (2 * aF) := by norm_num [aF]
    omega
  have hρN : 100 * (Y * 128 - j * X) < X * 128 + j * Y := by
    have : 12800 * Y < 100 * (j * X) + 127 * X := by
      rw [add_mul, mul_assoc] at hj2; exact hj2
    omega
  have hR := arcR_spec hD hX1a hX1b (Y * 128 - j * X)
  generalize (Y * 128 - j * X) * (arcRecStep ((X * 128 + j * Y) / 2 ^ 9))^[4]
    (D.RD.getD ((X * 128 + j * Y) / 2 ^ 9 / 2 ^ 180 % 1024) 0 * 2 ^ 178) / 2 ^ 199 = r at hR ⊢
  have hFc : ((aF : ℕ) : ℝ) = 2 ^ 190 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hFc]
  have hF : (2 : ℝ) ^ 150 ≤ 2 ^ 190 := by norm_num
  -- `ρ = Y1/X1`
  have hX1p : (0 : ℝ) < (X * 128 + j * Y : ℕ) := by exact_mod_cast (show 0 < X * 128 + j * Y by omega)
  have hρ0 : (0 : ℝ) ≤ ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) := by positivity
  have hρ1 : ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) < 1 / 100 := by
    rw [div_lt_iff₀ hX1p]
    have : ((100 * (Y * 128 - j * X) : ℕ) : ℝ) < (X * 128 + j * Y : ℕ) := by exact_mod_cast hρN
    push_cast at this ⊢
    linarith only [this]
  have hrot := arc_rot (X := X) (Y := Y) (X1 := (X * 128 + j * Y : ℕ))
    (Y1 := (Y * 128 - j * X : ℕ)) hj3 (by positivity) (by positivity) (by push_cast; ring)
    (by rw [Nat.cast_sub hjX]; push_cast; ring) (by positivity) (by linarith only [hρ1])
  generalize ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) = ρ at hρ0 hρ1 hR hrot
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr99 := theta_r_le hF hρ1 hR
  -- `u = r·r/F`
  have hu1 := nd_le2 (r * r) 190
  have hu2 := nd_gt2 (r * r) 190
  change ((r * r / aF : ℕ) : ℝ) * 2 ^ 190 ≤ _ at hu1
  change _ < ((r * r / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 at hu2
  rw [Nat.cast_mul] at hu1 hu2
  generalize r * r / aF = u at hu1 hu2 ⊢
  have hu' : (u : ℝ) * 8192 ≤ 2 ^ 190 := by
    have hrr : (r : ℝ) * r ≤ (2 ^ 190 / 99) * (2 ^ 190 / 99) :=
      mul_le_mul hr99 hr99 hr0 (by positivity)
    have : (u : ℝ) * 8192 * 2 ^ 190 ≤ 2 ^ 190 * 2 ^ 190 := by linarith only [hu1, hrr]
    exact le_of_mul_le_mul_right this (by positivity)
  have hu : u * 8192 ≤ aF := by exact_mod_cast hu'
  have hor := hor_C hD hu
  generalize arcHor u D.C = h at hor ⊢
  -- `m = r·h/F`
  have hm1 := nd_le2 (r * h) 190
  have hm2 := nd_gt2 (r * h) 190
  change ((r * h / aF : ℕ) : ℝ) * 2 ^ 190 ≤ _ at hm1
  change _ < ((r * h / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 at hm2
  rw [Nat.cast_mul] at hm1 hm2
  generalize r * h / aF = m at hm1 hm2 ⊢
  -- the series
  have hv0 : (0 : ℝ) ≤ u / 2 ^ 190 := by positivity
  have hv : (u : ℝ) / 2 ^ 190 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hu']
  have hρ2 : ρ ^ 2 ≤ 1 / 1000 := by nlinarith only [hρ0, hρ1]
  have hs := serS_lip hv0 hv (sq_nonneg ρ) hρ2
  have hs0 := serS_lip (sq_nonneg ρ) hρ2 le_rfl (by norm_num)
  rw [serS_zero, sub_zero, abs_of_nonneg (sq_nonneg ρ)] at hs0
  have hA := arctan_trunc hρ0 (by linarith only [hρ1])
  have key := theta_real hF hρ0 hρ1 hr0 hR hu1 hu2 hor.2 hm1 hm2 hA hs hs0
  have hT := hD.tab j (by omega)
  have hB : 0 ≤ Real.arctan ((j : ℝ) / 128) := Real.arctan_nonneg.mpr (by positivity)
  push_cast
  rw [hrot]
  have hBF : 0 ≤ Real.arctan ((j : ℝ) / 128) * 2 ^ 190 := by positivity
  have k1 := abs_le.mp key
  have k2 := abs_le.mp hT
  rw [abs_le]
  constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, hBF]

end Mathri.Atan
