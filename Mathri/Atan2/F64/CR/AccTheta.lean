/-
The arctangent of the binary64 `atan2` accurate path: `bTheta D X (Y·2^d) d` within
`2^-237·arctan(Y/X)·2^d·F + 125` of `arctan(Y/X)·2^d·F` (`bTheta_spec`), for `F ≤ X < 2F`,
`0 < Y ≤ X` and `Y·2^d < 2X`.

The index (`bJ_spec`, as `Mathri.Atan.arcJ_spec`) leaves `ρ = (128·Y - j·X)/X1 < 1/100` with
`arctan(Y/X) = arctan(j/128) + arctan ρ` (`Mathri.Atan.arc_rot`); `Y1/X1 = 2^d·ρ ≤ Y·2^d/X < 2`;
the reciprocal (`bR_spec`), the square `u`, the Horner scheme (`b_hor`) and the series
(`b_arctan_trunc`) meet in `b_theta_real`. For `j ≥ 1`, `X ≤ 128·Y` gives `2^d < 256`, so `T[j]`'s
error, scaled by `2^d`, stays below `96`; for `j = 0`, `T[0] = 0`.
-/
module

public import Mathri.Atan2.F64.CR.AccRec
import Mathri.Atan2.F64.CR.AccThetaReal
import Mathri.Atan.F64.CR.AccThetaJ

@[expose] public section

namespace Mathri.Atan2

open Mathri.Atan (nd_le2 nd_gt2 arcJ_real arc_rot serS)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `j·X ≤ 128·Y`, `128·Y < (j + 1.27)·X` and `j < 128`. -/
private theorem bJ_spec {D : A2AccData} (hD : A2AccInst D) {X Y : ℕ} (hX : bF ≤ X) (hX2 : X < 2 * bF)
    (hYX : Y ≤ X) :
    bJ D X Y * X ≤ 128 * Y ∧ 12800 * Y < (100 * bJ D X Y + 127) * X ∧ bJ D X Y < 128 := by
  have hx1 : 1024 ≤ X / 2 ^ 244 :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (le_trans (by norm_num [bF]) hX)
  have hx2 : X / 2 ^ 244 < 2048 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (lt_of_lt_of_le hX2 (by norm_num [bF]))
  have hyx : Y / 2 ^ 244 ≤ X / 2 ^ 244 := Nat.div_le_div_right hYX
  have hq := hD.q (X / 2 ^ 244 % 1024) (Nat.mod_lt _ (by norm_num))
  have hm : X / 2 ^ 244 % 1024 + 1025 = X / 2 ^ 244 + 1 := by omega
  rw [hm] at hq
  have hJ : bJ D X Y = Y / 2 ^ 244 * D.Q.getD (X / 2 ^ 244 % 1024) 0 / 2 ^ 17 := rfl
  generalize D.Q.getD (X / 2 ^ 244 % 1024) 0 = Q at hq hJ
  have hj1 := nd_le2 (Y / 2 ^ 244 * Q) 17
  have hj2 := nd_gt2 (Y / 2 ^ 244 * Q) 17
  have hXl := nd_le2 X 244
  have hXh := nd_gt2 X 244
  have hYl := nd_le2 Y 244
  have hYh := nd_gt2 Y 244
  rw [← hJ] at hj1 hj2
  generalize bJ D X Y = J at hj1 hj2 ⊢
  generalize X / 2 ^ 244 = x at *
  generalize Y / 2 ^ 244 = y at *
  have hS : (0 : ℝ) < 2 ^ 244 := by positivity
  rw [Nat.cast_mul] at hj1 hj2
  have hXl' : (x : ℝ) ≤ X / 2 ^ 244 := (le_div_iff₀ hS).2 hXl
  have hXh' : (X : ℝ) / 2 ^ 244 < x + 1 := (div_lt_iff₀ hS).2 (by linarith only [hXh])
  have hYl' : (y : ℝ) ≤ Y / 2 ^ 244 := (le_div_iff₀ hS).2 hYl
  have hYh' : (Y : ℝ) / 2 ^ 244 < y + 1 := (div_lt_iff₀ hS).2 (by linarith only [hYh])
  have h := arcJ_real (x := x) (y := y) (Q := Q) (J := J) (X := X / 2 ^ 244) (Y := Y / 2 ^ 244)
    (by exact_mod_cast hq.1) (by exact_mod_cast hq.2) hj1 hj2 (by exact_mod_cast hx1)
    (by exact_mod_cast hx2) (by positivity) (by exact_mod_cast hyx)
    hXl' hXh' hYl' hYh' (by positivity) (by positivity)
  obtain ⟨h1, h2, h3⟩ := h
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hS] at h1
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hS] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- `T[j]·2^d` within `96` of `arctan(j/128)·2^d·F` when `2^d < 256` or `j = 0`. -/
private theorem b_tab_scaled {D : A2AccData} (hD : A2AccInst D) {j d : ℕ} (hj : j < 128)
    (hd : 0 < j → 2 ^ d < 256) :
    |((D.T.getD j 0 * 2 ^ d : ℕ) : ℝ) - Real.arctan (j / 128) * 2 ^ d * 2 ^ 254| ≤ 96 := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; rw [hD.t0]; simp
  · have hd' : (2 : ℝ) ^ d ≤ 128 := by
      have hd7 : d < 8 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1
        (by have := hd h0; norm_num; exact this)
      have : 2 ^ d ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have ht := hD.tab j hj.le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show Real.arctan (j / 128) * 2 ^ d * 2 ^ 254 = (Real.arctan (j / 128) * 2 ^ 254) * 2 ^ d by
        ring, ← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ d by positivity)]
    calc |(D.T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 254| * 2 ^ d ≤ 3 / 4 * 128 :=
          mul_le_mul ht hd' (by positivity) (by norm_num)
      _ = 96 := by norm_num

/-- **The arctangent**: `θ'` within `2^-237·arctan(Y/X)·2^d·F + 125` of `arctan(Y/X)·2^d·F`. -/
theorem bTheta_spec {D : A2AccData} (hD : A2AccInst D) {X Y d : ℕ} (hX : bF ≤ X)
    (hX2 : X < 2 * bF) (hY : 0 < Y) (hYX : Y ≤ X) (hYd : Y * 2 ^ d < 2 * X) :
    |(bTheta D X (Y * 2 ^ d) d : ℝ) - Real.arctan ((Y : ℝ) / X) * 2 ^ d * 2 ^ 254| ≤
      Real.arctan ((Y : ℝ) / X) * 2 ^ d * 2 ^ 254 / 2 ^ 237 + 125 := by
  have hdiv : Y * 2 ^ d / 2 ^ d = Y := Nat.mul_div_cancel _ (by positivity)
  obtain ⟨hj1, hj2, hj3⟩ := bJ_spec hD hX hX2 hYX
  dsimp only [bTheta]
  rw [hdiv]
  generalize bJ D X Y = j at hj1 hj2 hj3 ⊢
  have hjX : j * X ≤ Y * 128 := by rw [mul_comm Y]; exact hj1
  have hjY : j * Y ≤ 127 * X := Nat.mul_le_mul (by omega) hYX
  have hX1a : 2 ^ 261 ≤ X * 128 + j * Y := by
    have : 2 ^ 261 = 128 * bF := by norm_num [bF]
    omega
  have hX1b : X * 128 + j * Y < 2 ^ 263 := by
    have : 2 ^ 263 = 256 * (2 * bF) := by norm_num [bF]
    omega
  have hρN : 100 * (Y * 128 - j * X) < X * 128 + j * Y := by
    have : 12800 * Y < 100 * (j * X) + 127 * X := by
      rw [add_mul, mul_assoc] at hj2; exact hj2
    omega
  -- `2^d < 256` for `j ≥ 1`
  have hd8 : 0 < j → 2 ^ d < 256 := by
    intro h0
    have h1 : X ≤ 128 * Y := le_trans (Nat.le_mul_of_pos_left X h0) hj1
    have h2 : X * 2 ^ d ≤ 128 * (Y * 2 ^ d) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h1
    have h3 : 128 * (Y * 2 ^ d) < 128 * (2 * X) := by omega
    have hX0 : 0 < X := by unfold bF at hX; omega
    by_contra hn
    push Not at hn
    have : 256 * X ≤ X * 2 ^ d := by rw [mul_comm]; exact Nat.mul_le_mul_left X hn
    omega
  -- `Y1 = 2^d·(128·Y - j·X)`
  have hY1 : Y * 2 ^ d * 128 - j * (X * 2 ^ d) = 2 ^ d * (Y * 128 - j * X) := by
    rw [Nat.mul_sub, show 2 ^ d * (Y * 128) = Y * 2 ^ d * 128 by ring,
      show 2 ^ d * (j * X) = j * (X * 2 ^ d) by ring]
  rw [hY1]
  have hR := bR_spec hD hX1a hX1b (2 ^ d * (Y * 128 - j * X))
  generalize 2 ^ d * (Y * 128 - j * X) * bRec D ((X * 128 + j * Y) / 2 ^ 9) / 2 ^ 263 = r at hR ⊢
  -- `ρ = Y1/X1` on real numbers
  have hX1p : (0 : ℝ) < (X * 128 + j * Y : ℕ) := by exact_mod_cast (show 0 < X * 128 + j * Y by omega)
  have hρ0 : (0 : ℝ) ≤ ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) := by positivity
  have hρ1 : ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) < 1 / 100 := by
    rw [div_lt_iff₀ hX1p]
    have : ((100 * (Y * 128 - j * X) : ℕ) : ℝ) < (X * 128 + j * Y : ℕ) := by exact_mod_cast hρN
    push_cast at this ⊢
    linarith only [this]
  have hXp : (0 : ℝ) < X := by
    have : 0 < X := by unfold bF at hX; omega
    exact_mod_cast this
  have hρY : ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) ≤ (Y : ℝ) / X := by
    rw [div_le_div_iff₀ hX1p hXp]
    have h1 : ((Y * 128 - j * X : ℕ) : ℝ) ≤ Y * 128 := by
      have : Y * 128 - j * X ≤ Y * 128 := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : (X : ℝ) * 128 ≤ (X * 128 + j * Y : ℕ) := by push_cast; nlinarith only [hXp]
    have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith only [h1, h2, hY0, hXp, hρ0]
  have hrot := arc_rot (X := X) (Y := Y) (X1 := (X * 128 + j * Y : ℕ))
    (Y1 := (Y * 128 - j * X : ℕ)) hj3 hXp (by positivity) (by push_cast; ring)
    (by rw [Nat.cast_sub hjX]; push_cast; ring) (by positivity) (by linarith only [hρ1])
  have hYd' : (Y : ℝ) * 2 ^ d < 2 * X := by exact_mod_cast hYd
  have hs1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hρs : (2 : ℝ) ^ d * (((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ)) ≤ 2 := by
    have : (2 : ℝ) ^ d * ((Y : ℝ) / X) < 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hXp]; linarith only [hYd']
    nlinarith only [this, hρY, hs1]
  have eR : (((2 ^ d * (Y * 128 - j * X) : ℕ) : ℝ) / (X * 128 + j * Y : ℕ)) =
      2 ^ d * (((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ)) := by
    push_cast; ring
  rw [eR] at hR
  generalize ((Y * 128 - j * X : ℕ) : ℝ) / (X * 128 + j * Y : ℕ) = ρ at hρ0 hρ1 hR hrot hρs hρY
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- `u = r·r/2^(254 + 2d)`
  have hu1 := nd_le2 (r * r) (254 + 2 * d)
  have hu2 := nd_gt2 (r * r) (254 + 2 * d)
  have hp : (2 : ℝ) ^ (254 + 2 * d) = 2 ^ 254 * (2 ^ d) ^ 2 := by ring
  rw [hp, Nat.cast_mul] at hu1 hu2
  generalize r * r / 2 ^ (254 + 2 * d) = u at hu1 hu2 ⊢
  have hF : (2 : ℝ) ^ 250 ≤ 2 ^ 254 := by norm_num
  have hFp : (0 : ℝ) < 2 ^ 254 := by positivity
  -- `u·8192 ≤ F`
  have hu' : (u : ℝ) * 8192 ≤ 2 ^ 254 := by
    have hrb : (r : ℝ) ≤ 2 ^ d * (2 ^ 254 / 99) := by
      have := (abs_le.1 hR).2
      have h1 : 2 ^ d * ρ * 2 ^ 254 ≤ 2 ^ d * (2 ^ 254 / 100) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [hρ1, hFp]
      have h2 : 2 ^ d * ρ * 9 + 1 ≤ 2 ^ d * (2 ^ 254 / 9900) := by
        have : (19 : ℝ) ≤ 2 ^ 254 / 9900 := by rw [le_div_iff₀ (by norm_num)]; norm_num
        nlinarith only [hρs, hs1, this]
      have e : (2 : ℝ) ^ d * (2 ^ 254 / 100) + 2 ^ d * (2 ^ 254 / 9900) = 2 ^ d * (2 ^ 254 / 99) := by
        ring
      linarith only [this, h1, h2, e]
    have hrr : (r : ℝ) * r ≤ (2 ^ d * (2 ^ 254 / 99)) * (2 ^ d * (2 ^ 254 / 99)) :=
      mul_le_mul hrb hrb hr0 (by positivity)
    have hS2 : (0 : ℝ) < 2 ^ 254 * (2 ^ d) ^ 2 := by positivity
    have : (u : ℝ) * 8192 * (2 ^ 254 * (2 ^ d) ^ 2) ≤ 2 ^ 254 * (2 ^ 254 * (2 ^ d) ^ 2) := by
      have e : (2 ^ d * (2 ^ 254 / 99) : ℝ) * (2 ^ d * (2 ^ 254 / 99)) =
          2 ^ 254 * (2 ^ 254 * (2 ^ d) ^ 2) / 9801 := by ring
      rw [e] at hrr
      nlinarith only [hu1, hrr, hS2]
    exact le_of_mul_le_mul_right this hS2
  have hu : u * 8192 ≤ bF := by exact_mod_cast hu'
  obtain ⟨hhF, hhor⟩ := b_hor hu
  generalize bHor u bC = h at hhor hhF ⊢
  -- `m = r·h/F`
  have hm1 := nd_le2 (r * h) 254
  have hm2 := nd_gt2 (r * h) 254
  change ((r * h / bF : ℕ) : ℝ) * 2 ^ 254 ≤ _ at hm1
  change _ < ((r * h / bF : ℕ) : ℝ) * 2 ^ 254 + 2 ^ 254 at hm2
  rw [Nat.cast_mul] at hm1 hm2
  generalize r * h / bF = m at hm1 hm2 ⊢
  -- the series
  have hv0 : (0 : ℝ) ≤ u / 2 ^ 254 := by positivity
  have hv : (u : ℝ) / 2 ^ 254 ≤ 1 / 1000 := by
    rw [div_le_iff₀ hFp]; linarith only [hu']
  have hρ2 : ρ ^ 2 ≤ 1 / 1000 := by nlinarith only [hρ0, hρ1]
  have hs := b_serS_lip hv0 hv (sq_nonneg ρ) hρ2
  have hs0 := b_serS_lip (sq_nonneg ρ) hρ2 le_rfl (by norm_num)
  rw [b_serS_zero, sub_zero, abs_of_nonneg (sq_nonneg ρ)] at hs0
  have hA := b_arctan_trunc 18 hρ0 (by linarith only [hρ1])
  have key := b_theta_real hF hs1 hρ0 hρ1 hρs hr0 hR hu1 hu2 hhor hm1 hm2 hA hs hs0
  have hT := b_tab_scaled hD hj3 (fun h0 => hd8 h0)
  have hB : 0 ≤ Real.arctan ((j : ℝ) / 128) := Real.arctan_nonneg.mpr (by positivity)
  have hAρ : 0 ≤ Real.arctan ρ := Real.arctan_nonneg.mpr hρ0
  push_cast
  rw [hrot]
  push_cast at hT
  have hBF : 0 ≤ Real.arctan ((j : ℝ) / 128) * 2 ^ d * 2 ^ 254 := by positivity
  have k1 := abs_le.mp key
  have k2 := abs_le.mp hT
  have e1 : (Real.arctan ((j : ℝ) / 128) + Real.arctan ρ) * 2 ^ d * 2 ^ 254 =
      Real.arctan ((j : ℝ) / 128) * 2 ^ d * 2 ^ 254 + Real.arctan ρ * 2 ^ d * 2 ^ 254 := by ring
  have e2 : Real.arctan ρ * 2 ^ d * 2 ^ 254 / 2 ^ 237 ≤
      (Real.arctan ((j : ℝ) / 128) + Real.arctan ρ) * 2 ^ d * 2 ^ 254 / 2 ^ 237 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [e1]; linarith only [hBF]
  rw [abs_le, e1]
  constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, hBF, e2, e1]

end Mathri.Atan2
