/-
The error of the accurate tiny path of the binary64 `atan2pi` (`Mathri.Atanpi.LinAtan2Tiny`): on
the words `wa`, `wb` and the flag `s` with `d = Eb + 64·s - Ea ≥ 55`, the value
`N = 2^256 + a2tRr` lies within `23` of `f·2^(257 + d + k)`, `f = arctan(Q)/π`, `Q = P·2^-d`,
`P = Ma/Mb` (`a2t_main`): every reduction of the model modulo its limbs vanishes, and

* `r` within `19` of `P·2^254` (`Mathri.Atan2.bR_spec`), the remainder `ρ` exact (`t_rho`), `q`
  within `1 + 2^-12` of `P·2^286`, `M0` within `17.01` of `(P/π)·2^260`;
* `Z` within `1.01` of `Q²·2^256`, `G` within `2.4` of `(Q²/3 - Q⁴/5)·2^256`;
* `M` within `44` of `(P/π)·2^260·arctan(Q)/Q`, in `(2^257, 2^260)`.
-/
module

public import Mathri.Atanpi.F64.LinAtan2Tiny
public import Mathri.Atan2.F64.CR.AccInst
import Mathri.Atan2.F64.CR.AccRec
import Mathri.Atan.F64.CR.AccThetaJ
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.Atan2

set_option exponentiation.threshold 2000

theorem arcM_ge (w : ℕ) : 2 ^ 52 ≤ arcM w := by unfold arcM; omega

/-! ## `r`, `ρ`, `δ`, `q` -/

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- `r = ⌊Ma·R/2^54⌋` within `19` of `P·2^254`. -/
theorem t_r (wa wb : ℕ) :
    a2tr D wa wb = arcM wa * a2tR D wb / 2 ^ 54 ∧
      |(a2tr D wa wb : ℝ) - (arcM wa : ℝ) / arcM wb * 2 ^ 254| ≤ 19 := by
  have hMa := arcM_ge wa
  have hMa2 := arcM_lt wa
  have hMb := arcM_ge wb
  have hMb2 := arcM_lt wb
  have h1 : 2 ^ 261 ≤ arcM wb * 2 ^ 209 := by
    calc 2 ^ 261 = 2 ^ 52 * 2 ^ 209 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ hMb
  have h2 : arcM wb * 2 ^ 209 < 2 ^ 263 := by
    calc arcM wb * 2 ^ 209 < 2 ^ 53 * 2 ^ 209 := Nat.mul_lt_mul_of_pos_right hMb2 (by positivity)
      _ ≤ _ := by norm_num
  have h := bR_spec hD h1 h2 (arcM wa * 2 ^ 209)
  have e1 : arcM wb * 2 ^ 209 / 2 ^ 9 = arcM wb * 2 ^ 200 := by
    rw [show (2 : ℕ) ^ 209 = 2 ^ 200 * 2 ^ 9 by norm_num, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity)]
  have e2 : arcM wa * 2 ^ 209 * a2tR D wb / 2 ^ 263 = arcM wa * a2tR D wb / 2 ^ 54 := by
    rw [show arcM wa * 2 ^ 209 * a2tR D wb = arcM wa * a2tR D wb * 2 ^ 209 by ring,
      show (2 : ℕ) ^ 263 = 2 ^ 54 * 2 ^ 209 by norm_num, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [e1, show bRec D (arcM wb * 2 ^ 200) = a2tR D wb from rfl, e2] at h
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have e3 : ((arcM wa * 2 ^ 209 : ℕ) : ℝ) / ((arcM wb * 2 ^ 209 : ℕ) : ℝ) = (arcM wa : ℝ) / arcM wb := by
    push_cast; field_simp
  rw [e3] at h
  have hP : (arcM wa : ℝ) / arcM wb ≤ 2 := by
    rw [div_le_iff₀ hMb0]
    have h1 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast hMa2
    have h2 : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast hMb
    linarith only [h1, h2]
  have hb : |((arcM wa * a2tR D wb / 2 ^ 54 : ℕ) : ℝ) - (arcM wa : ℝ) / arcM wb * 2 ^ 254| ≤ 19 :=
    h.trans (by linarith only [hP])
  have hlt : arcM wa * a2tR D wb / 2 ^ 54 < 2 ^ (32 * 8) := by
    have := (abs_le.1 hb).2
    have h3 : ((arcM wa * a2tR D wb / 2 ^ 54 : ℕ) : ℝ) < 2 ^ (32 * 8) := by
      nlinarith only [this, hP]
    exact_mod_cast h3
  have hr : a2tr D wa wb = arcM wa * a2tR D wb / 2 ^ 54 := by
    unfold a2tr; rw [Nat.mod_eq_of_lt (by norm_num at hlt ⊢; exact hlt)]
  exact ⟨hr, by rw [hr]; exact hb⟩

end

/-- The remainder from its words: `(32·Mb - r·Mb) mod 2^64` is `X·2^64 + 32·Mb - r·Mb` when that
lies in `[13·Mb, 51·Mb]`. -/
private theorem rho_nat {X r Mb : ℕ} (hMb : Mb < 2 ^ 53) (h1 : r * Mb + 13 * Mb ≤ X * 2 ^ 64 + 32 * Mb)
    (h2 : X * 2 ^ 64 + 32 * Mb ≤ r * Mb + 51 * Mb) :
    (2 ^ 64 - r % 2 ^ 64 * Mb % 2 ^ 64 + Mb * 2 ^ 5 % 2 ^ 64) % 2 ^ 64 + r * Mb = X * 2 ^ 64 + 32 * Mb := by
  have e : r * Mb = r % 2 ^ 64 * Mb + 2 ^ 64 * (r / 2 ^ 64 * Mb) := by
    conv_lhs => rw [← Nat.mod_add_div r (2 ^ 64)]
    ring
  rw [e] at h1 h2 ⊢
  generalize r % 2 ^ 64 * Mb = u at h1 h2 ⊢
  generalize r / 2 ^ 64 * Mb = v at h1 h2 ⊢
  omega

private theorem rho_bounds {r Ma Mb : ℕ} (hMb : 0 < Mb) (hr : |(r : ℝ) - (Ma : ℝ) / Mb * 2 ^ 254| ≤ 19) :
    r * Mb + 13 * Mb ≤ Ma * 2 ^ 190 * 2 ^ 64 + 32 * Mb ∧
      Ma * 2 ^ 190 * 2 ^ 64 + 32 * Mb ≤ r * Mb + 51 * Mb := by
  have hMb0 : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have e : ((Ma : ℝ) / Mb * 2 ^ 254) * Mb = Ma * 2 ^ 254 := by field_simp
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have m1 := mul_le_mul_of_nonneg_right hr1 hMb0.le
  have m2 := mul_le_mul_of_nonneg_right hr2 hMb0.le
  constructor
  · have : ((r * Mb + 13 * Mb : ℕ) : ℝ) ≤ ((Ma * 2 ^ 190 * 2 ^ 64 + 32 * Mb : ℕ) : ℝ) := by
      push_cast; nlinarith only [m1, m2, e]
    exact_mod_cast this
  · have : ((Ma * 2 ^ 190 * 2 ^ 64 + 32 * Mb : ℕ) : ℝ) ≤ ((r * Mb + 51 * Mb : ℕ) : ℝ) := by
      push_cast; nlinarith only [m1, m2, e]
    exact_mod_cast this

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- **The remainder is exact**: `ρ + r·Mb = Ma·2^254 + 32·Mb`, `ρ ≤ 51·Mb`. -/
theorem t_rho (wa wb : ℕ) :
    a2tRho D wa wb + a2tr D wa wb * arcM wb = arcM wa * 2 ^ 254 + 32 * arcM wb ∧
      a2tRho D wa wb ≤ 51 * arcM wb := by
  obtain ⟨-, hr⟩ := t_r hD wa wb
  obtain ⟨h1, h2⟩ := rho_bounds (by have := arcM_ge wb; omega) hr
  have h := rho_nat (arcM_lt wb) h1 h2
  have e2 : arcM wa * 2 ^ 190 * 2 ^ 64 = arcM wa * 2 ^ 254 := by ring
  rw [e2] at h h1
  unfold a2tRho
  refine ⟨h, ?_⟩
  omega

end

/-! ## `δ`, `q`, `M0` -/

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- The reciprocal times `Y1`: `⌊Y1·R/2^263⌋` within `Y1/(Mb·2^209)·9 + 1` of `Y1·2^45/Mb`. -/
private theorem rec_mul (wb Y1 : ℕ) :
    |((Y1 * a2tR D wb / 2 ^ 263 : ℕ) : ℝ) - (Y1 : ℝ) * 2 ^ 45 / arcM wb| ≤
      (Y1 : ℝ) / (arcM wb * 2 ^ 209) * 9 + 1 := by
  have hMb := arcM_ge wb
  have hMb2 := arcM_lt wb
  have h1 : 2 ^ 261 ≤ arcM wb * 2 ^ 209 := by
    calc 2 ^ 261 = 2 ^ 52 * 2 ^ 209 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ hMb
  have h2 : arcM wb * 2 ^ 209 < 2 ^ 263 := by
    calc arcM wb * 2 ^ 209 < 2 ^ 53 * 2 ^ 209 := Nat.mul_lt_mul_of_pos_right hMb2 (by positivity)
      _ ≤ _ := by norm_num
  have h := bR_spec hD h1 h2 Y1
  have e1 : arcM wb * 2 ^ 209 / 2 ^ 9 = arcM wb * 2 ^ 200 := by
    rw [show (2 : ℕ) ^ 209 = 2 ^ 200 * 2 ^ 9 by norm_num, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity)]
  rw [e1, show bRec D (arcM wb * 2 ^ 200) = a2tR D wb from rfl] at h
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have e3 : (Y1 : ℝ) / ((arcM wb * 2 ^ 209 : ℕ) : ℝ) * 2 ^ 254 = (Y1 : ℝ) * 2 ^ 45 / arcM wb := by
    push_cast; field_simp; ring
  have e4 : (Y1 : ℝ) / ((arcM wb * 2 ^ 209 : ℕ) : ℝ) = (Y1 : ℝ) / (arcM wb * 2 ^ 209) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [e3, e4] at h
  exact h

/-- `δ = ⌊ρ·R/2^276⌋` within `1 + 2^-12` of `ρ·2^32/Mb`. -/
theorem t_del (wa wb : ℕ) :
    |(a2tDel D wa wb : ℝ) - (a2tRho D wa wb : ℝ) * 2 ^ 32 / arcM wb| ≤ 1 + 1 / 2 ^ 12 := by
  obtain ⟨-, hrho⟩ := t_rho hD wa wb
  have h := rec_mul hD wb (a2tRho D wa wb)
  have hMb := arcM_ge wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  set ρ := a2tRho D wa wb with hρ
  set u := ρ * a2tR D wb / 2 ^ 263 with hu
  have hρr : (ρ : ℝ) ≤ 51 * arcM wb := by exact_mod_cast hrho
  have hs : (ρ : ℝ) / (arcM wb * 2 ^ 209) * 9 ≤ 1 / 2 ^ 20 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hρr, hMb0]
  have hd : ρ * a2tR D wb / 2 ^ (32 * 8 + 20) = u / 2 ^ 13 := by
    rw [hu, Nat.div_div_eq_div_mul, ← pow_add]
  have l1 := nd_le2 u 13
  have l2 := nd_gt2 u 13
  set t := (ρ : ℝ) * 2 ^ 32 / arcM wb with ht
  have et : (ρ : ℝ) * 2 ^ 45 / arcM wb = t * 2 ^ 13 := by rw [ht]; ring
  rw [et] at h
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have ht0 : t ≤ 51 * 2 ^ 32 := by
    rw [ht, div_le_iff₀ hMb0]; nlinarith only [hρr]
  have hδ : ((u / 2 ^ 13 : ℕ) : ℝ) < 2 ^ (32 * 2) := by
    nlinarith only [l1, h4, hs, ht0]
  have hδ' : u / 2 ^ 13 < 2 ^ (32 * 2) := by exact_mod_cast hδ
  have hdel : a2tDel D wa wb = u / 2 ^ 13 := by
    unfold a2tDel; rw [← hρ, hd, Nat.mod_eq_of_lt hδ']
  rw [hdel, abs_le]
  constructor <;> nlinarith only [l1, l2, h3, h4, hs]

omit hD in
private theorem q_core {Ma Mb r ρ δ : ℕ} (hMb : 0 < Mb) (h32 : 32 ≤ r)
    (hrho : ρ + r * Mb = Ma * 2 ^ 254 + 32 * Mb) (hd : |(δ : ℝ) - (ρ : ℝ) * 2 ^ 32 / Mb| ≤ 1 + 1 / 2 ^ 12) :
    |(((r - 32) * 2 ^ 32 + δ : ℕ) : ℝ) - (Ma : ℝ) / Mb * 2 ^ 286| ≤ 1 + 1 / 2 ^ 12 := by
  have hMb0 : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have hrr : (ρ : ℝ) = Ma * 2 ^ 254 + 32 * Mb - r * Mb := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hrho
    push_cast at this; linarith only [this]
  have e : (ρ : ℝ) * 2 ^ 32 / Mb = (Ma : ℝ) / Mb * 2 ^ 286 + (32 - r) * 2 ^ 32 := by
    rw [hrr]; field_simp; ring
  rw [e] at hd
  push_cast [Nat.cast_sub h32]
  convert hd using 2; ring

/-- `q` within `1 + 2^-12` of `P·2^286`. -/
theorem t_q (wa wb : ℕ) :
    32 ≤ a2tr D wa wb ∧
      |(a2tq D wa wb : ℝ) - (arcM wa : ℝ) / arcM wb * 2 ^ 286| ≤ 1 + 1 / 2 ^ 12 := by
  obtain ⟨-, hr⟩ := t_r hD wa wb
  obtain ⟨hrho, -⟩ := t_rho hD wa wb
  have hd := t_del hD wa wb
  have hMa : (2 : ℝ) ^ 52 ≤ arcM wa := by exact_mod_cast arcM_ge wa
  have hMa2 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wa
  have hMb : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast arcM_ge wb
  have hMb2 : (arcM wb : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have hP : (1 : ℝ) / 2 ≤ (arcM wa : ℝ) / arcM wb := by
    rw [le_div_iff₀ hMb0]; linarith only [hMa, hMb2]
  have h32 : 32 ≤ a2tr D wa wb := by
    have := (abs_le.1 hr).1
    have : (32 : ℝ) ≤ a2tr D wa wb := by nlinarith only [this, hP]
    exact_mod_cast this
  exact ⟨h32, q_core (by have := arcM_ge wb; omega) h32 hrho hd⟩

end

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

omit hD in
private theorem m0_core {q I J P m : ℝ} (hq : |q - P * 2 ^ 286| ≤ 2) (hI0 : 0 ≤ I) (hI2 : I ≤ 2 ^ 256)
    (hIJ : I ≤ J) (hJI : J < I + 1) (hP0 : 0 ≤ P) (hP2 : P ≤ 2) (hJ2 : J ≤ 2 ^ 256)
    (l1 : m * 2 ^ 283 ≤ q * I) (l2 : q * I < m * 2 ^ 283 + 2 ^ 283) :
    |m - P * 8 * J| ≤ 17 + 1 / 100 ∧ m < 2 ^ (32 * 9) := by
  set E := q - P * 2 ^ 286 with hE
  have t1 : |E * I / 2 ^ 283| ≤ 1 / 2 ^ 20 := by
    rw [abs_div, abs_mul, abs_of_nonneg hI0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 283),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul hq hI2 hI0 (by norm_num)
    nlinarith only [this]
  have t2 : |P * 8 * (I - J)| ≤ 16 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P * 8)]
    have : |I - J| ≤ 1 := abs_le.2 ⟨by linarith only [hJI], by linarith only [hIJ]⟩
    nlinarith only [this, hP2, hP0, abs_nonneg (I - J)]
  have e : q * I / 2 ^ 283 - P * 8 * J = E * I / 2 ^ 283 + P * 8 * (I - J) := by
    rw [hE]; ring
  have hm := (abs_add_le (E * I / 2 ^ 283) (P * 8 * (I - J))).trans (add_le_add t1 t2)
  rw [← e] at hm
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  have hf1 : m ≤ q * I / 2 ^ 283 := by rw [le_div_iff₀ (by positivity)]; exact l1
  have hf2 : q * I / 2 ^ 283 < m + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith only [l2]
  have hPJ : P * 8 * J ≤ 2 ^ 260 := by nlinarith only [hP0, hP2, hJ2, hIJ, hI0]
  refine ⟨abs_le.2 ⟨by linarith only [h1, hf1, hf2], by linarith only [h2, hf1, hf2]⟩, ?_⟩
  norm_num
  linarith only [h2, hf1, hPJ]

/-- `M0 = ⌊q·IP/2^283⌋` within `17.01` of `(P/π)·2^260`. -/
theorem t_M0 (wa wb : ℕ) :
    |(a2tM0 D wa wb : ℝ) - (arcM wa : ℝ) / arcM wb / Real.pi * 2 ^ 260| ≤ 17 + 1 / 100 := by
  obtain ⟨-, hq⟩ := t_q hD wa wb
  obtain ⟨p1, p2⟩ := a2pIP_pi
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hMa : (2 : ℝ) ^ 52 ≤ arcM wa := by exact_mod_cast arcM_ge wa
  have hMa2 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wa
  have hMb : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast arcM_ge wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have hP2 : (arcM wa : ℝ) / arcM wb ≤ 2 := by rw [div_le_iff₀ hMb0]; linarith only [hMa2, hMb]
  have hP0 : 0 ≤ (arcM wa : ℝ) / arcM wb := by positivity
  have hI0 : 0 ≤ (a2pIP : ℝ) := Nat.cast_nonneg _
  have hI2 : (a2pIP : ℝ) ≤ 2 ^ 256 := by exact_mod_cast a2pIP_lt.le
  have hIJ : (a2pIP : ℝ) ≤ 2 ^ 257 / Real.pi := by rw [le_div_iff₀ hpi]; exact p1
  have hJI : 2 ^ 257 / Real.pi < (a2pIP : ℝ) + 1 := by rw [div_lt_iff₀ hpi]; exact p2
  have hJ2 : (2 : ℝ) ^ 257 / Real.pi ≤ 2 ^ 256 := by rw [div_le_iff₀ hpi]; nlinarith only [hpi3]
  have eX : (arcM wa : ℝ) / arcM wb / Real.pi * 2 ^ 260 = (arcM wa : ℝ) / arcM wb * 8 * (2 ^ 257 / Real.pi) := by
    ring
  rw [eX]
  have l1 := nd_le2 (a2tq D wa wb * a2pIP) 283
  have l2 := nd_gt2 (a2tq D wa wb * a2pIP) 283
  rw [Nat.cast_mul] at l1 l2
  obtain ⟨hm, hlt⟩ := m0_core (hq.trans (by norm_num)) hI0 hI2 hIJ hJI hP0 hP2 hJ2 l1 l2
  have hmlt' : a2tq D wa wb * a2pIP / 2 ^ 283 < 2 ^ (32 * 9) := by exact_mod_cast hlt
  have hM0 : a2tM0 D wa wb = a2tq D wa wb * a2pIP / 2 ^ 283 := by
    unfold a2tM0; rw [Nat.mod_eq_of_lt (by norm_num at hmlt' ⊢; exact hmlt')]
  rw [hM0]; exact hm

end

/-! ## `Z`, `G` -/

/-- The square of `r` at the scale `K`: within `2^-90` of `P²·2^256/K`. -/
private theorem sq_core {r P K : ℝ} (hP0 : 0 ≤ P) (hP2 : P ≤ 2) (hr : |r - P * 2 ^ 254| ≤ 19)
    (hK : 2 ^ 110 ≤ K) : |r ^ 2 / (2 ^ 252 * K) - P ^ 2 * 2 ^ 256 / K| ≤ 1 / 2 ^ 90 := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  set e := r - P * 2 ^ 254 with he
  have hre : r = P * 2 ^ 254 + e := by rw [he]; ring
  have eq : r ^ 2 / (2 ^ 252 * K) - P ^ 2 * 2 ^ 256 / K = (2 * P * 2 ^ 254 + e) * e / (2 ^ 252 * K) := by
    rw [hre]; field_simp; ring
  rw [eq, abs_div, abs_of_pos (mul_pos (by norm_num) hK0),
    div_le_div_iff₀ (mul_pos (by norm_num) hK0) (by norm_num), abs_mul]
  have he19 : |e| ≤ 19 := hr
  have h1 : |2 * P * 2 ^ 254 + e| ≤ 2 ^ 257 := by
    have := abs_add_le (2 * P * 2 ^ 254) e
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * P * 2 ^ 254)] at this
    nlinarith only [this, he19, hP2]
  have h2 := mul_le_mul h1 he19 (abs_nonneg _) (by positivity)
  nlinarith only [h2, hK]

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- `Z` within `1.01` of `Q²·2^256`, for `d ≥ 55`. -/
theorem t_Z (wa wb s : ℕ) (hd : 55 ≤ a2tD wa wb s) :
    |(a2tZ D wa wb s : ℝ) - ((arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s) ^ 2 * 2 ^ 256| ≤ 1 + 1 / 100 ∧
      (a2tZ D wa wb s : ℝ) ≤ 2 ^ 149 := by
  obtain ⟨hr0, hr⟩ := t_r hD wa wb
  have hMa2 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wa
  have hMb : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast arcM_ge wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have hP2 : (arcM wa : ℝ) / arcM wb ≤ 2 := by rw [div_le_iff₀ hMb0]; linarith only [hMa2, hMb]
  have hP0 : 0 ≤ (arcM wa : ℝ) / arcM wb := by positivity
  set P := (arcM wa : ℝ) / arcM wb with hPd
  set d := a2tD wa wb s with hdd
  set dd := (if d < 130 then d else 130) with hddd
  have hdd1 : 55 ≤ dd := by rw [hddd]; split_ifs <;> omega
  have hdd2 : dd ≤ 130 := by rw [hddd]; split_ifs <;> omega
  have hS : a2tS wa wb s = 264 - dd * 2 := rfl
  have hSl : a2tS wa wb s < 32 * 5 := by rw [hS]; omega
  have hSe : a2tS wa wb s + (252 + 2 * dd) = 516 := by rw [hS]; omega
  set S := a2tS wa wb s
  have hpw : 2 ^ S % 2 ^ (32 * 5) = 2 ^ S := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hSl)
  set rv := a2tr D wa wb
  set z0 := rv * rv * 2 ^ S / 2 ^ (32 * 16 + 4) with hz0
  have l1 := nd_le2 (rv * rv * 2 ^ S) (32 * 16 + 4)
  have l2 := nd_gt2 (rv * rv * 2 ^ S) (32 * 16 + 4)
  rw [← hz0] at l1 l2
  set K : ℝ := 2 ^ (2 * dd) with hK
  have hK110 : (2 : ℝ) ^ 110 ≤ K := pow_le_pow_right₀ (by norm_num) (by omega)
  have eS : ((rv * rv * 2 ^ S : ℕ) : ℝ) = (rv : ℝ) ^ 2 / (2 ^ 252 * K) * 2 ^ (32 * 16 + 4) := by
    have : (2 : ℝ) ^ S * (2 ^ 252 * K) = 2 ^ (32 * 16 + 4) := by
      rw [hK, ← pow_add, ← pow_add, show S + (252 + 2 * dd) = 32 * 16 + 4 by omega]
    rw [← this]; push_cast; field_simp
  rw [eS] at l1 l2
  set w := (rv : ℝ) ^ 2 / (2 ^ 252 * K) with hw
  have hw1 : (z0 : ℝ) ≤ w := le_of_mul_le_mul_right l1 (by positivity)
  have hw2 : w < z0 + 1 := by
    have : w * 2 ^ (32 * 16 + 4) < (z0 + 1) * 2 ^ (32 * 16 + 4) := by linarith only [l2]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hsq := sq_core hP0 hP2 hr hK110
  rw [← hw] at hsq
  have hPK : P ^ 2 * 2 ^ 256 / K ≤ 2 ^ 148 := by
    rw [div_le_iff₀ (by positivity)]
    have : P ^ 2 ≤ 4 := by nlinarith only [hP0, hP2]
    nlinarith only [this, hK110]
  have hz160 : z0 < 2 ^ (32 * 5) := by
    have : (z0 : ℝ) < 2 ^ (32 * 5) := by
      obtain ⟨-, h⟩ := abs_le.1 hsq
      calc (z0 : ℝ) ≤ w := hw1
        _ ≤ P ^ 2 * 2 ^ 256 / K + 1 / 2 ^ 90 := by linarith only [h]
        _ ≤ 2 ^ 148 + 1 / 2 ^ 90 := by linarith only [hPK]
        _ < 2 ^ (32 * 5) := by norm_num
    exact_mod_cast this
  have hZ : a2tZ D wa wb s = z0 := by
    show rv * rv * (2 ^ S % 2 ^ (32 * 5)) / 2 ^ (32 * 16 + 4) % 2 ^ (32 * 5) = z0
    rw [hpw, Nat.mod_eq_of_lt hz160]
  rw [hZ]
  have hQ : (P / 2 ^ d) ^ 2 * 2 ^ 256 = P ^ 2 * 2 ^ 256 / 2 ^ (2 * d) := by
    rw [pow_mul']; field_simp
  rw [hQ]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsq
  refine ⟨?_, by linarith only [hw1, hs2, hPK]⟩
  by_cases hd130 : d < 130
  · have hdd : dd = d := by simp only [hddd, hd130, ↓reduceIte]
    rw [← hdd, ← hK]
    rw [abs_le]; constructor <;> linarith only [hs1, hs2, hw1, hw2]
  · have hdd : dd = 130 := by simp only [hddd, hd130, ↓reduceIte]
    have hK260 : K = 2 ^ 260 := by rw [hK, hdd]
    have hP4 : P ^ 2 ≤ 4 := by nlinarith only [hP0, hP2]
    have h4 : P ^ 2 * 2 ^ 256 / K ≤ 1 / 4 := by
      rw [hK260, div_le_iff₀ (by positivity)]; nlinarith only [hP4]
    have h5 : P ^ 2 * 2 ^ 256 / 2 ^ (2 * d) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 260 ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith only [hP4, this]
    have h6 : 0 ≤ P ^ 2 * 2 ^ 256 / 2 ^ (2 * d) := by positivity
    have hz0 : (0 : ℝ) ≤ z0 := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith only [hs1, hs2, hw1, h4, h5, h6, hz0]

end

/-- `Y - Y2`, truncated at `0`, within `2.4` of `V/3 - V²/(5·2^256)`. -/
private theorem g_core {Z V Y Y2 G : ℝ} (hZV : |Z - V| ≤ 1 + 1 / 100) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 2 ^ 149)
    (hV0 : 0 ≤ V) (hV : V ≤ 2 ^ 149) (hY1 : Z / 3 - Z / 2 ^ 256 - 1 < Y) (hY2 : Y ≤ Z / 3)
    (hW1 : Z ^ 2 / (5 * 2 ^ 256) - Z ^ 2 / 2 ^ 512 - 1 < Y2) (hW2 : Y2 ≤ Z ^ 2 / (5 * 2 ^ 256))
    (hG : (0 ≤ Y - Y2 ∧ G = Y - Y2) ∨ (Y - Y2 < 0 ∧ G = 0)) :
    |G - (V / 3 - V ^ 2 / (5 * 2 ^ 256))| ≤ 12 / 5 := by
  have hz1 : Z / 2 ^ 256 ≤ 1 / 2 ^ 100 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hZ]
  have hZ2 : Z ^ 2 ≤ 2 ^ 298 := by nlinarith only [hZ0, hZ]
  have hz2 : Z ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hZ2]
  have hzv : |Z ^ 2 - V ^ 2| ≤ (1 + 1 / 100) * 2 ^ 150 := by
    rw [show Z ^ 2 - V ^ 2 = (Z - V) * (Z + V) by ring, abs_mul,
      abs_of_nonneg (by linarith only [hZ0, hV0] : 0 ≤ Z + V)]
    exact mul_le_mul hZV (by linarith only [hZ, hV]) (by linarith only [hZ0, hV0]) (by norm_num)
  have hzv' : |(Z ^ 2 - V ^ 2) / (5 * 2 ^ 256)| ≤ 1 / 2 ^ 100 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * 2 ^ 256), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hzv]
  obtain ⟨hzv1, hzv2⟩ := abs_le.1 hzv'
  obtain ⟨hZV1, hZV2⟩ := abs_le.1 hZV
  have hV2 : V ^ 2 / (5 * 2 ^ 256) ≤ V / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hV0, hV]
  have e : Y - Y2 - (V / 3 - V ^ 2 / (5 * 2 ^ 256)) = (Y - Z / 3) + (Z - V) / 3 -
      (Y2 - Z ^ 2 / (5 * 2 ^ 256)) - (Z ^ 2 - V ^ 2) / (5 * 2 ^ 256) := by ring
  have hd1 : |Y - Y2 - (V / 3 - V ^ 2 / (5 * 2 ^ 256))| ≤ 12 / 5 := by
    rw [e, abs_le]; constructor <;> linarith only [hY1, hY2, hW1, hW2, hz1, hz2, hzv1, hzv2, hZV1, hZV2]
  rcases hG with ⟨-, rfl⟩ | ⟨hn, rfl⟩
  · exact hd1
  · have := (abs_le.1 hd1).1
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith only [hV2])]
    linarith only [this, hn]

/-- `M0 - ⌊M0·G/2^256⌋` within `44` of `X0·(1 - g/2^256)`. -/
theorem m_core {M0 X0 G g MG : ℝ} (hM0 : |M0 - X0| ≤ 17 + 1 / 100) (hX0 : 0 ≤ X0)
    (hX : X0 ≤ 2 ^ 261 / 3) (hG0 : 0 ≤ G) (hG : |G - g| ≤ 12 / 5) (hGb : G ≤ 2 ^ 149)
    (hMG1 : MG ≤ M0 * G / 2 ^ 256) (hMG2 : M0 * G / 2 ^ 256 < MG + 1) :
    |(M0 - MG) - X0 * (1 - g / 2 ^ 256)| ≤ 44 := by
  have e : (M0 - MG) - X0 * (1 - g / 2 ^ 256) = (M0 - X0) - (MG - M0 * G / 2 ^ 256) -
      ((M0 - X0) * G / 2 ^ 256 + X0 * (G - g) / 2 ^ 256) := by ring
  have t1 : |(M0 - X0) * G / 2 ^ 256| ≤ 1 / 2 ^ 100 := by
    rw [abs_div, abs_mul, abs_of_nonneg hG0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul hM0 hGb hG0 (by norm_num)
    nlinarith only [this]
  have t2 : |X0 * (G - g) / 2 ^ 256| ≤ 128 / 5 := by
    rw [abs_div, abs_mul, abs_of_nonneg hX0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256),
      div_le_iff₀ (by positivity)]
    have := mul_le_mul hX hG (abs_nonneg _) (by positivity)
    nlinarith only [this]
  obtain ⟨a1, a2⟩ := abs_le.1 hM0
  obtain ⟨b1, b2⟩ := abs_le.1 t1
  obtain ⟨c1, c2⟩ := abs_le.1 t2
  rw [e, abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, hMG1, hMG2]

section
variable {D : A2AccData} (hD : A2AccInst D)
include hD

/-- `G` within `2.4` of `(Q²/3 - Q⁴/5)·2^256`. -/
theorem t_G (wa wb s : ℕ) (hd : 55 ≤ a2tD wa wb s) :
    |(a2tG D wa wb s : ℝ) - (((arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s) ^ 2 / 3 -
        ((arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s) ^ 4 / 5) * 2 ^ 256| ≤ 12 / 5 ∧
      (a2tG D wa wb s : ℝ) ≤ 2 ^ 149 := by
  obtain ⟨hZV, hZb⟩ := t_Z hD wa wb s hd
  set Q := (arcM wa : ℝ) / arcM wb / 2 ^ a2tD wa wb s with hQ
  set Z := a2tZ D wa wb s with hZd
  have hMa2 : (arcM wa : ℝ) < 2 ^ 53 := by exact_mod_cast arcM_lt wa
  have hMb : (2 : ℝ) ^ 52 ≤ arcM wb := by exact_mod_cast arcM_ge wb
  have hMb0 : (0 : ℝ) < arcM wb := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : Q ≤ 1 / 2 ^ 54 := by
    rw [hQ, div_le_iff₀ (by positivity), div_le_iff₀ hMb0]
    have : (2 : ℝ) ^ 55 ≤ 2 ^ a2tD wa wb s := pow_le_pow_right₀ (by norm_num) hd
    nlinarith only [this, hMa2, hMb]
  set V := Q ^ 2 * 2 ^ 256 with hV
  have hV0 : 0 ≤ V := by positivity
  have hVb : V ≤ 2 ^ 149 := by
    have : Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ hQ0 hQ1 2
    rw [hV]; nlinarith only [this]
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  -- `Y` and `Y2`
  have hT3 : (3 * a2tT3 : ℝ) ≤ 2 ^ 256 ∧ (2 : ℝ) ^ 256 < 3 * a2tT3 + 3 := by
    unfold a2tT3; constructor <;> norm_num
  have hT5 : (5 * a2tT5 : ℝ) ≤ 2 ^ 256 ∧ (2 : ℝ) ^ 256 < 5 * a2tT5 + 5 := by
    unfold a2tT5; constructor <;> norm_num
  set y := Z * a2tT3 / 2 ^ 256 with hy
  set y2 := Z * Z * a2tT5 / 2 ^ 512 with hy2
  have ly1 := nd_le2 (Z * a2tT3) 256
  have ly2 := nd_gt2 (Z * a2tT3) 256
  have lw1 := nd_le2 (Z * Z * a2tT5) 512
  have lw2 := nd_gt2 (Z * Z * a2tT5) 512
  rw [← hy] at ly1 ly2
  rw [← hy2] at lw1 lw2
  push_cast at ly1 ly2 lw1 lw2
  have hYa : (y : ℝ) ≤ (Z : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [ly1, hT3.1, hZ0]
  have hYb : (Z : ℝ) / 3 - Z / 2 ^ 256 - 1 < y := by
    have h2 : (Z : ℝ) * a2tT3 < (y + 1) * 2 ^ 256 := by linarith only [ly2]
    have h3 : (Z : ℝ) * (2 ^ 256 - 3) ≤ 3 * (Z * a2tT3) := by nlinarith only [hT3.2, hZ0]
    have e : (Z : ℝ) / 3 - Z / 2 ^ 256 - 1 = ((Z : ℝ) * (2 ^ 256 - 3) / 3 - 2 ^ 256) / 2 ^ 256 := by ring
    rw [e, div_lt_iff₀ (by positivity)]
    linarith only [h3, h2]
  have hWa : (y2 : ℝ) ≤ (Z : ℝ) ^ 2 / (5 * 2 ^ 256) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [lw1, hT5.1, mul_nonneg hZ0 hZ0]
  have hWb : (Z : ℝ) ^ 2 / (5 * 2 ^ 256) - Z ^ 2 / 2 ^ 512 - 1 < y2 := by
    have h2 : (Z : ℝ) * Z * a2tT5 < (y2 + 1) * 2 ^ 512 := by linarith only [lw2]
    have h3 : (Z : ℝ) * Z * (2 ^ 256 - 5) ≤ 5 * (Z * Z * a2tT5) := by
      nlinarith only [hT5.2, mul_nonneg hZ0 hZ0]
    have e : (Z : ℝ) ^ 2 / (5 * 2 ^ 256) - Z ^ 2 / 2 ^ 512 - 1 =
        ((Z : ℝ) * Z * (2 ^ 256 - 5) / 5 - 2 ^ 512) / 2 ^ 512 := by ring
    rw [e, div_lt_iff₀ (by positivity)]
    linarith only [h3, h2]
  have hy160 : y < 2 ^ (32 * 5) := by
    have : (y : ℝ) < 2 ^ (32 * 5) := by
      calc (y : ℝ) ≤ Z / 3 := hYa
        _ < 2 ^ (32 * 5) := by
          linarith only [hZb, show (2 : ℝ) ^ 149 / 3 < 2 ^ (32 * 5) by norm_num]
    exact_mod_cast this
  have hy2160 : y2 < 2 ^ (32 * 5) := by
    have : (y2 : ℝ) < 2 ^ (32 * 5) := by
      have hZ2 : (Z : ℝ) ^ 2 ≤ 2 ^ 298 := by nlinarith only [hZ0, hZb]
      calc (y2 : ℝ) ≤ Z ^ 2 / (5 * 2 ^ 256) := hWa
        _ < 2 ^ (32 * 5) := by rw [div_lt_iff₀ (by positivity)]; norm_num at hZ2 ⊢; linarith only [hZ2]
    exact_mod_cast this
  have hG : a2tG D wa wb s = y - y2 := by
    show Z * a2tT3 / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 5) - Z * Z * a2tT5 / 2 ^ (32 * 16 + 0) % 2 ^ (32 * 5) = _
    rw [show (32 * 8 + 0 : ℕ) = 256 from rfl, show (32 * 16 + 0 : ℕ) = 512 from rfl,
      Nat.mod_eq_of_lt hy160, Nat.mod_eq_of_lt hy2160]
  have hGr : (0 ≤ (y : ℝ) - y2 ∧ ((a2tG D wa wb s : ℕ) : ℝ) = y - y2) ∨
      ((y : ℝ) - y2 < 0 ∧ ((a2tG D wa wb s : ℕ) : ℝ) = 0) := by
    rw [hG]
    by_cases h : y2 ≤ y
    · left
      have : (y2 : ℝ) ≤ y := by exact_mod_cast h
      exact ⟨by linarith only [this], Nat.cast_sub h⟩
    · right
      have : (y : ℝ) < y2 := by exact_mod_cast (not_le.1 h)
      exact ⟨by linarith only [this], by rw [Nat.sub_eq_zero_of_le (not_le.1 h).le, Nat.cast_zero]⟩
  have hZV' : |(Z : ℝ) - V| ≤ 1 + 1 / 100 := hZV
  have key := g_core hZV' hZ0 (by linarith only [hZb]) hV0 hVb hYb hYa hWb hWa hGr
  have eV : (Q ^ 2 / 3 - Q ^ 4 / 5) * 2 ^ 256 = V / 3 - V ^ 2 / (5 * 2 ^ 256) := by rw [hV]; ring
  rw [eV]
  refine ⟨key, ?_⟩
  rcases hGr with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · linarith only [hYa, hZb, show (0 : ℝ) ≤ y2 from Nat.cast_nonneg _]
  · norm_num

end

end Mathri.Atanpi
