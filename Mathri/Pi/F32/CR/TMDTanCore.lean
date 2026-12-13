/-
The binary32 `tan(πr)`, `r ∈ (0, 1/2)`, decides its input (`goodTan`), outside the hard inputs of
`Mathri.Pi.F32.CR.TanCert.hardR`.

* `2^-26 ≤ r < 1/4`: a lane of `T k`.
* `1/4 < r < 1/2`, `r = 1/2 - m·2^-25`: a lane of `P k`, or the cell `m < 64`; the lanes hold
  `tan(πr)/2^e0`, and rounding commutes with `2^e0`.
* `r = 1/4`: `tan(πr) = 1`.
* `r < 2^-26`: `tan(πr)` normal, through `L` (`tgood_scaled`); within `b` of `2^-126`, both ends
  round to `2^-126`; subnormal, through `D j` (`tgood_sub`).
-/
module

public import Mathri.Pi.F32.CR.TanCert
public import Mathri.Pi.F32.CR.TMDTanLanes
public import Mathri.Pi.F32.CR.TMDTanNear
public import Mathri.Pi.F32.CR.TMDPi

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD Mathri.LaneGeo FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The bound of the axiom for `tan`, as a function of `tan` and `cos`. -/
theorem pifB_tan (A : ℝ) : pifB .tan A = 1 / 2 ^ 48 * |tan (π * A)| +
    2 * (1 / 2 ^ 190 * (1 + |tan (π * A)|) / |cos (π * A)|) := rfl

/-- `b ≤ 4097·2^-60·T` and `b ≤ T/2^30`, for `2^-26 ≤ T ≤ 2^25` and `cos ≥ 2^-25`. -/
private theorem pifB_le {A : ℝ} (hc : 1 / 2 ^ 25 ≤ cos (π * A)) (hT : 1 / 2 ^ 26 ≤ tan (π * A))
    (hTu : tan (π * A) ≤ 2 ^ 25) :
    0 ≤ pifB .tan A ∧ pifB .tan A ≤ 4097 / 2 ^ 60 * tan (π * A) ∧
      pifB .tan A ≤ tan (π * A) / 2 ^ 30 := by
  rw [pifB_tan]
  set T := tan (π * A)
  set c := cos (π * A)
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  rw [abs_of_pos hT0, abs_of_pos hc0]
  have hq : (1 + T) / c ≤ 2 ^ 51 := by
    rw [div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2 ^ 51)
    norm_num at this ⊢; linarith only [this, hTu]
  have e : 2 * (1 / 2 ^ 190 * (1 + T) / c) = 1 / 2 ^ 189 * ((1 + T) / c) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 189)
  have h0 : 0 ≤ 1 / 2 ^ 189 * ((1 + T) / c) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · norm_num at h1 ⊢; nlinarith only [h1, hT]
  · norm_num at h1 ⊢; nlinarith only [h1, hT]

/-- `V ± b` round alike if `(V ± b)/2^e0` do, `V ≥ 1`, `e0 ≤ 30`. -/
private theorem good_unscale {V b : ℝ} {e0 : ℕ} (he : e0 ≤ 30) (hV : 1 ≤ V) (hb0 : 0 ≤ b)
    (hb : b ≤ V / 2)
    (h : Model.roundAt fmt (V / 2 ^ e0 - b / 2 ^ e0) = Model.roundAt fmt (V / 2 ^ e0 + b / 2 ^ e0)) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hp : (0 : ℝ) < 2 ^ e0 := by positivity
  have hp1 : (2 : ℝ) ^ e0 ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) he
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
  have key : ∀ z : ℝ, 1 / 2 ≤ z → Model.roundAt fmt (z / 2 ^ e0 * 2 ^ (e0 : ℤ)) =
      Model.roundAt fmt (z / 2 ^ e0) * 2 ^ (e0 : ℤ) := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
    refine roundAt_mul_two_zpow _ ?_ ?_
    · rw [e126, abs_of_pos (div_pos hz0 hp), div_le_div_iff₀ (by positivity) hp]
      nlinarith only [hz, hp1]
    · rw [e126, zpow_natCast, div_mul_cancel₀ _ hp.ne', abs_of_pos hz0]
      linarith only [hz]
  have e1 : (V - b) / 2 ^ e0 * 2 ^ (e0 : ℤ) = V - b := by rw [zpow_natCast]; field_simp
  have e2 : (V + b) / 2 ^ e0 * 2 ^ (e0 : ℤ) = V + b := by rw [zpow_natCast]; field_simp
  rw [← e1, ← e2, key _ (by linarith only [hV, hb]), key _ (by linarith only [hV, hb0]), sub_div,
    add_div, h]

/-- The binade `[2^-k, 2^(1-k))` of `r ∈ [2^-26, 1/4)`. -/
private theorem binade_k {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 26 ≤ r) (h2 : r < 1 / 4) :
    ∃ k M : ℕ, 3 ≤ k ∧ k ≤ 26 ∧ r = M / 2 ^ (k + 23) ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  have hEl : -26 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  have hEh : E ≤ -3 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-2 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  refine ⟨(-E).toNat, M, by omega, by omega, ?_, hM1, hM2⟩
  rw [hM, show E - 23 = -(((-E).toNat + 23 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

/-- A hard lane of a region is a hard input. -/
private theorem not_hard {R : RegionTn} {s n0 cnt e0 E K : ℕ} {lin pt : Bool}
    (h : TanOK TanCert.hardR R s n0 cnt e0 E K lin pt) {r : ℝ} (J : ℕ)
    (hr : r = ((n0 + J : ℕ) : ℝ) / 2 ^ s) (hnh : ∀ p ∈ TanCert.hardR, r ≠ p.1 / 2 ^ p.2) :
    J ∉ R.hard := by
  intro hJ
  have := List.all_eq_true.1 h.hard J hJ
  rw [List.contains_iff_mem] at this
  exact hnh _ this (by rw [hr])

/-- **`tan(πr)`, `2^-26 ≤ r < 1/4`**, through a lane of `T k`. -/
theorem goodTan_T {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 26 ≤ r) (h2 : r < 1 / 4)
    (hnh : ∀ p ∈ TanCert.hardR, r ≠ p.1 / 2 ^ p.2) : GoodP .tan r := by
  have hpb := pi_bounds
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨k, M, hk1, hk2, hrM, hM1, hM2⟩ := binade_k hg h1 h2
  have h := TanCert.T_ok k hk1 hk2
  set J := M - 2 ^ 23
  have hMJ : 2 ^ 23 + J = M := by omega
  have hrJ : r = ((2 ^ 23 + J : ℕ) : ℝ) / 2 ^ (k + 23) := by rw [hMJ, hrM]
  -- the bounds of `tan(πr)` and `cos(πr)`
  have hy0 : 0 < π * r := mul_pos pi_pos hr
  have hy1 : π * r < π / 4 := by nlinarith only [h2, pi_pos]
  have hT1 : π * r ≤ tan (π * r) := (lt_tan hy0 (by linarith only [hy1, pi_pos])).le
  have hT2 : tan (π * r) ≤ 1 := by
    rw [← tan_pi_div_four]
    exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith only [hy0, pi_pos]) (by linarith only [pi_pos])
      hy1).le
  have hc : 1 / 2 ^ 25 ≤ cos (π * r) := by
    have := one_sub_sq_div_two_le_cos (x := π * r)
    have : π * r ≤ 0.79 := by linarith only [hy1, hpb.2]
    nlinarith only [this, ‹1 - (π * r) ^ 2 / 2 ≤ cos (π * r)›, hy0]
  obtain ⟨b0, b1, b2⟩ := pifB_le hc (by nlinarith only [hT1, h1, hpb.1]) (by linarith only [hT2])
  have hv : tanV false 0 (k + 23) (2 ^ 23 + J) = tan (π * r) := by
    unfold tanV fTn; rw [hrJ]; simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, div_one]
  have := h.good (J := J) (by omega) (not_hard h J hrJ hnh) b0 (by rw [hv]; exact b1)
    (by rw [hv]; exact b2)
  rw [hv] at this
  exact this

/-- `tan(πr)` and `cos(πr)` near the pole, `r = 1/2 - m·2^-25`. -/
private theorem pole_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 23) :
    let r : ℝ := ((2 ^ 24 - m : ℕ) : ℝ) / 2 ^ 25
    1 / 2 ^ 25 ≤ cos (π * r) ∧ 1 ≤ tan (π * r) ∧ tan (π * r) ≤ 2 ^ 25 := by
  intro r
  have hm : ((2 ^ 24 - m : ℕ) : ℝ) = 2 ^ 24 - m := by rw [Nat.cast_sub (by omega)]; norm_num
  set y := π * (m / 2 ^ 25)
  have hry : π * r = π / 2 - y := by simp only [r, y, hm]; ring
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2' : (m : ℝ) < 2 ^ 23 := by exact_mod_cast hm2
  have hy0 : 0 < y := by positivity
  have hy1 : y < π / 4 := by
    simp only [y]
    rw [lt_div_iff₀ (by norm_num), mul_assoc, mul_lt_iff_lt_one_right pi_pos, div_mul_eq_mul_div,
      div_lt_one (by norm_num)]
    linarith only [hm2']
  have hs := mul_le_sin hy0.le (by linarith only [hy1, pi_pos])
  have hsy : 2 / π * y = 2 * (m / 2 ^ 25) := by simp only [y]; field_simp
  rw [hsy] at hs
  have hs1 : 1 / 2 ^ 24 ≤ sin y := by
    have : (2 : ℝ) * (1 / 2 ^ 25) ≤ 2 * (m / 2 ^ 25) := by gcongr
    norm_num at this ⊢; linarith only [this, hs]
  have hsp : 0 < sin y := lt_of_lt_of_le (by norm_num) hs1
  rw [hry, cos_pi_div_two_sub, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  have hcy : sin y ≤ cos y := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith only [pi_pos, hy0]) (by linarith only [hy1])
  refine ⟨by linarith only [hs1], by rw [le_div_iff₀ hsp]; linarith only [hcy], ?_⟩
  rw [div_le_iff₀ hsp]
  have := cos_le_one y
  nlinarith only [this, hs1]

/-- **`tan(πr)`, `1/4 < r < 1/2`**, through a lane of `P k` or a cell. -/
theorem goodTan_P {r : ℝ} (hg : OnGrid r) (h1 : 1 / 4 < r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ TanCert.hardR, r ≠ p.1 / 2 ^ p.2) : GoodP .tan r := by
  obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 25 (by norm_num; linarith only [h1])
    (by norm_num; linarith only [h2])
  have hM1' : 2 ^ 23 < M := by
    by_contra hc
    have : M = 2 ^ 23 := by omega
    rw [hM, this] at h1; norm_num at h1
  set m := 2 ^ 24 - M with hm
  have hMm : 2 ^ 24 - m = M := by omega
  have hrm : r = ((2 ^ 24 - m : ℕ) : ℝ) / 2 ^ 25 := by rw [hMm, hM]
  obtain ⟨hc, hT1, hT2⟩ := pole_bounds (m := m) (by omega) (by omega)
  rw [← hrm] at hc hT1 hT2
  obtain ⟨b0, b1, b2⟩ := pifB_le hc (le_trans (by norm_num) hT1) hT2
  have hb2 : pifB .tan r ≤ tan (π * r) / 2 := by
    have : tan (π * r) / 2 ^ 30 ≤ tan (π * r) / 2 := by
      apply div_le_div_of_nonneg_left (by linarith only [hT1]) (by norm_num) (by norm_num)
    linarith only [b2, this]
  simp only [GoodP, pifR]
  -- the lane: `tan(πr)/2^e0`
  have scaled : ∀ {R : RegionTn} {n0 cnt e0 : ℕ}, TanOK TanCert.hardR R 25 n0 cnt e0 150 4097 false false →
      e0 ≤ 30 → ∀ J < cnt, n0 + J = M → GoodP .tan r := by
    intro R n0 cnt e0 h he J hJ hnJ
    have hrJ : r = ((n0 + J : ℕ) : ℝ) / 2 ^ 25 := by rw [hnJ, hM]
    have hv : tanV false e0 25 (n0 + J) = tan (π * r) / 2 ^ e0 := by
      unfold tanV fTn; rw [hrJ]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : (0 : ℝ) < 2 ^ e0 := by positivity
    have e1 : ((4097 : ℕ) : ℝ) / 2 ^ 60 * (tan (π * r) / 2 ^ e0) =
        4097 / 2 ^ 60 * tan (π * r) / 2 ^ e0 := by push_cast; ring
    have e2 : tan (π * r) / 2 ^ e0 / 2 ^ 30 = tan (π * r) / 2 ^ 30 / 2 ^ e0 := by ring
    have := h.good (J := J) hJ (not_hard h J hrJ hnh) (b := pifB .tan r / 2 ^ e0)
      (div_nonneg b0 hp.le) (by rw [hv, e1]; exact div_le_div_of_nonneg_right b1 hp.le)
      (by rw [hv, e2]; exact div_le_div_of_nonneg_right b2 hp.le)
    rw [hv] at this
    exact good_unscale he hT1 b0 hb2 this
  rcases lt_or_ge m 64 with hm64 | hm64
  · exact scaled (TanCert.C_ok m (by omega) (by omega)) ((TanCert.eC_le m).trans (by norm_num)) 0
      (by norm_num) (by omega)
  · -- `2^j ≤ m < 2^(j+1)`, `k = 25 - j`
    set j := Nat.log 2 m with hj
    have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hj6 : 6 ≤ j := by
      by_contra hc; push Not at hc
      have : 2 ^ (j + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hj22 : j ≤ 22 := by
      by_contra hc; push Not at hc
      have : 2 ^ 23 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
      omega
    have h := TanCert.P_ok (25 - j) (by omega) (by omega)
    rw [show 26 - (25 - j) = j + 1 by omega, show 25 - (25 - j) = j by omega] at h
    have hp : 2 ^ (j + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact scaled h (by omega) (2 ^ (j + 1) - 1 - m) (by rw [pow_succ] at hj2 ⊢; omega)
      (by omega)

/-- **`tan(π/4)`**: both ends round to `1`. -/
theorem goodTan_quarter : GoodP .tan (1 / 4) := by
  have hpb := pi_bounds
  simp only [GoodP, pifR, pifB_tan]
  rw [show π * (1 / 4) = π / 4 by ring, tan_pi_div_four, abs_one]
  have hc := one_sub_sq_div_two_le_cos (x := π / 4)
  have hc1 : 1 / 2 ≤ cos (π / 4) := by nlinarith only [hc, hpb.2, hpb.1]
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hc1)]
  have hq : (1 + 1 : ℝ) / cos (π / 4) ≤ 4 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc1)]; linarith only [hc1]
  have e : 1 / (2 : ℝ) ^ 190 * (1 + 1) / cos (π / 4) = 1 / 2 ^ 190 * ((1 + 1) / cos (π / 4)) := by
    ring
  rw [e]
  have hq0 : 0 ≤ (1 + 1 : ℝ) / cos (π / 4) := by positivity
  rw [round_one (by rw [abs_lt]; constructor <;> nlinarith only [hq, hq0]),
    round_one (by rw [abs_lt]; constructor <;> nlinarith only [hq, hq0])]

end Mathri.Pi.F32.CR
