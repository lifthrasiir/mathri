/-
The table-maker's dilemma of the binary32 `asinh` and `acosh`, from the output side: what the regions
of `Mathri.Asinh.F32.CR.Cert` say about `RN(F(y) ± 16·2^-53·F(y))`, `F = arsinh` or `arcosh`.

* `margin_lane`: if `F(y)` lies within `b` of a midpoint `μ`, `y = G(F(y))` lies within the margin
  `K·2^-60·G(μ)` of the lane `G(μ)`, `G = sinh` or `cosh`.
* `good_lanes`: so `y` is `Good` unless it is listed.
* `good_small`: `0 ≤ y ≤ 2^-13`, where `arsinh y ± b` round to `y`.
-/
module

public import Mathri.Asinh.F32.CR.TMDCell
public import Mathri.Asinh.F32.CR.Cert
public import Mathri.Log.F32.CR.TMDMid
public import Mathri.Sinh.F32.CR.TMDNear
public import Mathri.F32.HypPt

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F32.CR (hyp hyp_taylor cρ cτ arg_eq hyp_pos)

/-! ## The regions -/

/-- `A = e^μ0·2^kn/2^kp`, `μ0 = (2^24 + 1)·2^(k-37)`. -/
noncomputable def cA (k kp kn : ℕ) : ℝ := Real.exp ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) * 2 ^ kn / 2 ^ kp

/-- `B = e^-μ0·2^kn/2^kp`. -/
noncomputable def cB (k kp kn : ℕ) : ℝ :=
  Real.exp (-((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37)) * 2 ^ kn / 2 ^ kp

/-- The constants of a region enclose `A`, `B`, `ρ` and `τ`. -/
private theorem constEnc {R : RegionH} {sg : Bool} {listed : ℕ → Bool} {Km k kp kn : ℕ}
    (h : Cert.HypOK R sg listed Km k kp kn) :
    ConstEncH 96 R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi
      (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  obtain ⟨hl', hd⟩ := expNListOK_sound _ _ _ h.ds
  have hr := expOK_sound h.r
  have hs := expOK_sound h.s
  have ha := expOK_sound h.a
  have hb := expOK_sound h.b
  have e12 : ((2 ^ (k + 12) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 36 := arg_eq k 12 (by norm_num)
  have e28 : ((2 ^ (k + 28) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 20 := arg_eq k 28 (by norm_num)
  have e0 : (((2 ^ 24 + 1) * 2 ^ (k + 11) : ℕ) : ℝ) / 2 ^ 48 = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 := by
    push_cast; rw [pow_add]; field_simp; ring
  have er : Real.exp (expArg false (2 ^ (k + 28))) = cρ k ^ 2 ^ 16 := by
    have : expArg false (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (2 ^ k / 2 ^ 36) := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e28]; push_cast; ring
    rw [this, Real.exp_nat_mul, cρ]
  have es : Real.exp (expArg true (2 ^ (k + 28))) = cτ k ^ 2 ^ 16 := by
    have : expArg true (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (-(2 ^ k / 2 ^ 36)) := by
      unfold expArg; simp only [↓reduceIte]; rw [e28]; push_cast; ring
    rw [this, Real.exp_nat_mul, cτ]
  have ea : Real.exp (expArg false ((2 ^ 24 + 1) * 2 ^ (k + 11))) =
      Real.exp ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) := by
    have : expArg false ((2 ^ 24 + 1) * 2 ^ (k + 11)) = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e0]; ring
    rw [this]
  have eb : Real.exp (expArg true ((2 ^ 24 + 1) * 2 ^ (k + 11))) =
      Real.exp (-((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37)) := by
    have : expArg true ((2 ^ 24 + 1) * 2 ^ (k + 11)) = -((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) := by
      unfold expArg; simp only [↓reduceIte]; rw [e0]; ring
    rw [this]
  simp only [pow_zero, mul_one, div_one, er, es] at hr hs
  rw [ea] at ha
  rw [eb] at hb
  rw [e12] at hc hd
  refine ⟨(Real.exp_pos _).le, (Real.exp_pos _).le, by unfold cA; positivity,
    by unfold cB; positivity, fun i hi => (hc i hi (hl ▸ hi)).1, fun i hi => (hc i (hl ▸ hi) hi).2,
    fun i hi => (hd i hi (hl' ▸ hi)).1, fun i hi => (hd i (hl' ▸ hi) hi).2, ?_, ?_, ?_, ?_,
    by rw [h.len]; exact hr.1, by rw [h.len]; exact hr.2, by rw [h.len]; exact hs.1,
    by rw [h.len]; exact hs.2⟩
  · calc _ ≤ _ := ha.1
      _ = _ := by unfold cA; ring
  · calc _ = _ := by unfold cA; ring
      _ ≤ _ := ha.2
  · calc _ ≤ _ := hb.1
      _ = _ := by unfold cB; ring
  · calc _ = _ := by unfold cB; ring
      _ ≤ _ := hb.2

/-- The lane `J` of a region holds `G(μ)`, `μ = (2^24 + 2J + 1)·2^(k-37)`. -/
private theorem region_val {R : RegionH} {sg : Bool} {listed : ℕ → Bool} {Km k kp kn : ℕ}
    (h : Cert.HypOK R sg listed Km k kp kn) (J : ℕ) :
    hyp sg (((2 ^ 24 + 2 * J + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 37) =
      hval R.C.sg (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) J * 2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp = 1 / 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = -1 := by have := h.E0; omega
    rw [this]; norm_num
  set x := ((2 ^ 24 + 2 * J + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 37
  have hx : x = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + J * (2 ^ k / 2 ^ 36) := by
    simp only [x]; push_cast; ring
  have e1 : Real.exp x = Real.exp ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) * cρ k ^ J := by
    rw [cρ, ← Real.exp_nat_mul, ← Real.exp_add, hx]
  have e2 : Real.exp (-x) = Real.exp (-((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37)) * cτ k ^ J := by
    rw [cτ, ← Real.exp_nat_mul, ← Real.exp_add, hx]; congr 1; ring
  rw [h.sg]
  unfold hyp hval cA cB
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Real.sinh_eq, e1, e2]
    calc _ = (Real.exp ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) * cρ k ^ J -
          Real.exp (-((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring
  · simp only [↓reduceIte]
    rw [Real.cosh_eq, e1, e2]
    calc _ = (Real.exp ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) * cρ k ^ J +
          Real.exp (-((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring

/-! ## The margin of a lane -/

/-- `|G(μ + d) - G(μ)| ≤ |d|·cosh μ·(1 + 2^-40)` for `|d| ≤ 2^-41`. -/
private theorem hyp_add_sub {sg : Bool} {μ d : ℝ} (hμ : 0 ≤ μ) (hd : |d| ≤ 1 / 2 ^ 41) :
    |hyp sg (μ + d) - hyp sg μ| ≤ |d| * Real.cosh μ * (1 + 1 / 2 ^ 40) := by
  have hd1 : |d| ≤ 1 := hd.trans (by norm_num)
  obtain ⟨t1, t2⟩ := hyp_taylor hd1
  have hd0 := abs_nonneg d
  have hS0 : 0 ≤ Real.sinh μ := Real.sinh_nonneg_iff.2 hμ
  have hSC : Real.sinh μ ≤ Real.cosh μ := (Real.sinh_lt_cosh μ).le
  have hC0 := Real.cosh_pos μ
  have hd3 : |d| ^ 3 ≤ |d| ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hd1
  have hd2 : |d| ^ 2 ≤ |d| * (1 / 2 ^ 41) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hd hd0
  have hsq : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
  have hc1 : |Real.cosh d - 1| ≤ |d| ^ 2 := by
    rw [abs_le] at t2 ⊢; constructor <;> nlinarith only [t2.1, t2.2, hd3, hsq, hd0]
  have hs1 : |Real.sinh d| ≤ |d| + |d| ^ 2 / 4 := by
    have := abs_sub_abs_le_abs_sub (Real.sinh d) d
    linarith only [this, t1, hd3]
  have key : |hyp sg (μ + d) - hyp sg μ| ≤ Real.cosh μ * (|Real.cosh d - 1| + |Real.sinh d|) := by
    have ha := abs_nonneg (Real.cosh d - 1)
    have hb := abs_nonneg (Real.sinh d)
    unfold hyp; cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Real.sinh_add]
      calc |Real.sinh μ * Real.cosh d + Real.cosh μ * Real.sinh d - Real.sinh μ|
          = |Real.sinh μ * (Real.cosh d - 1) + Real.cosh μ * Real.sinh d| := by ring_nf
        _ ≤ |Real.sinh μ * (Real.cosh d - 1)| + |Real.cosh μ * Real.sinh d| := abs_add_le _ _
        _ = Real.sinh μ * |Real.cosh d - 1| + Real.cosh μ * |Real.sinh d| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_pos hC0]
        _ ≤ _ := by nlinarith only [ha, hb, hSC, hC0]
    · simp only [↓reduceIte]; rw [Real.cosh_add]
      calc |Real.cosh μ * Real.cosh d + Real.sinh μ * Real.sinh d - Real.cosh μ|
          = |Real.cosh μ * (Real.cosh d - 1) + Real.sinh μ * Real.sinh d| := by ring_nf
        _ ≤ |Real.cosh μ * (Real.cosh d - 1)| + |Real.sinh μ * Real.sinh d| := abs_add_le _ _
        _ = Real.cosh μ * |Real.cosh d - 1| + Real.sinh μ * |Real.sinh d| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_pos hC0]
        _ ≤ _ := by nlinarith only [ha, hb, hSC, hS0]
  have hq : |Real.cosh d - 1| + |Real.sinh d| ≤ |d| * (1 + 1 / 2 ^ 40) := by
    linarith only [hc1, hs1, hd2, hd0]
  calc _ ≤ _ := key
    _ ≤ Real.cosh μ * (|d| * (1 + 1 / 2 ^ 40)) := mul_le_mul_of_nonneg_left hq hC0.le
    _ = _ := by ring

/-- `μ·cosh μ ≤ (1 + μ)·sinh μ`, from `2μ + 1 ≤ e^(2μ)`. -/
theorem mul_cosh_le (μ : ℝ) : μ * Real.cosh μ ≤ (1 + μ) * Real.sinh μ := by
  have h := Real.add_one_le_exp (2 * μ)
  have ea := Real.exp_pos μ
  have ec := Real.exp_pos (-μ)
  have hac : Real.exp μ * Real.exp (-μ) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [← Real.exp_add]; ring_nf
  rw [h2] at h
  have : (2 * μ + 1) * Real.exp (-μ) ≤ Real.exp μ * Real.exp μ * Real.exp (-μ) :=
    mul_le_mul_of_nonneg_right h ec.le
  have e : Real.exp μ * Real.exp μ * Real.exp (-μ) = Real.exp μ := by rw [mul_assoc, hac, mul_one]
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith only [this, e]

/-- **The margin of a lane**: if `F` lies within `16·2^-53·F` of `μ < 2^(k-12)`, then
`|G(F) - G(μ)| ≤ K·2^-60·G(μ)` when `K` meets the bound of the generator. -/
private theorem margin_lane {sg : Bool} {μ F : ℝ} {k Km : ℕ}
    (hK : 2 ^ 11 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32)
    (hk : k ≤ 19) (hμ0 : 0 < μ) (hμk : μ < 2 ^ k / 2 ^ 12)
    (hd : |F - μ| ≤ 16 / 2 ^ 53 * F) :
    |hyp sg F - hyp sg μ| ≤ (Km : ℝ) / 2 ^ 60 * hyp sg μ := by
  have hP : (2 : ℝ) ^ k / 2 ^ 12 ≤ 128 := by
    rw [div_le_iff₀ (by norm_num)]
    calc (2 : ℝ) ^ k ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hFμ : F ≤ μ * (1 + 1 / 2 ^ 48) := by nlinarith only [d2, hμ0]
  have hdb : |F - μ| ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ := by
    calc _ ≤ 16 / 2 ^ 53 * F := hd
      _ ≤ 16 / 2 ^ 53 * (μ * (1 + 1 / 2 ^ 48)) := by gcongr
      _ = _ := by ring
  have hd41 : |F - μ| ≤ 1 / 2 ^ 41 := by
    calc _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ := hdb
      _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * 128 := by gcongr; linarith only [hμk, hP]
      _ ≤ _ := by norm_num
  have hm := hyp_add_sub (sg := sg) hμ0.le hd41
  rw [add_sub_cancel] at hm
  have hC0 := Real.cosh_pos μ
  -- `|G(F) - G(μ)| ≤ 2^-49·(1 + 2^-39)·μ·cosh μ`
  have hm' : |hyp sg F - hyp sg μ| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := by
    calc _ ≤ |F - μ| * Real.cosh μ * (1 + 1 / 2 ^ 40) := hm
      _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ * Real.cosh μ * (1 + 1 / 2 ^ 40) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ μ * Real.cosh μ := by positivity
        nlinarith only [this]
  have hK' : (2 : ℝ) ^ 11 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32 := by
    split_ifs at hK ⊢ <;> exact_mod_cast hK
  set P : ℝ := 2 ^ k / 2 ^ 12
  have hP0 : 0 < P := by positivity
  have hkP : (2 : ℝ) ^ k = 2 ^ 12 * P := by simp only [P]; field_simp
  rw [hkP] at hK'
  cases sg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hK' ⊢
    unfold hyp at hm' ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
    have hS0 : 0 < Real.sinh μ := Real.sinh_pos_iff.2 hμ0
    have h1 := mul_cosh_le μ
    have h2 : (1 + μ) * Real.sinh μ ≤ (1 + P) * Real.sinh μ :=
      mul_le_mul_of_nonneg_right (by linarith only [hμk]) hS0.le
    have h3 : 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (1 + P) ≤ (Km : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
    calc _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := hm'
      _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * ((1 + P) * Real.sinh μ) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
      _ = 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (1 + P) * Real.sinh μ := by ring
      _ ≤ _ := by gcongr
  | true =>
    simp only [↓reduceIte] at hK' ⊢
    unfold hyp at hm' ⊢; simp only [↓reduceIte] at hm' ⊢
    have h3 : 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * P ≤ (Km : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
    calc _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := hm'
      _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (P * Real.cosh μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμk.le hC0.le) (by positivity)
      _ = 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * P * Real.cosh μ := by ring
      _ ≤ _ := by gcongr

/-! ## The lanes -/

/-- The regions of one function (`asinh` or `acosh`), as the index states them. -/
structure Family (sg : Bool) where
  reg : ℕ → RegionH
  kp : ℕ → ℕ
  kn : ℕ → ℕ
  Km : ℕ → ℕ
  kmin : ℕ
  listed : ℕ → Bool
  regions : ∀ k, kmin ≤ k → k ≤ 19 → Cert.HypOK (reg k) sg listed (Km k) k (kp k) (kn k) ∧
    (reg k).nb = (if k < 19 then 128 else 51)
  K : ∀ k, k ≤ 19 → kmin ≤ k →
    2 ^ 11 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km k * 2 ^ 32

set_option maxRecDepth 4000 in
/-- **Every input with `2^(kmin-13) ≤ F(y) < 89.43` whose word is not listed**: `F(y) ± b` round
alike. -/
theorem good_lanes {sg : Bool} (Fm : Family sg) {y F : ℝ} (hg : OnGrid y) (hF : finv sg y = F)
    (hGF : hyp sg F = y) (hF1 : (2 : ℝ) ^ Fm.kmin / 2 ^ 13 ≤ F) (hF2 : F < 8943 / 100)
    (hkmin : Fm.kmin ≤ 1)
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → Fm.listed (nearWord E dd N) = false) :
    Good sg y := by
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  unfold Good; rw [hF, abs_of_pos hF0]
  set b := 16 / 2 ^ 53 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hne
  set KB := Int.log 2 F
  have hK1 : (2 : ℝ) ^ KB ≤ F := Int.zpow_log_le_self (by norm_num) hF0
  have hK2 : F < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) F
  have hkm : (2 : ℝ) ^ Fm.kmin / 2 ^ 13 = 2 ^ ((Fm.kmin : ℤ) - 13) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [hkm] at hF1
  have hKlo : (Fm.kmin : ℤ) - 13 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ ((Fm.kmin : ℤ) - 13) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, hK2, hF1]
  have hKhi : KB ≤ 6 := by
    by_contra h
    have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hF2]
  have hb30 : b ≤ F / 2 ^ 30 := by rw [hb]; linarith only [hF0]
  obtain ⟨i, hi, hμ⟩ := Mathri.Log.F32.CR.mid_of_ne (by omega) hK1 hK2 hb0 hb30 hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 13 := ⟨(KB + 13).toNat, by omega⟩
  have hk19 : k ≤ 19 := by omega
  have hkk : Fm.kmin ≤ k := by omega
  have hz : (2 : ℝ) ^ (KB - 24) = 2 ^ k / 2 ^ 37 := by
    rw [hk, show (k : ℤ) - 13 - 24 = k - 37 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  set μ : ℝ := ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 37 with hμdef
  have hμe : (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = μ := by
    rw [hz, hμdef]; push_cast; ring
  rw [hμe] at hμ
  have hμ0 : 0 < μ := by positivity
  have hμk : μ < 2 ^ k / 2 ^ 12 := by
    have : ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) < 2 ^ 25 := by
      have : 2 ^ 24 + 2 * i + 1 < 2 ^ 25 := by omega
      exact_mod_cast this
    rw [hμdef, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith only [this, h2k]
  obtain ⟨hok, hnb⟩ := Fm.regions k hkk hk19
  have hmar := margin_lane (Fm.K k hk19 hkk) hk19 hμ0 hμk (by rw [← hb]; exact hμ)
  rw [hGF] at hmar
  -- the lane is in the region
  have hJ : i < (Fm.reg k).nb * 2 ^ (Fm.reg k).cLo.length := by
    rw [hnb, hok.len]
    split_ifs with h19
    · omega
    · obtain rfl : k = 19 := by omega
      have hμ' := (abs_le.1 hμ).1
      have : (i : ℝ) < 3342336 := by
        rw [hμdef] at hμ'; push_cast at hμ'
        have hF3 : F + b < 8950 / 100 := by rw [hb]; linarith only [hF2, hF0]
        linarith only [hμ', hF3]
      have : i < 3342336 := by exact_mod_cast this
      omega
  -- `y = n·2^e`
  obtain ⟨m, e, hy, hm, he⟩ := hg
  have hy0 : 0 < y := hGF ▸ hyp_pos sg hF0
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, hy0]
  have hn : y = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  have hc := constEnc hok
  rw [show (96 : ℕ) = (Fm.reg k).C.P by rw [hok.P]] at hc
  have hV := region_val hok i
  rw [← hμdef] at hV
  have hmk : (Fm.Km k : ℝ) / 2 ^ 60 * hyp sg μ ≤
      ((Fm.reg k).C.K : ℝ) / 2 ^ (Fm.reg k).C.M * hyp sg μ := by rw [hok.K, hok.M]
  have hmx : (Fm.Km k : ℝ) / 2 ^ 60 * hyp sg μ ≤
      ((Fm.reg k).Kx : ℝ) / 2 ^ (Fm.reg k).Mx * hyp sg μ := by rw [hok.Kx, hok.Mx]
  rw [hn] at hmar
  by_cases hJh : i ∈ (Fm.reg k).hard
  · obtain ⟨dd, N, E, hnear, hl⟩ := hok.near i hJh
    obtain ⟨hv', hN2, hN1⟩ := RegionH.near hok.ok hok.parts hc hnear hV hmk he hn24 hmar
    rw [hnl N E dd (hn.trans hv') hN2 hN1] at hl
    exact absurd hl (by decide)
  · exact RegionH.far hok.ok hok.pt hok.parts hc hJ hJh hV hmk hmx he hn24 hmar

end Mathri.Asinh.F32.CR
