/-
The lanes of `Mathri.Asinh.F32.CR.CellPoly.Cert` as real numbers.

* `constEnc`, `region_val`: a region of `sinh` or `cosh` holds `G(g)` at its points
  `g = (2^24 + J)·2^(k-37)`; `constEncTanh`: a region of `tanh` encloses its constants.
* `margin_lane`, `margin_lane_tanh`: if `F` lies within `3·2^-50·F` of a point `g`, `G(F)` lies
  within the margin `Km·2^-60·G(g)` of the lane `G(g)`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.CertDefs
public import Mathri.F32.HypReal
public import Mathri.F32.TanhReal

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo

/-- `cosh` (`sg`) or `sinh`. -/
noncomputable def hyp (sg : Bool) (v : ℝ) : ℝ := if sg then Real.cosh v else Real.sinh v

/-- `ρ = e^(2^(k-37))`. -/
noncomputable def cρ (k : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 37)

/-- `τ = e^(-2^(k-37))`. -/
noncomputable def cτ (k : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 37))

/-- `A = e^(2^(k-13))·2^kn/2^kp`. -/
noncomputable def cA (k kp kn : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 13) * 2 ^ kn / 2 ^ kp

/-- `B = e^(-2^(k-13))·2^kn/2^kp`. -/
noncomputable def cB (k kp kn : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 13)) * 2 ^ kn / 2 ^ kp

private theorem arg_eq (k i : ℕ) (hi : i ≤ 48) :
    ((2 ^ (k + i) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - i) := by
  push_cast
  rw [pow_add, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hi]

/-- The constants of a region of `sinh` or `cosh` enclose `A`, `B`, `ρ` and `τ`. -/
theorem constEnc {R : RegionH} {sg : Bool} {known : ℕ → Bool} {Km k kp kn : ℕ}
    (h : Cert.HypOK R sg known Km k kp kn) :
    ConstEncH 96 R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi
      (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  obtain ⟨hl', hd⟩ := expNListOK_sound _ _ _ h.ds
  have hr := expOK_sound h.r
  have hs := expOK_sound h.s
  have ha := expOK_sound h.a
  have hb := expOK_sound h.b
  have e11 : ((2 ^ (k + 11) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 37 := arg_eq k 11 (by norm_num)
  have e35 : ((2 ^ (k + 35) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 13 := arg_eq k 35 (by norm_num)
  have e27 : ((2 ^ (k + 27) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 21 := arg_eq k 27 (by norm_num)
  have er : Real.exp (expArg false (2 ^ (k + 27))) = cρ k ^ 2 ^ 16 := by
    have : expArg false (2 ^ (k + 27)) = ((2 ^ 16 : ℕ) : ℝ) * (2 ^ k / 2 ^ 37) := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e27]; push_cast; ring
    rw [this, Real.exp_nat_mul, cρ]
  have es : Real.exp (expArg true (2 ^ (k + 27))) = cτ k ^ 2 ^ 16 := by
    have : expArg true (2 ^ (k + 27)) = ((2 ^ 16 : ℕ) : ℝ) * (-(2 ^ k / 2 ^ 37)) := by
      unfold expArg; simp only [↓reduceIte]; rw [e27]; push_cast; ring
    rw [this, Real.exp_nat_mul, cτ]
  have ea : Real.exp (expArg false (2 ^ (k + 35))) = Real.exp (2 ^ k / 2 ^ 13) := by
    have : expArg false (2 ^ (k + 35)) = 2 ^ k / 2 ^ 13 := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e35]; ring
    rw [this]
  have eb : Real.exp (expArg true (2 ^ (k + 35))) = Real.exp (-(2 ^ k / 2 ^ 13)) := by
    have : expArg true (2 ^ (k + 35)) = -(2 ^ k / 2 ^ 13) := by
      unfold expArg; simp only [↓reduceIte]; rw [e35]; ring
    rw [this]
  simp only [pow_zero, mul_one, div_one, er, es] at hr hs
  rw [ea] at ha
  rw [eb] at hb
  rw [e11] at hc hd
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

/-- The lane `J` of a region of `sinh` or `cosh` holds `G((2^24 + J)·2^(k-37))`. -/
theorem region_val {R : RegionH} {sg : Bool} {known : ℕ → Bool} {Km k kp kn : ℕ}
    (h : Cert.HypOK R sg known Km k kp kn) (J : ℕ) :
    hyp sg (((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 37) =
      hval R.C.sg (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) J * 2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp = 1 / 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = -1 := by have := h.E0; omega
    rw [this]; norm_num
  set x := ((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 37
  have hx : x = 2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 37) := by
    simp only [x]; push_cast; ring
  have e1 : Real.exp x = Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J := by
    rw [cρ, ← Real.exp_nat_mul, ← Real.exp_add, hx]
  have e2 : Real.exp (-x) = Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J := by
    rw [cτ, ← Real.exp_nat_mul, ← Real.exp_add, hx]; congr 1; ring
  rw [h.sg]
  unfold hyp hval cA cB
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Real.sinh_eq, e1, e2]
    calc _ = (Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J - Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring
  · simp only [↓reduceIte]
    rw [Real.cosh_eq, e1, e2]
    calc _ = (Real.exp (2 ^ k / 2 ^ 13) * cρ k ^ J + Real.exp (-(2 ^ k / 2 ^ 13)) * cτ k ^ J) *
          (2 ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp) := by rw [hE]; ring
      _ = _ := by ring

/-- The constants of a region of `tanh` enclose `e^(2h·2^i)`, `e^(2h·2^L)` and `e^(2·z0)`, with
`z0 = 2^(k-12)` and `h = 2^(k-36)`. -/
theorem constEncTanh {R : RegionT} {known : ℕ → Bool} {Km k : ℕ} (h : Cert.TanhOK R known Km k) :
    ConstEncT 96 R.cs R.e0 R.r (2 ^ k / 2 ^ 12) (2 ^ k / 2 ^ 36) := by
  have := constEncT_of h.cs h.r h.e0
  rwa [show ((2 ^ (k + 37) : ℕ) : ℝ) / 2 ^ 48 / 2 = 2 ^ k / 2 ^ 12 by
    push_cast; rw [pow_add]; field_simp] at this

/-! ## The margin of a lane -/

theorem hyp_taylor {v : ℝ} (h : |v| ≤ 1) :
    |Real.sinh v - v| ≤ |v| ^ 3 / 4 ∧ |Real.cosh v - 1 - v ^ 2 / 2| ≤ |v| ^ 3 / 4 := by
  have h1 := Real.exp_bound h (n := 3) (by norm_num)
  have h2 := Real.exp_bound (x := -v) (by rwa [abs_neg]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h1 h2
  norm_num at h1 h2
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hv3 : 0 ≤ |v| ^ 3 := by positivity
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith only [a1, a2, b1, b2, hv3]

theorem hyp_pos (sg : Bool) {v : ℝ} (hv : 0 < v) : 0 < hyp sg v := by
  unfold hyp; cases sg
  · simpa using Real.sinh_pos_iff.2 hv
  · simpa using Real.cosh_pos v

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
private theorem mul_cosh_le (μ : ℝ) : μ * Real.cosh μ ≤ (1 + μ) * Real.sinh μ := by
  have h := Real.add_one_le_exp (2 * μ)
  have ec := Real.exp_pos (-μ)
  have hac : Real.exp μ * Real.exp (-μ) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [← Real.exp_add]; ring_nf
  rw [h2] at h
  have : (2 * μ + 1) * Real.exp (-μ) ≤ Real.exp μ * Real.exp μ * Real.exp (-μ) :=
    mul_le_mul_of_nonneg_right h ec.le
  have e : Real.exp μ * Real.exp μ * Real.exp (-μ) = Real.exp μ := by rw [mul_assoc, hac, mul_one]
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith only [this, e]

/-- `|F - μ| ≤ 3·2^-50·F` with `0 < μ`: `|F - μ| ≤ 3·2^-50·(1 + 2^-48)·μ`. -/
private theorem near_of_rel {μ F : ℝ} (hd : |F - μ| ≤ 3 / 2 ^ 50 * F) :
    |F - μ| ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * μ := by
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hF0 : 0 ≤ F := by have := abs_nonneg (F - μ); linarith only [this, hd]
  have hFμ : F ≤ μ * (1 + 1 / 2 ^ 48) := by linarith only [d2, hF0]
  calc _ ≤ 3 / 2 ^ 50 * F := hd
    _ ≤ 3 / 2 ^ 50 * (μ * (1 + 1 / 2 ^ 48)) := by gcongr
    _ = _ := by ring

/-- **The margin of a lane of `sinh` or `cosh`**: if `F` lies within `3·2^-50·F` of `μ < 2^(k-12)`,
then `|G(F) - G(μ)| ≤ Km·2^-60·G(μ)` when `Km` meets the bound of the generator. -/
theorem margin_lane {sg : Bool} {μ F : ℝ} {k Km : ℕ}
    (hK : 3 * 2 ^ 10 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32)
    (hk : k ≤ 19) (hμ0 : 0 < μ) (hμk : μ < 2 ^ k / 2 ^ 12) (hd : |F - μ| ≤ 3 / 2 ^ 50 * F) :
    |hyp sg F - hyp sg μ| ≤ (Km : ℝ) / 2 ^ 60 * hyp sg μ := by
  have hP : (2 : ℝ) ^ k / 2 ^ 12 ≤ 128 := by
    rw [div_le_iff₀ (by norm_num)]
    calc (2 : ℝ) ^ k ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  have hdb := near_of_rel (μ := μ) hd
  have hd41 : |F - μ| ≤ 1 / 2 ^ 41 := by
    calc _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * μ := hdb
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * 128 := by gcongr; linarith only [hμk, hP]
      _ ≤ _ := by norm_num
  have hm := hyp_add_sub (sg := sg) hμ0.le hd41
  rw [add_sub_cancel] at hm
  have hC0 := Real.cosh_pos μ
  have hm' : |hyp sg F - hyp sg μ| ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := by
    calc _ ≤ |F - μ| * Real.cosh μ * (1 + 1 / 2 ^ 40) := hm
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * μ * Real.cosh μ * (1 + 1 / 2 ^ 40) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ μ * Real.cosh μ := by positivity
        nlinarith only [this]
  have hK' : (3 : ℝ) * 2 ^ 10 * (if sg then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32 := by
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
    have h3 : 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (1 + P) ≤ (Km : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
    calc _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := hm'
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * ((1 + P) * Real.sinh μ) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
      _ = 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (1 + P) * Real.sinh μ := by ring
      _ ≤ _ := by gcongr
  | true =>
    simp only [↓reduceIte] at hK' ⊢
    unfold hyp at hm' ⊢; simp only [↓reduceIte] at hm' ⊢
    have h3 : 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * P ≤ (Km : ℝ) / 2 ^ 60 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
    calc _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (μ * Real.cosh μ) := hm'
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (P * Real.cosh μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμk.le hC0.le) (by positivity)
      _ = 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * P * Real.cosh μ := by ring
      _ ≤ _ := by gcongr

/-- `|tanh a - tanh b| ≤ |a - b|·(1 + 2^-40)` for `|a - b| ≤ 2^-41`. -/
private theorem tanh_sub_le {a b : ℝ} (hd : |a - b| ≤ 1 / 2 ^ 41) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| * (1 + 1 / 2 ^ 40) := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have e : Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
    field_simp
  have h1 : 1 ≤ Real.cosh a * Real.cosh b := by
    have := Real.one_le_cosh a; have := Real.one_le_cosh b; nlinarith
  have hd1 : |a - b| ≤ 1 := hd.trans (by norm_num)
  obtain ⟨t1, -⟩ := hyp_taylor hd1
  have hs : |Real.sinh (a - b)| ≤ |a - b| + |a - b| ^ 3 / 4 := by
    have := abs_sub_abs_le_abs_sub (Real.sinh (a - b)) (a - b)
    linarith only [this, t1]
  have hd0 := abs_nonneg (a - b)
  have hd3 : |a - b| ^ 3 / 4 ≤ |a - b| * (1 / 2 ^ 40) := by
    have h2 : |a - b| ^ 2 ≤ 1 / 2 ^ 82 := by
      calc |a - b| ^ 2 ≤ (1 / 2 ^ 41) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        _ = _ := by norm_num
    have : |a - b| ^ 3 = |a - b| * |a - b| ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h2 hd0
    linarith only [this, hd0]
  rw [e, abs_div, abs_of_pos (mul_pos hca hcb)]
  calc |Real.sinh (a - b)| / (Real.cosh a * Real.cosh b) ≤ |Real.sinh (a - b)| :=
        div_le_self (abs_nonneg _) h1
    _ ≤ _ := by linarith only [hs, hd3]

/-- `μ ≤ (1 + μ)·tanh μ`, from `μ·cosh μ ≤ (1 + μ)·sinh μ`. -/
private theorem le_mul_tanh (μ : ℝ) : μ ≤ (1 + μ) * Real.tanh μ := by
  have hc := Real.cosh_pos μ
  have := mul_cosh_le μ
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, le_div_iff₀ hc]
  exact this

/-- **The margin of a lane of `tanh`**: if `F` lies within `3·2^-50·F` of `μ < 2^(k-11)`, then
`|tanh F - tanh μ| ≤ Km·2^-60·tanh μ` when `Km` meets the bound of the generator. -/
theorem margin_lane_tanh {μ F : ℝ} {k Km : ℕ}
    (hK : 3 * 2 ^ 10 * (2 ^ 11 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 31)
    (hk : k ≤ 15) (hμ0 : 0 < μ) (hμk : μ < 2 ^ k / 2 ^ 11) (hd : |F - μ| ≤ 3 / 2 ^ 50 * F) :
    |Real.tanh F - Real.tanh μ| ≤ (Km : ℝ) / 2 ^ 60 * Real.tanh μ := by
  have hP : (2 : ℝ) ^ k / 2 ^ 11 ≤ 16 := by
    rw [div_le_iff₀ (by norm_num)]
    calc (2 : ℝ) ^ k ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  have hdb := near_of_rel (μ := μ) hd
  have hd41 : |F - μ| ≤ 1 / 2 ^ 41 := by
    calc _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * μ := hdb
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * 16 := by gcongr; linarith only [hμk, hP]
      _ ≤ _ := by norm_num
  have hm := tanh_sub_le hd41
  have hm' : |Real.tanh F - Real.tanh μ| ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * μ := by
    calc _ ≤ |F - μ| * (1 + 1 / 2 ^ 40) := hm
      _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 48) * μ * (1 + 1 / 2 ^ 40) := by gcongr
      _ ≤ _ := by nlinarith only [hμ0]
  have hK' : (3 : ℝ) * 2 ^ 10 * (2 ^ 11 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 31 := by exact_mod_cast hK
  set P : ℝ := 2 ^ k / 2 ^ 11
  have hP0 : 0 < P := by positivity
  have hkP : (2 : ℝ) ^ k = 2 ^ 11 * P := by simp only [P]; field_simp
  rw [hkP] at hK'
  have hT0 : 0 < Real.tanh μ := tanh_pos_of_pos hμ0
  have h1 := le_mul_tanh μ
  have h2 : (1 + μ) * Real.tanh μ ≤ (1 + P) * Real.tanh μ :=
    mul_le_mul_of_nonneg_right (by linarith only [hμk]) hT0.le
  have h3 : 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (1 + P) ≤ (Km : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
  calc _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * μ := hm'
    _ ≤ 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * ((1 + P) * Real.tanh μ) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
    _ = 3 / 2 ^ 50 * (1 + 1 / 2 ^ 39) * (1 + P) * Real.tanh μ := by ring
    _ ≤ _ := by gcongr

end Mathri.Asinh.F32.CR.CellPoly
