/-
The table-maker's dilemma of the binary32 `sinh` and `cosh`, input by input: what each region of
`Mathri.Sinh.F32.CR.Cert` says about `RN(F ± c·2^-53·|F|)`.

* `Good sg c v`: `F - b` and `F + b` round alike, `F = sinh v` (`sg = false`) or `cosh v` (the
  claim of `Mathri.TMD.HypTMD`).
* `good_region`: `v = (2^23 + J)·2^(k-36)`, a lane of a region outside its hard lanes.
* `round_region`: a hard case, from its lane checked with no margin.
* `good_small_sinh`, `good_small_cosh`: `0 ≤ v < 2^-13`, in closed form.
-/
module

public import Mathri.F32.HypReal
public import Mathri.F32.ExpEncReal
public import Mathri.Sinh.F32.CR.Cert
public import Mathri.Sinh.F32.Spec

@[expose] public section

namespace Mathri.Sinh.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `sinh` (`sg = false`) or `cosh`. -/
noncomputable def hyp (sg : Bool) (v : ℝ) : ℝ := if sg then Real.cosh v else Real.sinh v

/-- The claim of `Mathri.TMD.HypTMD` for an input `v` outside the hard cases. -/
def Good (sg : Bool) (c : ℕ) (v : ℝ) : Prop :=
  Model.roundAt fmt (hyp sg v - c / 2 ^ 53 * |hyp sg v|) =
    Model.roundAt fmt (hyp sg v + c / 2 ^ 53 * |hyp sg v|)

/-- `A = e^(2^(k-13))·2^kn/2^kp`. -/
noncomputable def cA (k kp kn : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 13) * 2 ^ kn / 2 ^ kp

/-- `B = e^(-2^(k-13))·2^kn/2^kp`. -/
noncomputable def cB (k kp kn : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 13)) * 2 ^ kn / 2 ^ kp

/-- `ρ = e^(2^(k-36))`. -/
noncomputable def cρ (k : ℕ) : ℝ := Real.exp (2 ^ k / 2 ^ 36)

/-- `τ = e^(-2^(k-36))`. -/
noncomputable def cτ (k : ℕ) : ℝ := Real.exp (-(2 ^ k / 2 ^ 36))

theorem arg_eq (k i : ℕ) (hi : i ≤ 48) :
    ((2 ^ (k + i) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - i) := by
  push_cast
  rw [pow_add, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hi]

/-- The constants of a region enclose `A`, `B`, `ρ` and `τ`. -/
theorem constEnc {R : RegionH} {sg : Bool} {c k kp kn : ℕ} (h : Cert.HypOK R sg c k kp kn) :
    ConstEncH 96 R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi
      (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ h.cs
  obtain ⟨hl', hd⟩ := expNListOK_sound _ _ _ h.ds
  have hr := expOK_sound h.r
  have hs := expOK_sound h.s
  have ha := expOK_sound h.a
  have hb := expOK_sound h.b
  have e12 : ((2 ^ (k + 12) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 36 := arg_eq k 12 (by norm_num)
  have e35 : ((2 ^ (k + 35) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 13 := arg_eq k 35 (by norm_num)
  have e28 : ((2 ^ (k + 28) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ 20 := arg_eq k 28 (by norm_num)
  have er : Real.exp (expArg false (2 ^ (k + 28))) = cρ k ^ 2 ^ 16 := by
    have : expArg false (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (2 ^ k / 2 ^ 36) := by
      unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [e28]; push_cast; ring
    rw [this, Real.exp_nat_mul, cρ]
  have es : Real.exp (expArg true (2 ^ (k + 28))) = cτ k ^ 2 ^ 16 := by
    have : expArg true (2 ^ (k + 28)) = ((2 ^ 16 : ℕ) : ℝ) * (-(2 ^ k / 2 ^ 36)) := by
      unfold expArg; simp only [↓reduceIte]; rw [e28]; push_cast; ring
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

/-- The lane `J` of a region holds `F((2^23 + J)·2^(k-36))`. -/
theorem region_val {R : RegionH} {sg : Bool} {c k kp kn : ℕ} (h : Cert.HypOK R sg c k kp kn)
    (J : ℕ) :
    hyp sg (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) =
      hval R.C.sg (cA k kp kn) (cB k kp kn) (cρ k) (cτ k) J * 2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.st0.E : ℤ) - 150) / 2 ^ kp = 1 / 2 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = -1 := by have := h.E0; omega
    rw [this]; norm_num
  set x := ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36
  have hx : x = 2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 36) := by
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

theorem hyp_pos (sg : Bool) {v : ℝ} (hv : 0 < v) : 0 < hyp sg v := by
  unfold hyp; cases sg
  · simpa using Real.sinh_pos_iff.2 hv
  · simpa using Real.cosh_pos v

/-- **A lane of a region decides its input.** -/
theorem good_region {R : RegionH} {sg : Bool} {c k kp kn : ℕ} (h : Cert.HypOK R sg c k kp kn)
    (hc : c ≤ 2 ^ 20) {J : ℕ} (hJ : J < R.nb * 2 ^ 16) (hJh : J ∉ R.hard) :
    Good sg c (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) := by
  have he := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  have hval := region_val h J
  have hp := hyp_pos sg (v := ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) (by positivity)
  unfold Good; rw [abs_of_pos hp]
  set V := hyp sg (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36)
  have hc' : (c : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have hb0 : 0 ≤ (c : ℝ) / 2 ^ 53 * V := by positivity
  refine RegionH.good h.ok h.pt h.parts he (by rwa [h.len]) hJh hval hb0
    (by rw [h.K, h.M]) (by rw [h.Kx, h.Mx]) ?_
  calc (c : ℝ) / 2 ^ 53 * V ≤ 2 ^ 20 / 2 ^ 53 * V := by gcongr
    _ ≤ V / 2 ^ 30 := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hp]

/-- **A hard case**, from its lane checked with no margin. -/
theorem round_region {R : RegionH} {sg : Bool} {c k kp kn : ℕ} (h : Cert.HypOK R sg c k kp kn)
    {J dd N E : ℕ} (hh : R.hardOK J dd N E = true) :
    Model.roundAt fmt (hyp sg (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36)) =
      N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  have he := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  exact RegionH.round h.ok h.parts he hh (h.sg ▸ region_val h J)

/-! ## Small inputs -/

/-- `sinh v = v + O(v³)` and `cosh v = 1 + v²/2 + O(v³)`. -/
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

/-- `0 ≤ v ≤ 2^-13`: both ends round to `1`. -/
theorem good_small_cosh {c : ℕ} (hc : c ≤ 2 ^ 20) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2 ^ 13) :
    Good true c v := by
  obtain ⟨-, ht⟩ := hyp_taylor (v := v) (by rw [abs_of_nonneg h0]; linarith only [h1])
  rw [abs_of_nonneg h0] at ht
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : v ^ 3 ≤ 1 / 2 ^ 39 := by
    calc v ^ 3 ≤ (1 / 2 ^ 13) ^ 3 := by gcongr
      _ = _ := by norm_num
  have hc' : (c : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hC := Real.cosh_pos v
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hb : (c : ℝ) / 2 ^ 53 * Real.cosh v ≤ 1 / 2 ^ 32 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : Real.cosh v ≤ 2 := by nlinarith only [t2, hv2, hv3]
    nlinarith only [hc', hc0, this, hC]
  have hb0 : 0 ≤ (c : ℝ) / 2 ^ 53 * Real.cosh v := by positivity
  unfold Good hyp; simp only [↓reduceIte]; rw [abs_of_pos hC]
  rw [Mathri.Sinh.rn_near_one, Mathri.Sinh.rn_near_one] <;> rw [abs_le] <;> constructor <;>
    nlinarith only [t1, t2, hv2, hv3, hb, hb0, sq_nonneg v]

/-- A normal binary32 `v = M·s ≤ 2^-13`, `2^23 ≤ M < 2^24`: `sinh v ± b` round to `v`. -/
theorem sinh_small_normal {c M : ℕ} (hc : c ≤ 2 ^ 20) (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24)
    {KB : ℤ} (hKB : -126 ≤ KB) (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13) :
    Good false c (M * 2 ^ ulpE KB) := by
  set s : ℝ := 2 ^ ulpE KB with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hKs : (2 : ℝ) ^ KB = 2 ^ 23 * s := by
    rw [hs, show ulpE KB = KB - 23 by unfold ulpE; omega, zpow_sub₀ (by norm_num)]
    field_simp
  have hK1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * s := by
    rw [zpow_add_one₀ (by norm_num), hKs]; ring
  have hMr1 : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
  have hMr2 : (M : ℝ) + 1 ≤ 2 ^ 24 := by
    have : M + 1 ≤ 2 ^ 24 := hM2
    exact_mod_cast this
  set v := (M : ℝ) * s
  have hv0 : 0 < v := by positivity
  obtain ⟨ht, -⟩ := hyp_taylor (v := v) (by rw [abs_of_pos hv0]; linarith only [hv])
  rw [abs_of_pos hv0] at ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  -- `v³/4 ≤ v·2^-28`
  have hv3 : v ^ 3 / 4 ≤ v / 2 ^ 28 := by
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hv2, hv0]
  have hS := Real.sinh_pos_iff.2 hv0
  have hc' : (c : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hvS : v ≤ Real.sinh v := Real.self_le_sinh_iff.2 hv0.le
  have hSv : Real.sinh v ≤ v + v / 2 ^ 28 := by linarith only [t2, hv3]
  have hb : (c : ℝ) / 2 ^ 53 * Real.sinh v ≤ Real.sinh v / 2 ^ 33 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hc', hS]
  have hb0 : 0 ≤ (c : ℝ) / 2 ^ 53 * Real.sinh v := by positivity
  have hvb : v ≤ 2 ^ 24 * s - s := by simp only [v]; nlinarith only [hMr2, hs0]
  have hvM : v = M * s := rfl
  have hSs : Real.sinh v < 2 ^ 24 * s := by
    have : v / 2 ^ 28 ≤ 2 ^ 24 * s / 2 ^ 28 := by gcongr; linarith only [hvb, hs0]
    linarith only [hSv, hvb, hs0, this]
  unfold Good hyp; simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_pos hS]
  refine good_of_near (KB := KB) (by omega)
    (by rw [hKs]; nlinarith only [hMr1, hs0, hvS, hvM]) (by rw [hK1]; exact hSs) hb0 ?_ (N := M) ?_
  · calc _ ≤ Real.sinh v / 2 ^ 33 := hb
      _ ≤ _ := by gcongr <;> norm_num
  · intro z hz
    rw [← hs, ← hvM, abs_lt]
    have h1 : Real.sinh v / 2 ^ 33 < s / 4 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hSs, hs0]
    have h2 : v / 2 ^ 28 < s / 4 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hvb, hs0]
    rcases hz with rfl | rfl <;> constructor <;>
      linarith only [hvS, hSv, hb, hb0, h1, h2]

/-- A subnormal binary32 `v = F·2^-149`: `sinh v ± b` round to `v`. -/
theorem sinh_small_sub {c F : ℕ} (hc : c ≤ 2 ^ 20) (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    Good false c (F * 2 ^ K) := by
  set s : ℝ := 2 ^ K with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hs1 : s ≤ 1 / 2 ^ 43 := by
    have : (2 : ℝ) ^ K ≤ 2 ^ (-(43 : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_neg, zpow_natCast] at this
    simpa using this
  have hFr : (F : ℝ) + 1 ≤ 2 ^ 23 := by
    have : F + 1 ≤ 2 ^ 23 := hF
    exact_mod_cast this
  set v := (F : ℝ) * s
  have hv0 : 0 ≤ v := by positivity
  have hvs : v ≤ 2 ^ 23 * s := by simp only [v]; nlinarith only [hFr, hs0]
  have hv1 : v ≤ 1 / 2 ^ 20 := by
    calc v ≤ 2 ^ 23 * s := hvs
      _ ≤ 2 ^ 23 * (1 / 2 ^ 43) := by gcongr
      _ = _ := by norm_num
  obtain ⟨ht, -⟩ := hyp_taylor (v := v) (by rw [abs_of_nonneg hv0]; linarith only [hv1])
  rw [abs_of_nonneg hv0] at ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hv3 : v ^ 3 / 4 ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 / 4 = v * v ^ 2 / 4 := by ring
    rw [this, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hc' : (c : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hS0 : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.2 hv0
  have hS1 : Real.sinh v ≤ 2 ^ 24 * s := by linarith only [t2, hv3, hvs, hs0]
  have hb : (c : ℝ) / 2 ^ 53 * Real.sinh v ≤ s / 2 ^ 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hc', hc0, hS0, hS1, hs0]
  have hb0 : 0 ≤ (c : ℝ) / 2 ^ 53 * Real.sinh v := by positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold Good hyp; simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_of_nonneg hS0]
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;>
    nlinarith only [t1, t2, hv3, hb, hb0, hs0]

end Mathri.Sinh.F32.CR
