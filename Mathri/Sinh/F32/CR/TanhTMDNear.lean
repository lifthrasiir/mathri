/-
The table-maker's dilemma of the binary32 `tanh`, input by input: what each region of
`Mathri.Sinh.F32.CR.TanhCert` says about `RN(tanh v ± 36·2^-53·|tanh v|)`.

* `GoodT v`: `tanh v - b` and `tanh v + b` round alike (the claim of `Mathri.TMD.HypTMD`).
* `good_tanh_region`: `v = (2^23 + J)·2^(k-36)`, a lane of a region outside its hard lanes.
* `round_tanh_region`: a hard case, from its lane checked with no margin.
* `tanh_small_normal`, `tanh_small_sub`: `0 ≤ v ≤ 2^-13`, where `tanh v` rounds to `v`.
-/
module

public import Mathri.F32.TanhReal
public import Mathri.Sinh.F32.CR.TanhCert
public import Mathri.Sinh.F32.CR.TMDNear

@[expose] public section

namespace Mathri.Sinh.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.HypTMD` for `tanh` at an input `v` outside the hard cases. -/
def GoodT (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.tanh v - 36 / 2 ^ 53 * |Real.tanh v|) =
    Model.roundAt fmt (Real.tanh v + 36 / 2 ^ 53 * |Real.tanh v|)

/-- The constants of a region enclose `e^(2h·2^i)`, `e^(2h·2^L)` and `e^(2·z0)`, with
`z0 = 2^(k-13)` and `h = 2^(k-36)`. -/
private theorem constEncT {R : RegionT} {k : ℕ} (h : TanhCert.TanhOK R k) :
    ConstEncT 96 R.cs R.e0 R.r (2 ^ k / 2 ^ 13) (2 ^ k / 2 ^ 36) := by
  have := constEncT_of h.cs h.r h.e0
  rwa [arg_eq k 36 (by norm_num), show (2 : ℝ) ^ k / 2 ^ (48 - 36) / 2 = 2 ^ k / 2 ^ 13 by
    norm_num; ring] at this

private theorem tanh_val (k J : ℕ) :
    ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 = 2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 36) := by
  push_cast; ring

/-- **A lane of a region decides its input.** -/
theorem good_tanh_region {R : RegionT} {k : ℕ} (h : TanhCert.TanhOK R k) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) :
    GoodT (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) := by
  have he := constEncT h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  rw [tanh_val]
  have hp : 0 < Real.tanh (2 ^ k / 2 ^ 13 + J * (2 ^ k / 2 ^ 36)) := tanh_pos_of_pos (by positivity)
  unfold GoodT; rw [abs_of_pos hp]
  refine RegionT.good h.ok h.pt h.parts he hJ hJh (by positivity)
    (le_of_eq (by rw [h.K, h.M]; push_cast; ring)) (le_of_eq (by rw [h.Kx, h.Mx]; push_cast; ring)) ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hp]

/-- **A hard case**, from its lane checked with no margin. -/
theorem round_tanh_region {R : RegionT} {k : ℕ} (h : TanhCert.TanhOK R k) {J dd N : ℕ}
    (hh : R.hardOK J dd N = true) :
    Model.roundAt fmt (Real.tanh (((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36)) =
      N * 2 ^ ulpE ((R.C.E : ℤ) - 151 + dd) := by
  have he := constEncT h
  rw [show (96 : ℕ) = R.C.P by rw [h.P]] at he
  rw [tanh_val]
  exact RegionT.round h.ok h.parts he hh

/-! ## Small inputs -/

/-- `v - 0.6·v³ ≤ tanh v ≤ v` for `0 ≤ v ≤ 2^-13`, strictly below `v` for `0 < v`. -/
private theorem tanh_small {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2 ^ 13) :
    v - v ^ 3 * (6 / 10) ≤ Real.tanh v ∧ (0 < v → Real.tanh v < v) := by
  obtain ⟨hs, hc⟩ := hyp_taylor (v := v) (by rw [abs_of_nonneg h0]; linarith only [h1])
  rw [abs_of_nonneg h0] at hs hc
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hC := Real.cosh_pos v
  have hS : v ≤ Real.sinh v := Real.self_le_sinh_iff.2 h0
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hv4 : v ^ 4 ≤ v ^ 3 / 2 ^ 13 := by
    have : v ^ 4 = v ^ 3 * v := by ring
    rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hv3
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · rw [le_div_iff₀ hC]
    have ha : 0 ≤ v - v ^ 3 * (6 / 10) := by nlinarith only [hv2, h0]
    have hb := mul_le_mul_of_nonneg_left c2 ha
    have e : (v - v ^ 3 * (6 / 10)) * (1 + v ^ 2 / 2 + v ^ 3 / 4) =
        v - v ^ 3 / 10 + v ^ 4 / 4 - v ^ 5 * (3 / 10) - v ^ 6 * (3 / 20) := by ring
    have h5 : 0 ≤ v ^ 5 := by positivity
    have h6 : 0 ≤ v ^ 6 := by positivity
    nlinarith only [hb, e, hS, hv4, hv3, h5, h6]
  · intro hp
    rw [div_lt_iff₀ hC]
    have hb := mul_le_mul_of_nonneg_left c1 h0
    have e : v * (1 + v ^ 2 / 2 - v ^ 3 / 4) = v + v ^ 3 / 2 - v ^ 4 / 4 := by ring
    have h3 : 0 < v ^ 3 := by positivity
    nlinarith only [hb, e, s2, hv4, h3]

/-- A normal binary32 `v = M·s ≤ 2^-13`, `2^23 ≤ M < 2^24`: `tanh v ± b` round to `v`. -/
theorem tanh_small_normal {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24) {KB : ℤ} (hKB : -126 ≤ KB)
    (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13) : GoodT (M * 2 ^ ulpE KB) := by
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
  set v := (M : ℝ) * s with hvM
  have hv0 : 0 < v := by positivity
  obtain ⟨t1, t2⟩ := tanh_small hv0.le hv
  have t2 := t2 hv0
  set T := Real.tanh v
  have hT : 0 < T := tanh_pos_of_pos hv0
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  -- `0.6·v³ ≤ v·0.6/2^26`
  have hv3 : v ^ 3 * (6 / 10) ≤ v * (6 / 10) / 2 ^ 26 := by
    calc v ^ 3 * (6 / 10) = v * (6 / 10) * v ^ 2 := by ring
      _ ≤ v * (6 / 10) * (1 / 2 ^ 26) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = _ := by ring
  have hb : 36 / 2 ^ 53 * |T| ≤ v / 2 ^ 47 := by
    rw [abs_of_pos hT, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [t2, hT]
  have hb0 : 0 ≤ 36 / 2 ^ 53 * |T| := by positivity
  have hvb : v ≤ 2 ^ 24 * s - s := by simp only [v]; nlinarith only [hMr2, hs0]
  -- both ends lie within `s/4` of `v`
  have hn : ∀ z, (z = T - 36 / 2 ^ 53 * |T| ∨ z = T + 36 / 2 ^ 53 * |T|) → |z - v| < s / 4 := by
    intro z hz
    have h1 : v * (6 / 10) / 2 ^ 26 + v / 2 ^ 47 < s / 4 := by
      have : v * (6 / 10) / 2 ^ 26 + v / 2 ^ 47 = v * (6 / 10 / 2 ^ 26 + 1 / 2 ^ 47) := by ring
      rw [this]
      nlinarith only [hvb, hs0]
    rw [abs_lt]
    rcases hz with rfl | rfl <;> constructor <;> linarith only [t1, t2, hv3, hb, hb0, h1]
  have hbV : 36 / 2 ^ 53 * |T| ≤ T / 2 ^ 30 := by
    rw [abs_of_pos hT, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hT]
  unfold GoodT
  rcases lt_or_eq_of_le hM1 with hM | hM
  · -- `T` in the binade of `v`
    have hMr : (2 : ℝ) ^ 23 + 1 ≤ M := by
      have : 2 ^ 23 + 1 ≤ M := hM
      exact_mod_cast this
    refine good_of_near (KB := KB) (by omega) ?_ (by rw [hK1]; linarith only [t2, hvb, hs0])
      hb0 hbV (N := M) fun z hz => ?_
    · rw [hKs]
      have : 2 ^ 23 * s + s ≤ v := by simp only [v]; nlinarith only [hMr, hs0]
      have h2 : v * (6 / 10) / 2 ^ 26 ≤ s / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hvb, hs0]
      linarith only [t1, hv3, h2, this, hs0]
    · rw [← hs, ← hvM]
      have := hn z hz
      linarith only [this, hs0]
  · -- `v = 2^KB`: `T` just below it
    have hvK : v = 2 ^ KB := by rw [hKs, hvM, ← hM]; push_cast; ring
    have hKm : (2 : ℝ) ^ (KB - 1) = 2 ^ 22 * s := by
      rw [zpow_sub₀ (by norm_num), hKs]; norm_num; ring
    have hlo : (2 : ℝ) ^ (KB - 1) ≤ T := by
      rw [hKm]
      have h2 : v * (6 / 10) / 2 ^ 26 ≤ s := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith only [hvb, hs0]
      have : v = 2 ^ 23 * s := by rw [hvK, hKs]
      linarith only [t1, hv3, h2, this, hs0]
    rcases eq_or_lt_of_le hKB with hK | hK
    · -- `KB = -126`: the binade below is subnormal, with the same ulp
      have hu : ulpE (KB - 1) = ulpE KB := by unfold ulpE; omega
      refine good_of_near (KB := KB - 1) (by omega) hlo (by rw [sub_add_cancel, ← hvK]; exact t2)
        hb0 hbV (N := 2 ^ 23) fun z hz => ?_
      rw [hu, ← hs]
      have : ((2 ^ 23 : ℕ) : ℝ) * s = v := by rw [hvM, ← hM]
      rw [this]
      have := hn z hz
      linarith only [this, hs0]
    · have hu : (2 : ℝ) ^ ulpE (KB - 1) = s / 2 := by
        rw [hs, show ulpE (KB - 1) = ulpE KB - 1 by unfold ulpE; omega, zpow_sub₀ (by norm_num)]
        norm_num
      refine good_of_near (KB := KB - 1) (by omega) hlo (by rw [sub_add_cancel, ← hvK]; exact t2)
        hb0 hbV (N := 2 ^ 24) fun z hz => ?_
      rw [hu]
      have : ((2 ^ 24 : ℕ) : ℝ) * (s / 2) = v := by rw [hvM, ← hM]; push_cast; ring
      rw [this]
      have := hn z hz
      linarith only [this, hs0]

/-- A subnormal binary32 `v = F·2^-149`: `tanh v ± b` round to `v`. -/
theorem tanh_small_sub {F : ℕ} (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    GoodT (F * 2 ^ K) := by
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
  obtain ⟨t1, -⟩ := tanh_small hv0 (by linarith only [hv1])
  have t2 : Real.tanh v ≤ v := by
    rcases eq_or_lt_of_le hv0 with h | h
    · rw [← h, Real.tanh_zero]
    · exact ((tanh_small hv0 (by linarith only [hv1])).2 h).le
  have hT0 : 0 ≤ Real.tanh v := tanh_nonneg_of_nonneg hv0
  have hv3 : v ^ 3 * (6 / 10) ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 * (6 / 10) = v * v ^ 2 * (6 / 10) := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hb : 36 / 2 ^ 53 * |Real.tanh v| ≤ s / 2 ^ 8 := by
    rw [abs_of_nonneg hT0, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hT0, t2, hvs, hs0]
  have hb0 : 0 ≤ 36 / 2 ^ 53 * |Real.tanh v| := by positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold GoodT
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;> linarith only [t1, t2, hv3, hb, hb0, hs0]

end Mathri.Sinh.F32.CR
