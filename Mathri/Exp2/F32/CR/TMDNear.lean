/-
The table-maker's dilemma of the binary32 `exp2`, input by input: what each region of
`Mathri.Exp2.F32.CR.Cert` says about `RN(2^x ± b(x))`.

* `Good v`: `2^v - b(v)` and `2^v + b(v)` round alike (the claim of `Mathri.TMD.Exp2fTMD`).
* `good_pos`, `good_neg`: `v = ±2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 25`, outside the excepted lanes.
* `good_frac`, `good_sub`: `v = n + t`, `t ∈ (0, 1)`, with normal and subnormal results.
* `good_int`, `good_tiny`: the integers and `|v| < 2^-25`, in closed form.
* `round_of_hard`: a hard case, from its lane checked with no margin.
-/
module

public import Mathri.F32.GeoReal
public import Mathri.Exp2.F32.CR.Cert

@[expose] public section

namespace Mathri.Exp2.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.Exp2fTMD` for an input `v` outside the hard cases. -/
def Good (v : ℝ) : Prop :=
  Model.roundAt fmt ((2 : ℝ) ^ v - exp2fB v) = Model.roundAt fmt ((2 : ℝ) ^ v + exp2fB v)

/-- The two ends of the interval around `2^v`. -/
def Ends (v z : ℝ) : Prop := z = (2 : ℝ) ^ v - exp2fB v ∨ z = (2 : ℝ) ^ v + exp2fB v

private theorem exp2fB_nonneg (v : ℝ) : 0 ≤ exp2fB v := by unfold exp2fB; positivity

/-! ## From a grid point to `Good` -/

/-- Both ends within less than half of `2^K` of `N·2^K`, below `2^(K+24)`, round to it. -/
private theorem good_of_grid {v : ℝ} {N : ℕ} {K : ℤ} (hK : -149 ≤ K)
    (hmul : ∀ z, Ends v z → ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K)
    (hnear : ∀ z, Ends v z → |z - N * 2 ^ K| < 2 ^ K / 2)
    (hup : (2 : ℝ) ^ v + exp2fB v < 2 ^ (K + 24) + 2 ^ K / 2) : Good v := by
  have hKp : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ K) := by
    apply onGrid_of_int_le _ _ _ hK
    have h1 := (abs_lt.1 (hnear _ (Or.inr rfl))).1
    have e : (2 : ℝ) ^ (K + 24) = 2 ^ 24 * 2 ^ K := by
      rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
    have h2 : (N : ℝ) * 2 ^ K < (2 ^ 24 + 1) * 2 ^ K := by
      rw [e] at hup; linarith only [h1, hup, hKp]
    have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right h2 hKp.le
    have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
    rw [Int.abs_natCast]; omega
  have e1 := roundAt_eq_of_near (hmul _ (Or.inl rfl)) hg (by push_cast; exact hnear _ (Or.inl rfl))
  have e2 := roundAt_eq_of_near (hmul _ (Or.inr rfl)) hg (by push_cast; exact hnear _ (Or.inr rfl))
  unfold Good; rw [e1, e2]

/-- Both ends in `[2^(K+23), 2^(K+25))` round to multiples of `2^K`. -/
private theorem mul_of_binade {v : ℝ} {K : ℤ} (hK : -148 ≤ K) (h1 : 2 ^ (K + 23) + exp2fB v ≤ (2 : ℝ) ^ v)
    (h2 : (2 : ℝ) ^ v + exp2fB v < 2 ^ (K + 25)) (z : ℝ) (hz : Ends v z) :
    ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
  have hb := exp2fB_nonneg v
  apply roundAt_mul_of_binade hK <;> rcases hz with rfl | rfl <;> linarith only [h1, h2, hb]

/-- A lane of a region, scaled by `2^n`: both ends are near one multiple of `2^(s-P+n)`. -/
private theorem near_scaled {R : Region} (h : R.OK) (hK3 : R.C.K = 3) (hM : R.C.M = 53) {j : ℕ}
    (hj : j < R.nb * 2 ^ R.cLo.length)
    (hexc : (j / 2 ^ R.cLo.length, j % 2 ^ R.cLo.length) ∉ R.exc) {v : ℝ} {n : ℤ}
    (hv : (2 : ℝ) ^ v = 2 ^ n * (R.A * R.ρ ^ j)) :
    ∃ N : ℕ, ∀ z, Ends v z →
      |z - N * 2 ^ ((R.C.s : ℤ) - R.C.P + n)| < 2 ^ ((R.C.s : ℤ) - R.C.P + n) / 2 := by
  have hn : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  set Y := R.A * R.ρ ^ j with hYd
  have hY : 0 ≤ Y := mul_nonneg R.A_nonneg (pow_nonneg R.ρ_nonneg _)
  obtain ⟨N, hN⟩ := Region.near h hj hexc (b := 3 / 2 ^ 53 * Y) (by positivity)
    (le_of_eq (by rw [hK3, hM, hYd]; norm_num))
  refine ⟨N, fun z hz => ?_⟩
  set S : ℤ := (R.C.s : ℤ) - R.C.P
  have hb : exp2fB v = 2 ^ n * (3 / 2 ^ 53 * Y) := by unfold exp2fB; rw [hv]; ring
  have hz' : |z / 2 ^ n - N * 2 ^ S| < 2 ^ S / 2 := by
    apply hN
    rcases hz with rfl | rfl
    · left; rw [hv, hb]; field_simp; ring
    · right; rw [hv, hb]; field_simp; ring
  have e : z - N * 2 ^ (S + n) = 2 ^ n * (z / 2 ^ n - N * 2 ^ S) := by
    rw [zpow_add₀ (by norm_num)]; field_simp
  rw [e, abs_mul, abs_of_pos hn, zpow_add₀ (by norm_num)]
  calc 2 ^ n * |z / 2 ^ n - N * 2 ^ S| < 2 ^ n * (2 ^ S / 2) := by gcongr
    _ = 2 ^ S * 2 ^ n / 2 := by ring

/-- **A region decides an input** whose `2^v` is `2^n` times one of its lanes. -/
private theorem good_of_region {R : Region} (h : R.OK) (hK3 : R.C.K = 3) (hM : R.C.M = 53) {j : ℕ}
    (hj : j < R.nb * 2 ^ R.cLo.length)
    (hexc : (j / 2 ^ R.cLo.length, j % 2 ^ R.cLo.length) ∉ R.exc) {v : ℝ} {n : ℤ}
    (hv : (2 : ℝ) ^ v = 2 ^ n * (R.A * R.ρ ^ j)) {K : ℤ} (hKd : K = (R.C.s : ℤ) - R.C.P + n)
    (hK : -149 ≤ K) (hmul : ∀ z, Ends v z → ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K)
    (hup : (2 : ℝ) ^ v + exp2fB v < 2 ^ (K + 24) + 2 ^ K / 2) : Good v := by
  obtain ⟨N, hN⟩ := near_scaled h hK3 hM hj hexc hv
  subst hKd
  exact good_of_grid hK hmul hN hup

/-! ## Powers of two -/

private theorem one_add_le_two_rpow {t : ℝ} (ht : 0 ≤ t) : 1 + t / 2 ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 := Real.add_one_le_exp (Real.log 2 * t)
  have h2 : 1 / 2 * t ≤ Real.log 2 * t :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_gt_d9]) ht
  linarith only [h1, h2]

private theorem two_rpow_lt_two {t : ℝ} (ht : t < 1) : (2 : ℝ) ^ t < 2 := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  rwa [Real.rpow_one] at this

private theorem two_rpow_lt_one {t : ℝ} (ht : t < 0) : (2 : ℝ) ^ t < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht

private theorem encBase_true : encBase true = 2 := by simp [encBase]

private theorem encBase_false : encBase false = 1 / 2 := by simp [encBase]

private theorem half_rpow (c : ℝ) : (1 / 2 : ℝ) ^ c = 2 ^ (-c) := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]

private theorem two_rpow_pow (a : ℝ) (j : ℕ) : ((2 : ℝ) ^ a) ^ j = 2 ^ (a * j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-! ## The binades of `2^x` near 1 -/

private theorem pos_val {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) : 1 / 2 ^ 25 ≤ v ∧ v < 1 := by
  have hD : (2 : ℝ) ^ 24 ≤ 2 ^ (23 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hD' : (2 : ℝ) ^ (23 + k) ≤ 2 ^ 48 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : ((2 ^ 23 + j : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + j < 2 ^ 24)
  have hn' : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + j : ℕ) : ℝ) := by push_cast; linarith only [j.cast_nonneg (α := ℝ)]
  rw [hv]
  constructor
  · have h48 : (1 : ℝ) / 2 ^ 25 * 2 ^ (23 + k) ≤ 2 ^ 23 :=
      calc (1 : ℝ) / 2 ^ 25 * 2 ^ (23 + k) ≤ 1 / 2 ^ 25 * 2 ^ 48 := by gcongr
        _ = 2 ^ 23 := by norm_num
    rw [le_div_iff₀ (by positivity)]; exact le_trans h48 hn'
  · rw [div_lt_one (by positivity)]; linarith only [hD, hn]

private theorem neg_val {k j : ℕ} (hk1 : 1 ≤ k) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) : -1 + 1 / 2 ^ 24 ≤ v ∧ v < 0 := by
  have hD : (2 : ℝ) ^ 24 ≤ 2 ^ (23 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : ((2 ^ 23 + j : ℕ) : ℝ) + 1 ≤ 2 ^ 24 := by
    have : 2 ^ 23 + j + 1 ≤ 2 ^ 24 := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 ^ (23 + k) := by positivity
  rw [hv]
  constructor
  · have : ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k) ≤ 1 - 1 / 2 ^ 24 := by
      rw [div_le_iff₀ hpos]
      have := mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
      have h24 : (1 - 1 / 2 ^ 24 : ℝ) * 2 ^ 24 = 2 ^ 24 - 1 := by norm_num
      refine le_trans ?_ this
      rw [h24]; linarith only [hn]
    linarith only [this]
  · have : (0 : ℝ) < ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k) := by positivity
    linarith only [this]

private theorem pos_two_rpow {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) :
    (2 : ℝ) ^ v = (Cert.pos k).A * (Cert.pos k).ρ ^ j := by
  obtain ⟨-, -, hup, hs0, hsa, -⟩ := Cert.pos_spec k hk1 hk
  simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true]
  rw [two_rpow_pow, ← Real.rpow_add (by norm_num), hv]
  congr 1; push_cast; rw [pow_add]; field_simp; ring

private theorem neg_two_rpow {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) :
    (2 : ℝ) ^ v = (Cert.neg k).A * (Cert.neg k).ρ ^ j := by
  obtain ⟨-, -, hup, hs0, hsa, -⟩ := Cert.neg_spec k hk1 hk
  simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_false, half_rpow]
  rw [two_rpow_pow, ← Real.rpow_add (by norm_num), hv]
  congr 1; push_cast; rw [pow_add]; field_simp; ring

/-- `x = 2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 25`, `2^x ∈ (1, 2)`, outside the excepted lanes. -/
theorem good_pos {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) (hj : j < 2 ^ 23)
    (hexc : (j / 2 ^ 16, j % 2 ^ 16) ∉ (Cert.pos k).exc) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) : Good v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, -⟩ := Cert.pos_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := pos_val hk1 hk hj hv
  have hval : (2 : ℝ) ^ v = 2 ^ (0 : ℤ) * ((Cert.pos k).A * (Cert.pos k).ρ ^ j) := by
    rw [zpow_zero, one_mul]; exact pos_two_rpow hk1 hk hv
  have hb : exp2fB v = 3 / 2 ^ 53 * (2 : ℝ) ^ v := rfl
  have hlo := one_add_le_two_rpow (le_trans (by positivity) hv1)
  have hhi := two_rpow_lt_two hv2
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen]; exact hexc) hval (K := -23) (by rw [hC]; norm_num) (by norm_num)
  · apply mul_of_binade (by norm_num) <;> norm_num <;> rw [hb] <;>
      linarith only [hlo, hhi, hv1]
  · norm_num; rw [hb]; linarith only [hhi]

/-- `x = -2^-k·(1 + j·2^-23)`, `1 ≤ k ≤ 25`, `2^x ∈ (1/2, 1)`, outside the excepted lanes. -/
theorem good_neg {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) (hj : j < 2 ^ 23)
    (hexc : (j / 2 ^ 16, j % 2 ^ 16) ∉ (Cert.neg k).exc) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) : Good v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, -⟩ := Cert.neg_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := neg_val hk1 hj hv
  have hval : (2 : ℝ) ^ v = 2 ^ (0 : ℤ) * ((Cert.neg k).A * (Cert.neg k).ρ ^ j) := by
    rw [zpow_zero, one_mul]; exact neg_two_rpow hk1 hk hv
  have hb : exp2fB v = 3 / 2 ^ 53 * (2 : ℝ) ^ v := rfl
  have hlo : 1 / 2 + 1 / 2 ^ 26 ≤ (2 : ℝ) ^ v := by
    have h1 := one_add_le_two_rpow (t := v + 1) (by linarith only [hv1])
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
    linarith only [h1, hv1]
  have hhi := two_rpow_lt_one hv2
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen]; exact hexc) hval (K := -24) (by rw [hC]; norm_num) (by norm_num)
  · apply mul_of_binade (by norm_num) <;> norm_num <;> rw [hb] <;> linarith only [hlo, hhi]
  · norm_num; rw [hb]; linarith only [hhi]

/-! ## `x = n + t` -/

/-- `2^(n + j/2^q) = 2^n·ρ^j`, `ρ = 2^(1/2^q)`. -/
private theorem two_rpow_int_add (n : ℤ) (j q : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) + j / 2 ^ q) = 2 ^ n * (2 ^ ((1 : ℝ) / 2 ^ q)) ^ j := by
  rw [Real.rpow_add (by norm_num), Real.rpow_intCast, two_rpow_pow]
  congr 2; ring

/-- The ends of `2^n·T`, `T = 2^t ∈ [1 + 2^-24, 2)`. -/
private theorem scaled_ends {n : ℤ} {T v : ℝ} (hv : (2 : ℝ) ^ v = 2 ^ n * T) :
    (2 : ℝ) ^ v + exp2fB v = 2 ^ n * (T * (1 + 3 / 2 ^ 53)) ∧
      (2 : ℝ) ^ v - exp2fB v = 2 ^ n * (T * (1 - 3 / 2 ^ 53)) := by
  unfold exp2fB; rw [hv]; constructor <;> ring

/-- `x = n + j·2^-23`, `-126 ≤ n ≤ 127`, `0 < j < 2^23`. -/
theorem good_frac {n : ℤ} {j : ℕ} (hn1 : -126 ≤ n) (hj1 : 1 ≤ j) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = n + (j : ℝ) / 2 ^ 23) : Good v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, hexc⟩ := Cert.frac_spec
  set R := Cert.Frac.region
  have hval : (2 : ℝ) ^ v = 2 ^ n * (R.A * R.ρ ^ j) := by
    simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true, one_mul]
    rw [hv, two_rpow_int_add]
  set T := (2 : ℝ) ^ ((j : ℝ) / 2 ^ 23)
  have hT : R.A * R.ρ ^ j = T := by
    simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true, one_mul, T]
    rw [two_rpow_pow]; congr 1; ring
  rw [hT] at hval
  have ht0 : (1 : ℝ) / 2 ^ 23 ≤ (j : ℝ) / 2 ^ 23 := by
    gcongr; exact_mod_cast hj1
  have ht1 : (j : ℝ) / 2 ^ 23 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hj
  have hlo : 1 + 1 / 2 ^ 24 ≤ T := by
    have h := one_add_le_two_rpow (le_trans (by positivity) ht0)
    show 1 + 1 / 2 ^ 24 ≤ (2 : ℝ) ^ ((j : ℝ) / 2 ^ 23)
    linarith only [h, ht0]
  have hhi : T < 2 := two_rpow_lt_two ht1
  obtain ⟨e1, e2⟩ := scaled_ends hval
  have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  have hz : ∀ k : ℤ, (2 : ℝ) ^ (n - 23 + k) = 2 ^ n * 2 ^ (k - 23) := fun k => by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen, hexc]; simp only [List.mem_singleton, Prod.mk.injEq]; omega) (by rwa [hT])
    (K := n - 23) (by rw [hC]; push_cast; ring) (by omega)
  · rcases lt_or_eq_of_le hn1 with hn | hn
    · apply mul_of_binade (by omega)
      · rw [hz]; norm_num
        have : 2 ^ n * 1 ≤ 2 ^ n * (T * (1 - 3 / 2 ^ 53)) := by
          gcongr; linarith only [hlo, hhi]
        linarith only [this, e2]
      · rw [hz, e1]; norm_num; gcongr; linarith only [hhi]
    · intro z _; exact roundAt_mul_of_le z (by omega)
  · rw [hz, show n - 23 = n - 23 + 0 by ring, hz, e1]
    have : 2 ^ n * (T * (1 + 3 / 2 ^ 53)) < 2 ^ n * (2 ^ ((24 : ℤ) - 23) + 2 ^ ((0 : ℤ) - 23) / 2) := by
      gcongr; norm_num; linarith only [hhi]
    linarith only [this]

-- The linter recurses too deeply on this proof term.
set_option linter.constructorNameAsVariable false in
/-- `x = -m + j·2^-17`, `127 ≤ m ≤ 150`, `0 < j < 2^17`: results below `2^-126`. -/
theorem good_sub {m j : ℕ} (hm1 : 127 ≤ m) (hm2 : m ≤ 150) (hj1 : 1 ≤ j) (hj : j < 2 ^ 17)
    {v : ℝ} (hv : v = -(m : ℤ) + (j : ℝ) / 2 ^ 17) : Good v := by
  obtain ⟨hok, hC, hup, hs0, hsa, hlen, hnb, hexc⟩ := Cert.sub_spec m hm1 hm2
  set R := Cert.Sub.region m
  set T := (2 : ℝ) ^ ((j : ℝ) / 2 ^ 17)
  have hT : R.A * R.ρ ^ j = T := by
    simp only [Region.A, Region.ρ, hsa, hup, hs0, encBase_true, one_mul, T]
    rw [two_rpow_pow]; congr 1; ring
  have hv' : v = ((-(m : ℤ) : ℤ) : ℝ) + (j : ℝ) / 2 ^ 17 := by rw [hv]; push_cast; ring
  have hval : (2 : ℝ) ^ v = 2 ^ (-(m : ℤ)) * T := by
    rw [hv', two_rpow_int_add, two_rpow_pow]; congr 2; ring
  have ht1 : (j : ℝ) / 2 ^ 17 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hj
  have hhi : T < 2 := two_rpow_lt_two ht1
  obtain ⟨e1, -⟩ := scaled_ends hval
  have hp : (2 : ℝ) ^ (-(m : ℤ)) ≤ 2 ^ (-127 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp0 : (0 : ℝ) < 2 ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
  apply good_of_region hok (by rw [hC]) (by rw [hC]) (by rw [hnb, hlen]; omega)
    (by rw [hlen, hexc]; simp only [List.mem_singleton, Prod.mk.injEq]; omega) (by rwa [hT])
    (K := -149) (by rw [hC]; push_cast [Nat.cast_sub (by omega : 149 ≤ 96 + m)]; ring) le_rfl
  · intro z _; exact roundAt_mul_of_le z le_rfl
  · rw [e1]
    have hT0 : (0 : ℝ) < T := Real.rpow_pos_of_pos (by norm_num) _
    have e : (2 : ℝ) ^ (-149 + 24 : ℤ) = 2 ^ (-127 : ℤ) * 4 := by
      rw [show (-149 + 24 : ℤ) = -127 + 2 by norm_num, zpow_add₀ two_ne_zero]; congr 1; norm_num
    have ha : (0 : ℝ) < 2 ^ (-127 : ℤ) := by positivity
    have h3 : (0 : ℝ) < 2 ^ (-149 : ℤ) / 2 := by positivity
    rw [e]
    generalize (2 : ℝ) ^ (-127 : ℤ) = a at hp ha ⊢
    generalize (2 : ℝ) ^ (-149 : ℤ) / 2 = c at h3 ⊢
    have h1 : 2 ^ (-(m : ℤ)) * (T * (1 + 3 / 2 ^ 53)) ≤ a * (T * (1 + 3 / 2 ^ 53)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have h2 : a * (T * (1 + 3 / 2 ^ 53)) < a * 4 :=
      mul_lt_mul_of_pos_left (by linarith only [hhi]) ha
    linarith only [h1, h2, h3]

/-! ## Closed forms -/

-- The linter recurses too deeply on this proof term.
set_option linter.constructorNameAsVariable false in
/-- The integers `-149 ≤ n ≤ 127`: `2^n` is on the grid. -/
theorem good_int {n : ℤ} (h1 : -149 ≤ n) (h2 : n ≤ 127) {v : ℝ} (hv : v = n) : Good v := by
  have hval : (2 : ℝ) ^ v = 2 ^ n := by rw [hv, Real.rpow_intCast]
  have hb : exp2fB v = 3 / 2 ^ 53 * 2 ^ n := by unfold exp2fB; rw [hval]
  have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  have hz : ∀ k : ℤ, (2 : ℝ) ^ (n + k) = 2 ^ n * 2 ^ k := fun k => zpow_add₀ (by norm_num) n k
  rcases le_or_gt (-124) n with hn | hn
  · apply good_of_grid (N := 2 ^ 24) (K := n - 24) (by omega)
    · apply mul_of_binade (by omega)
      · rw [hval, hb, show n - 24 + 23 = n + -1 by ring, hz]; norm_num
        linarith only [hp]
      · rw [hval, hb, show n - 24 + 25 = n + 1 by ring, hz]; norm_num
        linarith only [hp]
    · intro z hz'
      have e : (((2 ^ 24 : ℕ) : ℝ)) * 2 ^ (n - 24) = 2 ^ n := by
        rw [show n - 24 = n + -24 by ring, hz]; norm_num; ring
      rw [e, show n - 24 = n + -24 by ring, hz]
      rcases hz' with rfl | rfl <;> rw [hval, hb] <;>
        rw [abs_lt] <;> norm_num <;> constructor <;> nlinarith [hp]
    · rw [hval, hb, show n - 24 + 24 = n by ring, show n - 24 = n + -24 by ring, hz]
      norm_num; linarith only [hp]
  · apply good_of_grid (N := 2 ^ (n + 149).toNat) (K := -149) le_rfl
    · intro z _; exact roundAt_mul_of_le z le_rfl
    · intro z hz'
      have e : (((2 ^ (n + 149).toNat : ℕ) : ℝ)) * 2 ^ (-149 : ℤ) = 2 ^ n := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have hb' : exp2fB v < 2 ^ (-149 : ℤ) / 2 := by
        rw [hb, show (-149 : ℤ) = -125 + -24 by norm_num, zpow_add₀ (by norm_num)]
        have : (2 : ℝ) ^ n ≤ 2 ^ (-125 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have ha : (0 : ℝ) < 2 ^ (-125 : ℤ) := by positivity
        generalize (2 : ℝ) ^ (-125 : ℤ) = a at this ha ⊢
        norm_num; linarith only [this, ha]
      have hb0 := exp2fB_nonneg v
      rw [e]
      generalize (2 : ℝ) ^ (-149 : ℤ) / 2 = c at hb' ⊢
      rcases hz' with rfl | rfl <;> rw [hval] <;> rw [abs_lt] <;> constructor <;>
        linarith only [hb', hb0]
    · have : (2 : ℝ) ^ n ≤ 2 ^ (-125 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have ha : (0 : ℝ) < 2 ^ (-125 : ℤ) := by positivity
      rw [hval, hb, show (-149 + 24 : ℤ) = -125 by norm_num,
        show (-149 : ℤ) = -125 + -24 by norm_num, zpow_add₀ (by norm_num)]
      generalize (2 : ℝ) ^ (-125 : ℤ) = a at this ha ⊢
      norm_num; linarith only [this, ha]

/-- `|x| < 2^-25`: both ends round to 1. -/
theorem good_tiny {v : ℝ} (hv : |v| < 1 / 2 ^ 25) : Good v := by
  set u := Real.log 2 * v
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have hu : |u| ≤ 7 / 10 * (1 / 2 ^ 25) := by
    rw [abs_mul, abs_of_pos (by linarith only [hl0])]
    have := mul_le_mul (by linarith only [hl1] : Real.log 2 ≤ 7 / 10) hv.le (abs_nonneg _)
      (by norm_num)
    linarith only [this]
  have he := Real.abs_exp_sub_one_sub_id_le (x := u) (by linarith only [hu])
  have hval : (2 : ℝ) ^ v = Real.exp u := by rw [Real.rpow_def_of_pos (by norm_num)]
  have hu2 : u ^ 2 ≤ |u| * (1 / 2 ^ 25) := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (abs_nonneg _)
  have hclose : |(2 : ℝ) ^ v - 1| ≤ 71 / 100 * (1 / 2 ^ 25) := by
    rw [hval]
    have : |Real.exp u - 1| ≤ |Real.exp u - 1 - u| + |u| := by
      have := abs_add_le (Real.exp u - 1 - u) u; simpa using this
    linarith only [this, he, hu, hu2, abs_nonneg u]
  have hc := abs_le.1 hclose
  have hb : exp2fB v = 3 / 2 ^ 53 * (2 : ℝ) ^ v := rfl
  apply good_of_grid (N := 2 ^ 24) (K := -24) (by norm_num)
  · apply mul_of_binade (by norm_num) <;> norm_num <;> rw [hb] <;> linarith only [hc]
  · intro z hz
    have e : (((2 ^ 24 : ℕ) : ℝ)) * 2 ^ (-24 : ℤ) = 1 := by norm_num
    rw [e]
    rcases hz with rfl | rfl <;> rw [hb] <;> rw [abs_lt] <;> norm_num <;> constructor <;>
      linarith only [hc]
  · rw [hb]; norm_num; linarith only [hc]

/-! ## Hard cases -/

/-- A lane checked with no margin rounds to its grid point. -/
private theorem round_of_hard {R : Region} (h : R.OK) {j : ℕ} {v : ℝ} (hv : (2 : ℝ) ^ v = R.A * R.ρ ^ j)
    {N : ℕ} (hh : R.hardOK j N = true) {K : ℤ} (hK : K = (R.C.s : ℤ) - R.C.P) (hK1 : -148 ≤ K) (h1 : (2 : ℝ) ^ (K + 23) ≤ 2 ^ v)
    (h2 : (2 : ℝ) ^ v < 2 ^ (K + 25)) (hN24 : N ≤ 2 ^ 24) :
    Model.roundAt fmt ((2 : ℝ) ^ v) = N * 2 ^ K := by
  simp only [Region.hardOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨hsep, hN⟩ := hh
  obtain ⟨e1, e2⟩ := Region.enc h j
  have near := sep_near hsep h.s1 e1 e2 le_rfl (by simp) (z := (2 : ℝ) ^ v)
    (Or.inl (by rw [hv]; ring))
  have hg := onGrid_of_int_le N K (by rw [Int.abs_natCast]; exact_mod_cast hN24) (by omega)
  have := roundAt_eq_of_near (roundAt_mul_of_binade hK1 h1 h2) hg
    (by rw [hK, ← hN]; push_cast; exact near)
  rw [this]; push_cast; ring

/-- A hard case among `x = 2^-k·(1 + j·2^-23)`. -/
theorem round_pos_hard {k j N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = ((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k)) (hh : (Cert.pos k).hardOK j N = true)
    (hN : N ≤ 2 ^ 24) : Model.roundAt fmt ((2 : ℝ) ^ v) = N * 2 ^ (-23 : ℤ) := by
  obtain ⟨hok, hC, -⟩ := Cert.pos_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := pos_val hk1 hk hj hv
  have hlo := one_add_le_two_rpow (le_trans (by positivity) hv1)
  have hhi := two_rpow_lt_two hv2
  apply round_of_hard hok (pos_two_rpow hk1 hk hv) hh (by rw [hC]; norm_num) (by norm_num) _ _ hN
  · norm_num; linarith only [hlo, hv1]
  · norm_num; linarith only [hhi]

/-- A hard case among `x = -2^-k·(1 + j·2^-23)`. -/
theorem round_neg_hard {k j N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 25) (hj : j < 2 ^ 23) {v : ℝ}
    (hv : v = -(((2 ^ 23 + j : ℕ) : ℝ) / 2 ^ (23 + k))) (hh : (Cert.neg k).hardOK j N = true)
    (hN : N ≤ 2 ^ 24) : Model.roundAt fmt ((2 : ℝ) ^ v) = N * 2 ^ (-24 : ℤ) := by
  obtain ⟨hok, hC, -⟩ := Cert.neg_spec k hk1 hk
  obtain ⟨hv1, hv2⟩ := neg_val hk1 hj hv
  have hlo : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ v :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hv1])
  have hhi := two_rpow_lt_one hv2
  apply round_of_hard hok (neg_two_rpow hk1 hk hv) hh (by rw [hC]; norm_num) (by norm_num) _ _ hN
  · rw [Real.rpow_neg_one] at hlo; norm_num; linarith only [hlo]
  · norm_num; linarith only [hhi]

end Mathri.Exp2.F32.CR
