/-
The exponential of the accurate path of the correctly rounded binary64 `pow`, in fixed point
`2^256` (`paExp`): `2^256 + R` is within `19` units below `2^256·2^f`, `f = (Toff mod 2^256)/2^256`.

With `f = i0/64 + i1/4096 + u`, `u = v/2^256 < 2^-12`, every approximation is from below:

    π - 4 ≤ p ≤ π,  π = (2^u - 1)·2^256      (Horner: 2 units below per coefficient, 4 in all;
                                               the series cut after u^17: far below a unit)
    τ - 1 ≤ A0[i0] ≤ τ, τ = (2^(i0/64) - 1)·2^256, and A1[i1] likewise
    R1 within 5 units below (2^(i0/64 + i1/4096) - 1)·2^256 (`paComb`: 2a + 2b + 1)
    R within 19 units below (2^f - 1)·2^256
-/
module

public import Mathri.Pow.F64.CR.AccCheck
public import Mathri.Exp2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Pow

open Finset

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Products and Horner -/

private theorem paMul_le (a b : ℕ) : (paMul a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 256 := by
  unfold paMul
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (a * b) (2 ^ 256)

private theorem paMul_gt (a b : ℕ) : (a : ℝ) * b / 2 ^ 256 < paMul a b + 1 := by
  unfold paMul
  rw [div_lt_iff₀ (by positivity)]
  have := Nat.lt_div_mul_add (a := a * b) (show 0 < 2 ^ 256 by positivity)
  have h : a * b < (a * b / 2 ^ 256 + 1) * 2 ^ 256 := by rw [add_mul, one_mul]; exact this
  exact_mod_cast h

private theorem paHor_cons (v c : ℕ) (cs : List ℕ) : paHor v (c :: cs) = c + paMul v (paHor v cs) := by
  cases cs with
  | nil => simp [paHor, paMul]
  | cons => rfl

/-- **Horner, from below**: with coefficients within two units below `γ`, the scheme is within
four units below the polynomial (for `u = v/2^256 ≤ 1/4`). -/
private theorem paHor_bound {v : ℕ} (hv : (v : ℝ) / 2 ^ 256 ≤ 1 / 4) (γ : ℕ → ℝ) :
    ∀ (cs : List ℕ) (j0 : ℕ), (∀ i < cs.length, (cs.getD i 0 : ℝ) ≤ γ (j0 + i) ∧ γ (j0 + i) ≤ (cs.getD i 0 : ℝ) + 2) →
      (paHor v cs : ℝ) ≤ ∑ i ∈ range cs.length, γ (j0 + i) * ((v : ℝ) / 2 ^ 256) ^ i ∧
        ∑ i ∈ range cs.length, γ (j0 + i) * ((v : ℝ) / 2 ^ 256) ^ i ≤ (paHor v cs : ℝ) + 4
  | [], _, _ => by simp [paHor]
  | c :: cs, j0, h => by
    obtain ⟨ih1, ih2⟩ := paHor_bound hv γ cs (j0 + 1) (fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getD_cons_succ, show j0 + (i + 1) = j0 + 1 + i by omega] using this)
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    set u : ℝ := (v : ℝ) / 2 ^ 256 with hu
    have hsum : ∑ i ∈ range cs.length, γ (j0 + (i + 1)) * u ^ (i + 1) =
        u * ∑ i ∈ range cs.length, γ (j0 + 1 + i) * u ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j0 + (i + 1) = j0 + 1 + i by omega, pow_succ]; ring
    rw [paHor_cons, List.length_cons, sum_range_succ', hsum, pow_zero, mul_one, add_zero]
    have hm1 := paMul_le v (paHor v cs)
    have hm2 := paMul_gt v (paHor v cs)
    have e : (v : ℝ) * (paHor v cs) / 2 ^ 256 = u * paHor v cs := by rw [hu]; ring
    rw [e] at hm1 hm2
    have hu0 : 0 ≤ u := by positivity
    push_cast
    constructor
    · have := mul_le_mul_of_nonneg_left ih1 hu0
      linarith only [this, hm1, h0.1]
    · have := mul_le_mul_of_nonneg_left ih2 hu0
      have e2 : u * ((paHor v cs : ℝ) + 4) = u * paHor v cs + 4 * u := by ring
      linarith only [this, hm2, h0.2, e2, hv]

/-! ## The exponential -/

/-- The Taylor polynomial of degree 17 of the exponential, on `[0, 1/4096]`. -/
private theorem exp_taylor17 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 4096) :
    ∑ i ∈ range 18, y ^ i / i.factorial ≤ Real.exp y ∧
      Real.exp y ≤ ∑ i ∈ range 18, y ^ i / i.factorial + 1 / 2 ^ 260 := by
  refine ⟨Real.sum_le_exp_of_nonneg h0 18, ?_⟩
  have hb := Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; linarith) (n := 18) (by norm_num)
  rw [abs_of_nonneg h0] at hb
  have hy : y ^ 18 ≤ (1 / 4096) ^ 18 := pow_le_pow_left₀ h0 h1 18
  set c : ℝ := ((Nat.succ 18 : ℕ) : ℝ) / ((Nat.factorial 18 : ℕ) * (18 : ℕ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hk : ((1 : ℝ) / 4096) ^ 18 * c ≤ 1 / 2 ^ 260 := by
    rw [hc]; norm_num [Nat.factorial]
  have := (abs_le.1 hb).2
  have hm : y ^ 18 * c ≤ (1 / 4096) ^ 18 * c := mul_le_mul_of_nonneg_right hy hc0
  linarith only [this, hm, hk]

/-- **The polynomial**: `p = v·H/2^256` is within four units below `(2^u - 1)·2^256`, `u = v/2^256`,
for `v < 2^244`. -/
private theorem paP_spec {D : PAccData} (hD : paEOK D = true) {v : ℕ} (hv : v < 2 ^ 244) :
    (2 : ℝ) ^ 256 * ((2 : ℝ) ^ ((v : ℝ) / 2 ^ 256) - 1) - 4 ≤ paMul v (paHor v D.E) ∧
      (paMul v (paHor v D.E) : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ ((v : ℝ) / 2 ^ 256) - 1) := by
  set u : ℝ := (v : ℝ) / 2 ^ 256 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu12 : u ≤ 1 / 4096 := by
    rw [hu, div_le_iff₀ (by positivity)]
    have : (v : ℝ) ≤ 2 ^ 244 := by exact_mod_cast hv.le
    linarith only [this]
  set γ : ℕ → ℝ := fun j => Real.log 2 ^ j / j.factorial * 2 ^ 256 with hγ
  have hK : ∀ i < D.E.length, (D.E.getD i 0 : ℝ) ≤ γ (1 + i) ∧ γ (1 + i) ≤ D.E.getD i 0 + 2 := by
    intro i hi
    rw [paEOK_len hD] at hi
    have := paE_spec hD hi
    rwa [hγ, add_comm 1 i]
  obtain ⟨hH1, hH2⟩ := paHor_bound (v := v) (by linarith only [hu12, hu]) γ D.E 1 hK
  rw [paEOK_len hD] at hH1 hH2
  set H := paHor v D.E
  set S := ∑ i ∈ range 17, γ (1 + i) * u ^ i
  set y := u * Real.log 2 with hy
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : u * S = 2 ^ 256 * (∑ i ∈ range 18, y ^ i / i.factorial - 1) := by
    rw [sum_range_succ', mul_sum, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hγ, hy, add_comm 1 i, mul_pow, pow_succ u]
    ring
  obtain ⟨hT1, hT2⟩ := exp_taylor17 (y := y) (by positivity) (by
    rw [hy]
    have := mul_le_mul hu12 Mathri.Exp2.log2_lt.le hl0.le (by norm_num)
    linarith only [this])
  have he : (2 : ℝ) ^ u = Real.exp y := by rw [Mathri.Real.two_rpow_eq, hy]
  rw [he]
  have hm1 := paMul_le v H
  have hm2 := paMul_gt v H
  have e : (v : ℝ) * H / 2 ^ 256 = u * H := by rw [hu]; ring
  rw [e] at hm1 hm2
  have h1 := mul_le_mul_of_nonneg_left hH1 hu0
  have h2 := mul_le_mul_of_nonneg_left hH2 hu0
  have e2 : u * ((H : ℝ) + 4) = u * H + 4 * u := by ring
  have hs : (2 : ℝ) ^ 256 * (1 / 2 ^ 260) ≤ 1 := by norm_num
  constructor
  · nlinarith only [hm2, h2, e2, hS, hT2, hu12, hs]
  · linarith only [hm1, h1, hS, hT1]

/-! ## The kernel -/

/-- `t + p + t·p/2^256` from `τ - a ≤ t ≤ τ` and `π - b ≤ p ≤ π`: within `2a + 2b + 1` below
`τ + π + τ·π/2^256`. -/
private theorem paComb {t p : ℕ} {τ π a b : ℝ} (ht1 : τ - a ≤ t) (ht2 : (t : ℝ) ≤ τ) (hp1 : π - b ≤ p)
    (hp2 : (p : ℝ) ≤ π) (hτ : τ ≤ 2 ^ 256) (hπ : π ≤ 2 ^ 256) :
    τ + π + τ * π / 2 ^ 256 - (2 * a + 2 * b + 1) ≤ ((t + p + paMul t p : ℕ) : ℝ) ∧
      ((t + p + paMul t p : ℕ) : ℝ) ≤ τ + π + τ * π / 2 ^ 256 := by
  have hm1 := paMul_le t p
  have hm2 := paMul_gt t p
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hτ0 : 0 ≤ τ := ht0.trans ht2
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  have hup : (t : ℝ) * p ≤ τ * π := mul_le_mul ht2 hp2 hp0 hτ0
  have e1 : τ * (π - p) ≤ 2 ^ 256 * b := by
    have := mul_le_mul hτ (show π - p ≤ b by linarith only [hp1]) (by linarith only [hp2]) hS.le
    linarith only [this]
  have e2 : (p : ℝ) * (τ - t) ≤ 2 ^ 256 * a := by
    have := mul_le_mul (hp2.trans hπ) (show τ - t ≤ a by linarith only [ht1]) (by linarith only [ht2]) hS.le
    linarith only [this]
  have hlo : τ * π - t * p ≤ 2 ^ 256 * (a + b) := by
    have : τ * π - t * p = τ * (π - p) + p * (τ - t) := by ring
    linarith only [this, e1, e2]
  have d1 : (t : ℝ) * p / 2 ^ 256 ≤ τ * π / 2 ^ 256 := div_le_div_of_nonneg_right hup hS.le
  have d2 : τ * π / 2 ^ 256 - t * p / 2 ^ 256 ≤ a + b := by
    rw [← sub_div, div_le_iff₀ hS]; linarith only [hlo]
  push_cast
  constructor <;> linarith only [hm1, hm2, d1, d2, ht1, ht2, hp1, hp2]

/-- **The kernel**: `2^256 + R` is within 19 units below `2^256·2^f`,
`f = (Toff mod 2^256)/2^256`. -/
theorem paExp_spec {D : PAccData} (hD : PAccOK D) (Toff : ℕ) :
    (2 : ℝ) ^ 256 * (2 : ℝ) ^ (((Toff % 2 ^ 256 : ℕ) : ℝ) / 2 ^ 256) - 19 ≤ 2 ^ 256 + (paExp D Toff : ℝ) ∧
      2 ^ 256 + (paExp D Toff : ℝ) ≤ (2 : ℝ) ^ 256 * (2 : ℝ) ^ (((Toff % 2 ^ 256 : ℕ) : ℝ) / 2 ^ 256) := by
  unfold paExp
  simp only
  set f := Toff % 2 ^ 256 with hfd
  have hf : f < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  set v := f % 2 ^ 244 with hvd
  set i0 := f / 2 ^ 250 with hi0d
  set i1 := f / 2 ^ 244 % 64 with hi1d
  have hv : v < 2 ^ 244 := Nat.mod_lt _ (by positivity)
  have hi0 : i0 < 64 := by rw [hi0d, Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega
  have hi1 : i1 < 64 := Nat.mod_lt _ (by norm_num)
  have hfs : f = v + 2 ^ 244 * i1 + 2 ^ 250 * i0 := by omega
  set t0 := D.A0.getD i0 0
  set t1 := D.A1.getD i1 0
  set p := paMul v (paHor v D.E)
  obtain ⟨hA1, hA2⟩ := paA0_spec hD.a0 hi0
  obtain ⟨hB1, hB2⟩ := paA1_spec hD.a1 hi1
  obtain ⟨hp1, hp2⟩ := paP_spec hD.e hv
  set T0 := (2 : ℝ) ^ ((i0 : ℝ) / 64)
  set T1 := (2 : ℝ) ^ ((i1 : ℝ) / 4096)
  set P := (2 : ℝ) ^ ((v : ℝ) / 2 ^ 256)
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  have rp_bounds : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 / 64 → 1 ≤ (2 : ℝ) ^ q ∧ (2 : ℝ) ^ q ≤ 2 := by
    intro q hq0 hq1
    have h1 := Mathri.Real.two_rpow_le hq0
    have h2 := Mathri.Real.two_rpow_le (show q ≤ 1 by linarith only [hq1])
    rw [Real.rpow_zero] at h1; rw [Real.rpow_one] at h2
    exact ⟨h1, h2⟩
  obtain ⟨hT11, hT12⟩ := rp_bounds (q := (i1 : ℝ) / 4096) (by positivity) (by
    rw [div_le_iff₀ (by norm_num)]
    have : (i1 : ℝ) ≤ 64 := by exact_mod_cast hi1.le
    linarith only [this])
  have hT0b : 1 ≤ T0 ∧ T0 ≤ 2 := by
    have h1 := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i0 : ℝ) / 64 by positivity)
    have h2 := Mathri.Real.two_rpow_le (show (i0 : ℝ) / 64 ≤ 1 by
      rw [div_le_one (by norm_num)]; exact_mod_cast hi0.le)
    rw [Real.rpow_zero] at h1; rw [Real.rpow_one] at h2
    exact ⟨h1, h2⟩
  have hPb : 1 ≤ P ∧ P ≤ 2 := rp_bounds (by positivity) (by
    rw [div_le_iff₀ hS]
    have : (v : ℝ) ≤ 2 ^ 244 := by exact_mod_cast hv.le
    linarith only [this])
  -- `T0·T1 ≤ 2^(63/64 + 63/4096) < 2`
  have hT01 : T0 * T1 ≤ 2 := by
    have e : T0 * T1 = (2 : ℝ) ^ ((i0 : ℝ) / 64 + (i1 : ℝ) / 4096) := by
      rw [Mathri.Real.two_rpow_add]
    rw [e]
    have := Mathri.Real.two_rpow_le (show (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 ≤ 1 by
      have a1 : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
      have a2 : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
      linarith only [a1, a2])
    rwa [Real.rpow_one] at this
  obtain ⟨hR1a, hR1b⟩ := paComb (t := t0) (p := t1) (a := 1) (b := 1) (by linarith only [hA1]) hA2
    (by linarith only [hB1]) hB2 (by nlinarith only [hT0b.2, hS]) (by nlinarith only [hT12, hS])
  set R1 := t0 + t1 + paMul t0 t1
  set ρ1 : ℝ := 2 ^ 256 * (T0 * T1 - 1) with hρ1
  have eρ1 : (2 : ℝ) ^ 256 * (T0 - 1) + 2 ^ 256 * (T1 - 1) +
      2 ^ 256 * (T0 - 1) * (2 ^ 256 * (T1 - 1)) / 2 ^ 256 = ρ1 := by
    rw [hρ1]; field_simp; ring
  rw [eρ1] at hR1a hR1b
  have hρ1le : ρ1 ≤ 2 ^ 256 := by rw [hρ1]; nlinarith only [hT01, hS]
  obtain ⟨hRa, hRb⟩ := paComb (t := R1) (p := p) (a := 5) (b := 4) (by linarith only [hR1a]) hR1b
    hp1 hp2 hρ1le (by nlinarith only [hPb.2, hS])
  have hf' : (2 : ℝ) ^ (((v + 2 ^ 244 * i1 + 2 ^ 250 * i0 : ℕ) : ℝ) / 2 ^ 256) = T0 * T1 * P := by
    rw [← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add]
    congr 1
    push_cast
    ring
  rw [hfs, hf']
  have e : 2 ^ 256 * (T0 * T1 * P) = 2 ^ 256 + ρ1 + 2 ^ 256 * (P - 1) +
      ρ1 * (2 ^ 256 * (P - 1)) / 2 ^ 256 := by
    rw [hρ1]; field_simp; ring
  rw [e]
  constructor <;> linarith only [hRa, hRb]

end Mathri.Pow
