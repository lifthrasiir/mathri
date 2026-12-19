/-
The finish of the binary32 `expm1f` tiers in binary32 arithmetic: from `s = 2^n` (`n ≠ 0`,
`|n| ≤ 126`) and `q ≈ e^ρ - 1` (`|ρ| ≤ 0.347`, `x = n·log 2 + ρ`),

    y = fma(q, s, s - 1)        with FMA (`em1FinF`)
    y = q·s + (s - 1)           without (`em1FinN`)

is within `Kfin·|e^x - 1| + 5η` of `e^x - 1 = s·e^ρ - 1`, for `q` within
`εq·|e^ρ - 1| + εa·e^ρ` of `e^ρ - 1`. The error of `q` grows in `s·(q - (e^ρ - 1))` by at most
`1.43` against `|e^x - 1|` (`εq`) and `3.5` (`εa`), the worst at `n = 1`, `ρ = -log 2/2`, where
`e^x - 1 = √2 - 1`; `s - 1` is exact for `|n| ≤ 24`, and from `25` on its rounding costs at most
`1.43·u·|e^x - 1|`. Without FMA `q·s` is exact for `n ≥ 0`, within `u·|e^x - 1| + η` for `n < 0`.
At `n = 0` (`s = 1`) `y = q` (`em1Fin0F`, `em1Fin0N`).

Nothing here depends on the base: `exp2m1f` and `exp10m1f` reduce to the same `ρ`.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

theorem one32_dec : Fin32 one32 ∧ val one32 = 1 := by
  have h := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at h; exact h

/-- The relative bound of the finish, for the kernel's `εq` and `εa`. -/
noncomputable def Kfin (εq εa : ℝ) : ℝ :=
  2 * u + (1 + u) * (143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u) + u ^ 2

/-! ## The real part -/

/-- `e^ρ` on `|ρ| ≤ 0.347`. -/
theorem exp_rng {ρ : ℝ} (h : |ρ| ≤ 347 / 1000) :
    7067 / 10000 ≤ Real.exp ρ ∧ Real.exp ρ ≤ 1415 / 1000 := by
  have h' := abs_le.1 h
  have hlo := Mathri.Real.exp_taylor5 (t := -347 / 1000) (by norm_num [abs_of_neg])
  have hhi := Mathri.Real.exp_taylor5 (t := 347 / 1000) (by norm_num [abs_of_pos])
  have hlo' := (abs_le.1 hlo).1
  have hhi' := (abs_le.1 hhi).2
  norm_num [abs_of_neg, abs_of_pos] at hlo' hhi'
  constructor
  · exact le_trans (by linarith only [hlo']) (Real.exp_le_exp.2 h'.1)
  · exact le_trans (Real.exp_le_exp.2 h'.2) (by linarith only [hhi'])

private theorem two_zpow_ge {n : ℤ} {k : ℕ} (h : (k : ℤ) ≤ n) : (2 : ℝ) ^ k ≤ 2 ^ n := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) h

private theorem two_zpow_le {n : ℤ} {k : ℕ} (h : n ≤ -(k : ℤ)) : (2 : ℝ) ^ n ≤ 1 / 2 ^ k := by
  rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) h

/-- The growth of the errors in `s·(q - (e^ρ - 1))` and `s - 1` against `|s·e^ρ - 1|`, and its
size, for `n ≠ 0`. -/
theorem em1_growth {n : ℤ} (hn0 : n ≠ 0) {ρ : ℝ} (hρ : |ρ| ≤ 347 / 1000) :
    (2 : ℝ) ^ n * |Real.exp ρ - 1| ≤ 143 / 100 * |2 ^ n * Real.exp ρ - 1| ∧
      (2 : ℝ) ^ n * Real.exp ρ ≤ 7 / 2 * |2 ^ n * Real.exp ρ - 1| ∧
      (25 ≤ |n| → |(2 : ℝ) ^ n - 1| ≤ 143 / 100 * |2 ^ n * Real.exp ρ - 1|) ∧
      29 / 100 ≤ |2 ^ n * Real.exp ρ - 1| := by
  obtain ⟨hE1, hE2⟩ := exp_rng hρ
  set E := Real.exp ρ with hEd
  set S := (2 : ℝ) ^ n with hSd
  have hS0 : 0 < S := by positivity
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · -- `n ≤ -1`: `s ≤ 1/2`
    have hS1 : S ≤ 1 / 2 := by
      have := two_zpow_le (n := n) (k := 1) (by omega); simpa using this
    have hSE : S * E ≤ 1415 / 2000 := by nlinarith
    have he : |S * E - 1| = 1 - S * E := by rw [abs_of_neg (by linarith)]; ring
    rw [he]
    have hE1' : |E - 1| ≤ 415 / 1000 := by rw [abs_le]; constructor <;> linarith
    refine ⟨?_, by linarith, fun h25 => ?_, by linarith⟩
    · have := mul_le_mul hS1 hE1' (abs_nonneg _) (by norm_num); linarith
    · have hn25 : n ≤ -25 := by
        rw [abs_of_neg hneg] at h25; omega
      have hS25 := two_zpow_le (n := n) (k := 25) (by omega)
      have hSE' : S * E ≤ 1 / 2 ^ 25 * (1415 / 1000) := mul_le_mul hS25 hE2 (by linarith)
        (by norm_num)
      rw [abs_of_neg (by linarith)]
      norm_num at hSE'; linarith
  · -- `n ≥ 1`: `s ≥ 2`
    have hS2 : 2 ≤ S := by
      have := two_zpow_ge (n := n) (k := 1) (by omega); simpa using this
    have hlow : S * (E - 1 / 2) ≤ S * E - 1 := by nlinarith
    have hpos' : 0 < S * (E - 1 / 2) := mul_pos hS0 (by linarith)
    have he : |S * E - 1| = S * E - 1 := abs_of_pos (by linarith)
    rw [he]
    refine ⟨?_, ?_, fun h25 => ?_, ?_⟩
    · have hE' : |E - 1| ≤ 143 / 100 * (E - 1 / 2) := by
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul_of_nonneg_left hE' hS0.le
      nlinarith
    · nlinarith
    · have hn25 : 25 ≤ n := by rw [abs_of_pos hpos] at h25; exact h25
      have hS25 := two_zpow_ge (n := n) (k := 25) (by omega)
      rw [abs_of_pos (by linarith)]
      have h1 : S * (7066 / 10000) ≤ S * E - 1 := by
        have : (1 : ℝ) ≤ S * (1 / 10000) := by norm_num at hS25; nlinarith
        nlinarith
      nlinarith
    · nlinarith

/-- **The finish in real arithmetic**: `Y` within `u·|Q·S + M| + η + X` of `Q·S + M`, with
`S = 2^n`, `M` the rounding of `S - 1` (exact for `|n| ≤ 24`), is within
`(u + (1 + u)·(1.43·εq + 3.5·εa + 1.43·u))·|S·e^ρ - 1| + 3η + X` of `S·e^ρ - 1`. -/
theorem em1Fin_real {n : ℤ} (hn0 : n ≠ 0) {ρ Q M Y εq εa X : ℝ} (hρ : |ρ| ≤ 347 / 1000)
    (hεq : 0 ≤ εq) (hεa : 0 ≤ εa)
    (hq : |Q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + εa * Real.exp ρ)
    (hM0 : |n| ≤ 24 → M = 2 ^ n - 1) (hM1 : |M - (2 ^ n - 1)| ≤ u * |(2 : ℝ) ^ n - 1| + η)
    (hY : |Y - (Q * 2 ^ n + M)| ≤ u * |Q * 2 ^ n + M| + η + X) :
    |Y - (2 ^ n * Real.exp ρ - 1)| ≤
      (u + (1 + u) * (143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u)) *
        |2 ^ n * Real.exp ρ - 1| + 3 * η + X := by
  obtain ⟨hF1, hF2, hF3, -⟩ := em1_growth hn0 hρ
  set E := Real.exp ρ with hEd
  set S := (2 : ℝ) ^ n with hSd
  set e := S * E - 1 with hed
  have hS0 : 0 < S := by positivity
  have hu : (0 : ℝ) ≤ u := by positivity
  have hη : (0 : ℝ) ≤ η := by positivity
  -- the rounding of `S - 1`
  have hB : |M - (S - 1)| ≤ 143 / 100 * u * |e| + η := by
    by_cases h24 : |n| ≤ 24
    · rw [hM0 h24, sub_self, abs_zero]; positivity
    · have := mul_le_mul_of_nonneg_left (hF3 (by omega)) hu
      lin
  -- `S·(Q - (E - 1))`
  have hSQ : S * |Q - (E - 1)| ≤ (143 / 100 * εq + 7 / 2 * εa) * |e| := by
    have h1 := mul_le_mul_of_nonneg_left hq hS0.le
    have h2 := mul_le_mul_of_nonneg_left hF1 hεq
    have h3 := mul_le_mul_of_nonneg_left hF2 hεa
    have e1 : S * (εq * |E - 1| + εa * E) = εq * (S * |E - 1|) + εa * (S * E) := by ring
    nlin
  set D := S * |Q - (E - 1)| + |M - (S - 1)| with hDd
  have hD : |Q * S + M - e| ≤ D := by
    have e1 : Q * S + M - e = S * (Q - (E - 1)) + (M - (S - 1)) := by rw [hed]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hS0]
  have hz : |Q * S + M| ≤ |e| + D := by
    have := abs_sub_abs_le_abs_sub (Q * S + M) e; linarith only [this, hD]
  have hDc : D ≤ (143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u) * |e| + η := by
    rw [hDd]; nlin
  have hc0 : 0 ≤ 143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u := by positivity
  calc |Y - e| ≤ |Y - (Q * S + M)| + |Q * S + M - e| := abs_sub_le _ _ _
    _ ≤ (u * |Q * S + M| + η + X) + D := add_le_add hY hD
    _ ≤ (u * (|e| + D) + η + X) + D := by gcongr
    _ = u * |e| + (1 + u) * D + η + X := by ring
    _ ≤ u * |e| + (1 + u) * ((143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u) * |e| + η) + η + X := by
        gcongr
    _ ≤ (u + (1 + u) * (143 / 100 * εq + 7 / 2 * εa + 143 / 100 * u)) * |e| + 3 * η + X := by
        have : u * η ≤ η := by
          have : u ≤ 1 := by rw [u_eq]; norm_num
          nlin
        nlin

/-! ## The binary32 finish -/

section
variable {q s : Binary32} {n : ℤ} {ρ εq εa : ℝ}

/-- `s - 1`: finite, the rounding of `2^n - 1`, exact for `|n| ≤ 24`. -/
private theorem sm1_spec (hn : |n| ≤ 126) (hsf : Fin32 s) (hsv : val s = 2 ^ n) :
    Fin32 (s - one32) ∧ (|n| ≤ 24 → val (s - one32) = 2 ^ n - 1) ∧
      |val (s - one32) - (2 ^ n - 1)| ≤ u * |(2 : ℝ) ^ n - 1| + η := by
  obtain ⟨h1f, h1v⟩ := one32_dec
  have hn' := abs_le.1 hn
  have hS : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have hS0 : (0 : ℝ) < 2 ^ n := by positivity
  have hf : Fin32 (s - one32) := sub_fin hsf h1f (by
    rw [hsv, h1v]
    calc |(2 : ℝ) ^ n - 1| ≤ 2 ^ n + 1 := by
          rw [abs_le]; constructor <;> lin
      _ ≤ 2 ^ (127 : ℤ) := by
          have : (2 : ℝ) ^ (126 : ℤ) + 1 ≤ 2 ^ (127 : ℤ) := by norm_num
          lin)
  have hv := sub_val hf
  rw [hsv, h1v] at hv
  refine ⟨hf, fun h24 => ?_, by rw [hv]; exact round_err _⟩
  rw [hv]
  refine roundAt_of_onGrid ?_
  have h24' := abs_le.1 h24
  rcases le_or_gt 0 n with h0 | h0
  · -- `2^n - 1`, an integer below `2^24`
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hk : k ≤ 24 := by omega
    have hg := onGrid_of_int_le ((2 : ℤ) ^ k - 1) 0 (by
      have : (2 : ℤ) ^ k ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) hk
      have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [abs_le]; constructor <;> omega) (by norm_num)
    push_cast at hg
    simpa using hg
  · -- `-(2^24 - 2^(24 + n))·2^-24`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk24 : k ≤ 24 := by omega
    have hg := onGrid_of_int_le (-((2 : ℤ) ^ 24 - 2 ^ (24 - k))) (-24) (by
      have : (2 : ℤ) ^ (24 - k) ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (1 : ℤ) ≤ 2 ^ (24 - k) := one_le_pow₀ (by norm_num)
      rw [abs_le]; constructor <;> omega) (by norm_num)
    have e : (((-((2 : ℤ) ^ 24 - 2 ^ (24 - k)) : ℤ) : ℝ) * 2 ^ (-24 : ℤ)) = 2 ^ n - 1 := by
      have e2 : (2 : ℤ) ^ 24 = 2 ^ (24 - k) * 2 ^ k := by
        rw [← pow_add]; congr 1; omega
      have e3 : (2 : ℝ) ^ (-24 : ℤ) = ((2 : ℝ) ^ (24 - k) * 2 ^ k)⁻¹ := by
        rw [← pow_add, Nat.sub_add_cancel hk24]; norm_num
      rw [e2, e3, hk, zpow_neg, zpow_natCast]
      push_cast
      field_simp
      ring
    rw [← e]; exact hg

/-- **The finish with FMA**, for `n ≠ 0`. -/
theorem em1FinF (hn0 : n ≠ 0) (hn : |n| ≤ 126) (hsf : Fin32 s) (hsv : val s = 2 ^ n)
    (hqf : Fin32 q) (hρ : |ρ| ≤ 347 / 1000) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 16) (hεa : 0 ≤ εa)
    (hεa1 : εa ≤ 1 / 16)
    (hq : |val q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + εa * Real.exp ρ) :
    Fin32 (ExecFloat.Binary.fma q s (s - one32)) ∧
      |val (ExecFloat.Binary.fma q s (s - one32)) - (2 ^ n * Real.exp ρ - 1)| ≤
        Kfin εq εa * |2 ^ n * Real.exp ρ - 1| + 5 * η := by
  obtain ⟨hmf, hm0, hm1⟩ := sm1_spec hn hsf hsv
  obtain ⟨hE1, hE2⟩ := exp_rng hρ
  have hn' := abs_le.1 hn
  have hS : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have hS0 : (0 : ℝ) < 2 ^ n := by positivity
  have hQ : |val q| ≤ 53 / 100 := by
    have h1 : |Real.exp ρ - 1| ≤ 415 / 1000 := by rw [abs_le]; constructor <;> lin
    have := abs_sub_abs_le_abs_sub (val q) (Real.exp ρ - 1)
    have h2 := mul_le_mul hεq1 h1 (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hεa1 hE2 (by lin) (by norm_num)
    lin
  have hM : |val (s - one32)| ≤ 101 / 100 * 2 ^ n + 2 := by
    have := abs_sub_abs_le_abs_sub (val (s - one32)) (2 ^ n - 1)
    have h1 : |(2 : ℝ) ^ n - 1| ≤ 2 ^ n + 1 := by rw [abs_le]; constructor <;> lin
    have hu1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hη1 : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have h2 := mul_le_mul hu1 h1 (abs_nonneg _) (by norm_num)
    lin
  have hyf : Fin32 (ExecFloat.Binary.fma q s (s - one32)) := fma_fin hqf hsf hmf (by
    rw [hsv]
    calc |val q * 2 ^ n + val (s - one32)| ≤ |val q| * 2 ^ n + (101 / 100 * 2 ^ n + 2) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hM)
          rw [abs_mul, abs_of_pos hS0]
      _ ≤ 53 / 100 * 2 ^ (126 : ℤ) + (101 / 100 * 2 ^ (126 : ℤ) + 2) := by gcongr
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  refine ⟨hyf, ?_⟩
  have hY := fma_err hyf
  rw [hsv] at hY
  have h := em1Fin_real hn0 hρ hεq hεa hq hm0 hm1 (X := 0) (by linarith only [hY])
  unfold Kfin
  have hu : (0 : ℝ) ≤ u := by positivity
  have hη : (0 : ℝ) ≤ η := by positivity
  have : 0 ≤ (u + u ^ 2) * |2 ^ n * Real.exp ρ - 1| := by positivity
  nlin

/-- **The finish without FMA**, for `n ≠ 0`: `q·s` is exact for `n > 0`. -/
theorem em1FinN (hn0 : n ≠ 0) (hn : |n| ≤ 126) (hsf : Fin32 s) (hsv : val s = 2 ^ n)
    (hqf : Fin32 q) (hρ : |ρ| ≤ 347 / 1000) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 16) (hεa : 0 ≤ εa)
    (hεa1 : εa ≤ 1 / 16)
    (hq : |val q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + εa * Real.exp ρ) :
    Fin32 (q * s + (s - one32)) ∧
      |val (q * s + (s - one32)) - (2 ^ n * Real.exp ρ - 1)| ≤
        Kfin εq εa * |2 ^ n * Real.exp ρ - 1| + 5 * η := by
  obtain ⟨hmf, hm0, hm1⟩ := sm1_spec hn hsf hsv
  obtain ⟨hE1, hE2⟩ := exp_rng hρ
  obtain ⟨-, -, -, he29⟩ := em1_growth hn0 hρ
  have hn' := abs_le.1 hn
  have hS : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have hS0 : (0 : ℝ) < 2 ^ n := by positivity
  have hu : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [u_eq]; norm_num
  have hη : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [η_eq]; norm_num
  have hQ' : |val q| ≤ 53 / 100 := by
    have h1 : |Real.exp ρ - 1| ≤ 415 / 1000 := by rw [abs_le]; constructor <;> lin
    have := abs_sub_abs_le_abs_sub (val q) (Real.exp ρ - 1)
    have h2 := mul_le_mul hεq1 h1 (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul hεa1 hE2 (by lin) (by norm_num)
    lin
  have hQ : |val q| ≤ 1 := by lin
  -- the product
  have hwf : Fin32 (q * s) := mul_fin hqf hsf (by
    rw [hsv, abs_mul, abs_of_pos hS0]
    calc |val q| * 2 ^ n ≤ 1 * 2 ^ (126 : ℤ) := by gcongr
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  set e := (2 : ℝ) ^ n * Real.exp ρ - 1 with hed
  have hw : |val (q * s) - val q * 2 ^ n| ≤ u * |e| + η := by
    rw [mul_val hwf, hsv]
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · refine (round_err _).trans ?_
      have hS1 : (2 : ℝ) ^ n ≤ 1 / 2 := by
        have : (2 : ℝ) ^ n ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at this; lin
      have : |val q * 2 ^ n| ≤ |e| := by
        rw [abs_mul, abs_of_pos hS0]
        have := mul_le_mul hQ' hS1 hS0.le (by norm_num)
        lin
      gcongr
    · obtain ⟨m, k, hm, hmb, hk⟩ := onGrid_val hqf
      have hg : OnGrid (val q * 2 ^ n) := ⟨m, k + n, by
        rw [hm, mul_assoc, ← zpow_add₀ (by norm_num)], hmb, by omega⟩
      rw [roundAt_of_onGrid hg, sub_self, abs_zero]; positivity
  -- the sum
  have hu3 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
  have hM : |val (s - one32)| ≤ 101 / 100 * 2 ^ n + 2 := by
    have := abs_sub_abs_le_abs_sub (val (s - one32)) (2 ^ n - 1)
    have h1 : |(2 : ℝ) ^ n - 1| ≤ 2 ^ n + 1 := by rw [abs_le]; constructor <;> lin
    have hη3 : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have h2 := mul_le_mul hu3 h1 (abs_nonneg _) (by norm_num)
    lin
  have hwabs : |val (q * s)| ≤ 6 / 10 * 2 ^ n := by
    rw [mul_val hwf, hsv]
    have := round_err (val q * 2 ^ n)
    have h1 : |val q * 2 ^ n| ≤ 53 / 100 * 2 ^ n := by
      rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_right hQ' hS0.le
    have := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val q * 2 ^ n)) (val q * 2 ^ n)
    have h2 : u * |val q * 2 ^ n| ≤ 1 / 1000 * (53 / 100 * 2 ^ n) := mul_le_mul hu3 h1
      (abs_nonneg _) (by norm_num)
    have h3 : η ≤ 1 / 100 * 2 ^ n := by
      have : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) hn'.1
      rw [η_eq]; norm_num at this ⊢; lin
    lin
  have hyf : Fin32 (q * s + (s - one32)) := add_fin hwf hmf (by
    calc |val (q * s) + val (s - one32)| ≤ 6 / 10 * 2 ^ n + (101 / 100 * 2 ^ n + 2) :=
          (abs_add_le _ _).trans (add_le_add hwabs hM)
      _ ≤ 6 / 10 * 2 ^ (126 : ℤ) + (101 / 100 * 2 ^ (126 : ℤ) + 2) := by gcongr
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  refine ⟨hyf, ?_⟩
  have hY : |val (q * s + (s - one32)) - (val (q * s) + val (s - one32))| ≤
      u * |val (q * s) + val (s - one32)| + η := by
    rw [add_val hyf]; exact round_err _
  set W := val (q * s)
  set M := val (s - one32)
  have hY' : |val (q * s + (s - one32)) - (val q * 2 ^ n + M)| ≤
      u * |val q * 2 ^ n + M| + η + (1 + u) * (u * |e| + η) := by
    have h1 : |W + M| ≤ |val q * 2 ^ n + M| + (u * |e| + η) := by
      have := abs_sub_abs_le_abs_sub (W + M) (val q * 2 ^ n + M)
      rw [show W + M - (val q * 2 ^ n + M) = W - val q * 2 ^ n by ring] at this
      lin
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    calc |val (q * s + (s - one32)) - (val q * 2 ^ n + M)|
        ≤ |val (q * s + (s - one32)) - (W + M)| + |W + M - (val q * 2 ^ n + M)| :=
          abs_sub_le _ _ _
      _ ≤ (u * |W + M| + η) + (u * |e| + η) := by
          refine add_le_add hY ?_
          rw [show W + M - (val q * 2 ^ n + M) = W - val q * 2 ^ n by ring]; exact hw
      _ ≤ _ := by nlin
  have h := em1Fin_real hn0 hρ hεq hεa hq hm0 hm1 hY'
  unfold Kfin
  have : u * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right hu1 hη
  nlin

/-- `s = 1`: `fma(q, 1, 1 - 1) = q`. -/
theorem em1Fin0F (hsf : Fin32 s) (hsv : val s = 1) (hqf : Fin32 q) (hq1 : |val q| ≤ 1) :
    Fin32 (ExecFloat.Binary.fma q s (s - one32)) ∧
      val (ExecFloat.Binary.fma q s (s - one32)) = val q := by
  obtain ⟨h1f, h1v⟩ := one32_dec
  have hmf : Fin32 (s - one32) := sub_fin hsf h1f (by rw [hsv, h1v]; norm_num)
  have hmv : val (s - one32) = 0 := by
    rw [sub_val hmf, hsv, h1v, sub_self]; exact roundAt_of_onGrid onGrid_zero
  have hyf : Fin32 (ExecFloat.Binary.fma q s (s - one32)) := fma_fin hqf hsf hmf (by
    rw [hsv, hmv, mul_one, add_zero]
    exact hq1.trans (by norm_num))
  refine ⟨hyf, ?_⟩
  rw [fma_val hyf, hsv, hmv, mul_one, add_zero, roundAt_of_onGrid (onGrid_val hqf)]

/-- `s = 1` without FMA: `q·1 + (1 - 1) = q`. -/
theorem em1Fin0N (hsf : Fin32 s) (hsv : val s = 1) (hqf : Fin32 q) (hq1 : |val q| ≤ 1) :
    Fin32 (q * s + (s - one32)) ∧ val (q * s + (s - one32)) = val q := by
  obtain ⟨h1f, h1v⟩ := one32_dec
  have hmf : Fin32 (s - one32) := sub_fin hsf h1f (by rw [hsv, h1v]; norm_num)
  have hmv : val (s - one32) = 0 := by
    rw [sub_val hmf, hsv, h1v, sub_self]; exact roundAt_of_onGrid onGrid_zero
  have hqb : |val q| ≤ (2 : ℝ) ^ (127 : ℤ) := hq1.trans (by norm_num)
  have hwf : Fin32 (q * s) := mul_fin hqf hsf (by rw [hsv, mul_one]; exact hqb)
  have hwv : val (q * s) = val q := by
    rw [mul_val hwf, hsv, mul_one, roundAt_of_onGrid (onGrid_val hqf)]
  have hyf : Fin32 (q * s + (s - one32)) := add_fin hwf hmf (by rw [hwv, hmv, add_zero]; exact hqb)
  refine ⟨hyf, ?_⟩
  rw [add_val hyf, hwv, hmv, add_zero, roundAt_of_onGrid (onGrid_val hqf)]

end

end Mathri.Expm1
