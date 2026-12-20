/-
The integer Newton step of the binary64 `cbrt_cr`, on integers and reals alone. For
`M ∈ [2^52, 2^55)` let `B = ∛(M·2^107)` (`bigB`, in `[2^53, 2^54)`: `∛m·2^53` for `m = M·2^-52`)
and let `R` be an integer within `32` of `B`. Then:

* `D = R³ - M·2^107` (`dD`) is below `2^115` in magnitude (`dD_lt`);
* with `h = ⌊D/2^82⌋`, `Qs` the top 30 bits of `qd ≈ 2^106/(3R²)` (scaled by `κ = 2^-sh`:
  `Qs·κ ≤ qd·2^6 < Qs·κ + κ`, `κ ≤ qd·2^-23`), `Wk = -⌊h·Qs/2^sh⌋` is within `128` of
  `W = (B - R)·2^30` (`wk_near`), and `|h·Qs| < 2^63` (`prod_lt`);
* `n = ⌊(Wk + 2^29)/2^30⌋` and `fr = Wk - n·2^30` (`stage`): `b = R + n` is within `1` of `B`,
  and `fr ≥ 256` (`fr < -256`) gives `B > b` (`B < b`);
* for an integer `b` within `1` of `B`, `b³ - M·2^107` is below `2^111` in magnitude and has the
  sign of `b - B` (`side`).
-/
module

public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Real (cbrt cbrt_pow3)

/-- `B = ∛(M·2^107)`. -/
noncomputable def bigB (M : ℕ) : ℝ := cbrt ((M : ℝ) * 2 ^ 107)

/-- `R³ - M·2^107`. -/
def dD (M R : ℕ) : ℤ := (R : ℤ) ^ 3 - (M : ℤ) * 2 ^ 107

theorem bigB_cube (M : ℕ) : bigB M ^ 3 = (M : ℝ) * 2 ^ 107 := cbrt_pow3 _

theorem bigB_bounds {M : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55) :
    2 ^ 53 ≤ bigB M ∧ bigB M < 2 ^ 54 := by
  have h1' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast h1
  have h2' : (M : ℝ) < 2 ^ 55 := by exact_mod_cast h2
  unfold bigB
  constructor
  · rw [show (2 : ℝ) ^ 53 = cbrt ((2 ^ 53) ^ 3) from (Mathri.Real.cbrt_eq_of_pow3 rfl).symm]
    exact Mathri.Real.cbrt_le_cbrt (by nlinarith only [h1'])
  · rw [Mathri.Real.cbrt_lt_iff]; nlinarith only [h2']

/-- `D = e·(3B² + 3Be + e²)` for `e = R - B`. -/
theorem dD_eq (M R : ℕ) :
    (dD M R : ℝ) = ((R : ℝ) - bigB M) * (3 * bigB M ^ 2 + 3 * bigB M * ((R : ℝ) - bigB M) +
      ((R : ℝ) - bigB M) ^ 2) := by
  have h := bigB_cube M
  unfold dD; push_cast
  linear_combination h

/-- `|D| ≤ 97·2^108·|e|/32`, so below `2^115`. -/
theorem dD_abs {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55) (hR : |(R : ℝ) - bigB M| ≤ 32) :
    |(dD M R : ℝ)| ≤ |(R : ℝ) - bigB M| * (3 * bigB M ^ 2 + 97 * bigB M) := by
  obtain ⟨hB1, -⟩ := bigB_bounds h1 h2
  rw [dD_eq, abs_mul]
  set B := bigB M
  set e := (R : ℝ) - B
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  have he := abs_le.1 hR
  have hp : |3 * B ^ 2 + 3 * B * e + e ^ 2| ≤ 3 * B ^ 2 + 97 * B := by
    have p1 := mul_nonneg (show (0 : ℝ) ≤ e + 32 by linarith only [he.1]) hB0
    have p2 := mul_nonneg (show (0 : ℝ) ≤ 32 - e by linarith only [he.2]) hB0
    have p3 := mul_nonneg (show (0 : ℝ) ≤ e + 32 by linarith only [he.1]) (show (0 : ℝ) ≤ 32 - e by linarith only [he.2])
    have hq : 0 ≤ 3 * B ^ 2 + 3 * B * e + e ^ 2 := by nlinarith only [p1, hB1, sq_nonneg e]
    rw [abs_of_nonneg hq]
    nlinarith only [p2, p3, hB1]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

theorem dD_lt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55) (hR : |(R : ℝ) - bigB M| ≤ 32) :
    |(dD M R : ℝ)| < 2 ^ 115 := by
  have h := dD_abs h1 h2 hR
  obtain ⟨hB1, hB2⟩ := bigB_bounds h1 h2
  have hB0 : 0 ≤ bigB M := le_trans (by positivity) hB1
  have hq : 3 * bigB M ^ 2 + 97 * bigB M < 3 * 2 ^ 108 + 97 * 2 ^ 54 := by nlinarith only [hB2, hB0]
  have := mul_le_mul hR hq.le (by positivity) (by norm_num)
  have : (32 : ℝ) * (3 * 2 ^ 108 + 97 * 2 ^ 54) < 2 ^ 115 := by norm_num
  linarith

/-- The `R` of the bounds. -/
theorem r_bounds {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55) (hR : |(R : ℝ) - bigB M| ≤ 32) :
    2 ^ 53 - 32 ≤ (R : ℝ) ∧ (R : ℝ) < 2 ^ 54 + 32 := by
  obtain ⟨hB1, hB2⟩ := bigB_bounds h1 h2
  have := abs_le.1 hR
  constructor <;> linarith only [this.1, this.2, hB1, hB2]

/-- The real part of the step: `|D|·qd·2^-105 ≤ 65`, `|D·qd·2^-76 - W| ≤ 1/2`, `qd·2^6 ≤ 22`. -/
private theorem newton_real {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55)
    (hR : |(R : ℝ) - bigB M| ≤ 32) {qd : ℝ}
    (hq : |qd * (3 * (R : ℝ) ^ 2) - 2 ^ 106| ≤ 2 ^ 106 / 2 ^ 50) :
    0 < qd ∧ qd * 2 ^ 6 ≤ 22 ∧ |(dD M R : ℝ)| * qd / 2 ^ 105 ≤ 65 ∧
      |-(dD M R : ℝ) * qd / 2 ^ 76 - (bigB M - R) * 2 ^ 30| ≤ 1 / 2 := by
  obtain ⟨hB1, hB2⟩ := bigB_bounds h1 h2
  obtain ⟨hr1, hr2⟩ := r_bounds h1 h2 hR
  have hD := dD_abs h1 h2 hR
  have hDe := dD_eq M R
  set B := bigB M
  set e := (R : ℝ) - B with he_def
  set r := (R : ℝ)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr1
  have hrr : 0 < 3 * r ^ 2 := by positivity
  have he := abs_le.1 hR
  have hqa := abs_le.1 hq
  -- `qd·3R²` near `2^106`
  have hq1 : qd * (3 * r ^ 2) ≤ 2 ^ 106 * (1 + 1 / 2 ^ 50) := by linarith only [hqa.2]
  have hq2 : 2 ^ 106 * (1 - 1 / 2 ^ 50) ≤ qd * (3 * r ^ 2) := by linarith only [hqa.1]
  have hqpos : 0 < qd := by
    by_contra hc; push Not at hc
    have : qd * (3 * r ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hrr.le
    linarith only [this, hq2]
  -- `r² ≥ (2^53 - 32)²`
  have hr2' : (2 ^ 53 - 32 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr1 2
  have hqb : qd * 2 ^ 6 ≤ 22 := by
    have : qd * (3 * (2 ^ 53 - 32) ^ 2) ≤ qd * (3 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr2']) hqpos.le
    nlinarith only [this, hq1, hqpos]
  refine ⟨hqpos, hqb, ?_, ?_⟩
  · -- `|D|·qd ≤ |e|·(3B² + 97B)·qd`, and `(3B² + 97B)·qd ≤ 2^106·(1 + 2^-40)/R²·R²...`
    have hk : (3 * B ^ 2 + 97 * B) * qd ≤ 2 ^ 106 * (1 + 1 / 2 ^ 40) := by
      -- `3B² + 97B ≤ 3r²·(1 + 2^-41)`: `B ≤ r + 32`
      have hBr : B ≤ r + 32 := by linarith only [he.1]
      have h3 : 3 * B ^ 2 + 97 * B ≤ 3 * r ^ 2 * (1 + 1 / 2 ^ 45) := by nlinarith only [hBr, hr1, hB0]
      have := mul_le_mul_of_nonneg_right h3 hqpos.le
      nlinarith only [this, hq1, hqpos]
    have h4 : |(dD M R : ℝ)| * qd ≤ 32 * (2 ^ 106 * (1 + 1 / 2 ^ 40)) := by
      have := mul_le_mul_of_nonneg_right hD hqpos.le
      have h5 : |e| * (3 * B ^ 2 + 97 * B) * qd ≤ 32 * ((3 * B ^ 2 + 97 * B) * qd) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hR (by positivity)
      nlinarith only [this, h5, hk]
    rw [div_le_iff₀ (by positivity)]; nlinarith only [h4]
  · -- `-D·qd/2^76 - (-e)·2^30 = -e·2^30·(K·qd/2^106 - 1)` with `K = 3B² + 3Be + e²`
    set K := 3 * B ^ 2 + 3 * B * e + e ^ 2 with hK
    have hBe : B - r = -e := by rw [he_def]; ring
    rw [hDe, hBe]
    have hid : -(e * K) * qd / 2 ^ 76 - -e * 2 ^ 30 = -(e * 2 ^ 30) * (K * qd - 2 ^ 106) / 2 ^ 106 := by
      field_simp; ring
    rw [hid]
    -- `K - 3r² = -3Be - 2e²`, so `|K·qd - 2^106| ≤ 2^106/2^45`
    have hKr : K = 3 * r ^ 2 - 3 * B * e - 2 * e ^ 2 := by
      rw [hK, show r = B + e by rw [he_def]; ring]; ring
    have hc : |K * qd - 2 ^ 106| ≤ 2 ^ 106 / 2 ^ 44 := by
      rw [hKr, show (3 * r ^ 2 - 3 * B * e - 2 * e ^ 2) * qd - 2 ^ 106 =
        (qd * (3 * r ^ 2) - 2 ^ 106) - (3 * B * e + 2 * e ^ 2) * qd by ring]
      have t1 : |(3 * B * e + 2 * e ^ 2) * qd| ≤ 2 ^ 106 / 2 ^ 45 := by
        rw [abs_mul, abs_of_pos hqpos]
        have : |3 * B * e + 2 * e ^ 2| ≤ 3 * B * 32 + 2 * 32 ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * B), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg e)]
          have : e ^ 2 ≤ 32 ^ 2 := by nlinarith only [he.1, he.2]
          nlinarith only [hR, this, hB0]
        -- `(96B + 2048)·qd ≤ 2^61·qd·…`: `qd ≤ 2^106·(1 + 2^-50)/(3r²)`
        have hqr : qd * (3 * r ^ 2) * (96 * B + 2048) ≤ 2 ^ 106 * (1 + 1 / 2 ^ 50) * (96 * B + 2048) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
        have hB' : (96 * B + 2048) * (2 ^ 106 * (1 + 1 / 2 ^ 50)) ≤ 2 ^ 106 / 2 ^ 45 * (3 * r ^ 2) := by
          have hBr : B ≤ r + 32 := by linarith only [he.1]
          nlinarith only [hBr, hr1, hr0]
        have : |3 * B * e + 2 * e ^ 2| * qd ≤ (3 * B * 32 + 2 * 32 ^ 2) * qd :=
          mul_le_mul_of_nonneg_right this hqpos.le
        have h6 : (3 * B * 32 + 2 * 32 ^ 2) * qd * (3 * r ^ 2) ≤ 2 ^ 106 / 2 ^ 45 * (3 * r ^ 2) := by
          nlinarith only [hqr, hB']
        have h7 := le_of_mul_le_mul_right h6 hrr
        linarith only [this, h7]
      have h8 : (2 : ℝ) ^ 106 / 2 ^ 50 + 2 ^ 106 / 2 ^ 45 ≤ 2 ^ 106 / 2 ^ 44 := by norm_num
      rw [abs_le] at t1 ⊢
      constructor <;> linarith only [hqa.1, hqa.2, t1.1, t1.2, h8]
    rw [abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 106), div_le_iff₀ (by positivity)]
    have := mul_le_mul hR hc (abs_nonneg _) (by norm_num)
    nlinarith only [this]

/-- **`Wk` is within `128` of `W = (B - R)·2^30`.** `h = ⌊D/2^82⌋`, `Qs` and `κ = 2^-sh` as above. -/
theorem wk_near {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55)
    (hR : |(R : ℝ) - bigB M| ≤ 32) {qd : ℝ}
    (hq : |qd * (3 * (R : ℝ) ^ 2) - 2 ^ 106| ≤ 2 ^ 106 / 2 ^ 50) {Qs sh : ℕ}
    (hQ1 : (Qs : ℝ) / 2 ^ sh ≤ qd * 2 ^ 6) (hQ2 : qd * 2 ^ 6 < (Qs : ℝ) / 2 ^ sh + 1 / 2 ^ sh)
    (hκ : (1 : ℝ) / 2 ^ sh ≤ qd / 2 ^ 23) :
    |((-((dD M R / 2 ^ 82 * Qs) / 2 ^ sh) : ℤ) : ℝ) - (bigB M - R) * 2 ^ 30| < 128 := by
  obtain ⟨hq0, hq6, hDq, hN⟩ := newton_real h1 h2 hR hq
  set D := dD M R
  set h := D / 2 ^ 82
  have hf1 : h * 2 ^ 82 ≤ D := Int.ediv_mul_le _ (by positivity)
  have hf2 : D < (h + 1) * 2 ^ 82 := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have hf1' : (h : ℝ) * 2 ^ 82 ≤ D := by exact_mod_cast hf1
  have hf2' : (D : ℝ) < ((h : ℝ) + 1) * 2 ^ 82 := by exact_mod_cast hf2
  set P := h * Qs
  set k := P / 2 ^ sh
  have hk1 : k * 2 ^ sh ≤ P := Int.ediv_mul_le _ (by positivity)
  have hk2 : P < (k + 1) * 2 ^ sh := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have hs0 : (0 : ℝ) < 2 ^ sh := by positivity
  have hk1' : (k : ℝ) ≤ (P : ℝ) / 2 ^ sh := by
    rw [le_div_iff₀ hs0]; exact_mod_cast hk1
  have hk2' : (P : ℝ) / 2 ^ sh < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hs0]; exact_mod_cast hk2
  have hP : (P : ℝ) / 2 ^ sh = (h : ℝ) * ((Qs : ℝ) / 2 ^ sh) := by
    simp only [P]; push_cast; ring
  -- `c = Qs/2^sh`, within `κ` of `qd·2^6`
  set c := (Qs : ℝ) / 2 ^ sh
  set κ := (1 : ℝ) / 2 ^ sh
  have hc0 : 0 ≤ c := by positivity
  -- `h·c` vs `D/2^82·qd·2^6`
  have hhD : |(h : ℝ) - D / 2 ^ 82| ≤ 1 := by
    have a1 : (h : ℝ) ≤ D / 2 ^ 82 := by rw [le_div_iff₀ (by positivity)]; exact hf1'
    have a2 : (D : ℝ) / 2 ^ 82 < h + 1 := by rw [div_lt_iff₀ (by positivity)]; exact hf2'
    rw [abs_le]; constructor <;> linarith only [a1, a2]
  have hcq : |c - qd * 2 ^ 6| ≤ κ := by
    rw [abs_le]; constructor <;> linarith only [hQ1, hQ2]
  have e1 : |(h : ℝ) * c - D / 2 ^ 82 * (qd * 2 ^ 6)| ≤ 22 + 65 := by
    rw [show (h : ℝ) * c - D / 2 ^ 82 * (qd * 2 ^ 6) = ((h : ℝ) - D / 2 ^ 82) * c + D / 2 ^ 82 * (c - qd * 2 ^ 6) by ring]
    refine (abs_add_le _ _).trans ?_
    have t1 : |((h : ℝ) - D / 2 ^ 82) * c| ≤ 1 * 22 := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul hhD (by linarith only [hQ1, hq6]) hc0 (by norm_num)
    have t2 : |(D : ℝ) / 2 ^ 82 * (c - qd * 2 ^ 6)| ≤ 65 := by
      rw [abs_mul]
      have : |(D : ℝ) / 2 ^ 82| * |c - qd * 2 ^ 6| ≤ |(D : ℝ) / 2 ^ 82| * (qd / 2 ^ 23) :=
        mul_le_mul_of_nonneg_left (hcq.trans hκ) (abs_nonneg _)
      have e : |(D : ℝ) / 2 ^ 82| * (qd / 2 ^ 23) = |(D : ℝ)| * qd / 2 ^ 105 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 82)]; field_simp
      linarith only [this, e, hDq]
    linarith only [t1, t2]
  have hid : -(D : ℝ) * qd / 2 ^ 76 = -(D / 2 ^ 82 * (qd * 2 ^ 6)) := by field_simp
  rw [hid] at hN
  push_cast
  rw [abs_le] at e1 hN
  rw [abs_lt]
  rw [hP] at hk1' hk2'
  constructor <;> linarith only [e1.1, e1.2, hN.1, hN.2, hk1', hk2']

/-- `|h·Qs| < 2^63` for `Qs < 2^30`. -/
theorem prod_lt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55)
    (hR : |(R : ℝ) - bigB M| ≤ 32) {Qs : ℕ} (hQs : Qs < 2 ^ 30) :
    |dD M R / 2 ^ 82 * (Qs : ℤ)| < 2 ^ 63 := by
  have hD := dD_lt h1 h2 hR
  have hD' : |dD M R| < 2 ^ 115 := by exact_mod_cast hD
  have hh : |dD M R / 2 ^ 82| ≤ 2 ^ 33 := by
    rw [abs_lt] at hD'
    rw [abs_le]
    generalize dD M R = D at hD'
    omega
  rw [abs_mul]
  have hq : |(Qs : ℤ)| < 2 ^ 30 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQs
  calc |dD M R / 2 ^ 82| * |(Qs : ℤ)| ≤ 2 ^ 33 * |(Qs : ℤ)| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ < 2 ^ 33 * 2 ^ 30 := by
        rcases eq_or_lt_of_le (abs_nonneg (Qs : ℤ)) with h0 | h0
        · rw [← h0]; norm_num
        · exact mul_lt_mul_of_pos_left hq (by positivity)
    _ = 2 ^ 63 := by norm_num

/-- **The rounding to `2^30`**: `n = ⌊(Wk + 2^29)/2^30⌋`, `fr = Wk - n·2^30`. -/
theorem stage {Wk : ℤ} {W : ℝ} (h : |(Wk : ℝ) - W| < 128) :
    -2 ^ 29 ≤ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 ∧ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 < 2 ^ 29 ∧
      |W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30| < 2 ^ 30 ∧
      (256 ≤ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 → 0 < W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30) ∧
      (Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 < -256 →
        W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30 < 0) := by
  have h1 : (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 ≤ Wk + 2 ^ 29 := Int.ediv_mul_le _ (by positivity)
  have h2 : Wk + 2 ^ 29 < ((Wk + 2 ^ 29) / 2 ^ 30 + 1) * 2 ^ 30 :=
    Int.lt_ediv_add_one_mul_self _ (by positivity)
  set n := (Wk + 2 ^ 29) / 2 ^ 30
  set fr := Wk - n * 2 ^ 30 with hfr
  have hf1 : -2 ^ 29 ≤ fr := by omega
  have hf2 : fr < 2 ^ 29 := by omega
  have hfr' : (fr : ℝ) = Wk - (n : ℝ) * 2 ^ 30 := by rw [hfr]; push_cast; ring
  have hf1' : (-2 ^ 29 : ℝ) ≤ fr := by exact_mod_cast hf1
  have hf2' : (fr : ℝ) < 2 ^ 29 := by exact_mod_cast hf2
  rw [abs_lt] at h
  refine ⟨hf1, hf2, ?_, fun h3 => ?_, fun h3 => ?_⟩
  · rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hf1', hf2', hfr']
  · have : (256 : ℝ) ≤ fr := by exact_mod_cast h3
    linarith only [h.1, h.2, hfr', this]
  · have : (fr : ℝ) < -256 := by exact_mod_cast h3
    linarith only [h.1, h.2, hfr', this]

/-- **The exact side**: for an integer `b` within `1` of `B`, `b³ - M·2^107` is below `2^111` in
magnitude, and negative, zero or positive as `b` is below, at or above `B`. -/
theorem side {M : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55) {b : ℕ} (hb : |(b : ℝ) - bigB M| < 1) :
    |dD M b| < 2 ^ 111 ∧ (dD M b < 0 ↔ (b : ℝ) < bigB M) ∧ (dD M b = 0 ↔ (b : ℝ) = bigB M) := by
  have hk := dD_eq M b
  obtain ⟨hB1, hB2⟩ := bigB_bounds h1 h2
  set B := bigB M
  set e := (b : ℝ) - B with he_def
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hea := abs_lt.1 hb
  have hpos : 0 < 3 * B ^ 2 + 3 * B * e + e ^ 2 := by nlinarith only [hea.1, hB1]
  set K := 3 * B ^ 2 + 3 * B * e + e ^ 2
  have hsg : ((dD M b : ℝ) < 0 ↔ e < 0) ∧ ((dD M b : ℝ) = 0 ↔ e = 0) := by
    rw [hk]
    exact ⟨⟨fun h => by by_contra hc; push Not at hc; nlinarith only [h, hc, hpos],
      fun h => mul_neg_of_neg_of_pos h hpos⟩,
      ⟨fun h => (mul_eq_zero.1 h).resolve_right hpos.ne', fun h => by rw [h, zero_mul]⟩⟩
  have hD : |(dD M b : ℝ)| < 2 ^ 111 := by
    rw [hk, abs_mul, abs_of_pos hpos]
    have hK : K < 2 ^ 111 := by nlinarith only [hB2, hea.1, hea.2, hB0]
    calc |e| * K ≤ 1 * K := mul_le_mul_of_nonneg_right hb.le hpos.le
      _ < 2 ^ 111 := by linarith only [hK]
  refine ⟨by exact_mod_cast hD, ?_, ?_⟩
  · have : (b : ℝ) < B ↔ e < 0 := by rw [he_def, sub_neg]
    rw [this, ← hsg.1]; exact_mod_cast Iff.rfl
  · have : (b : ℝ) = B ↔ e = 0 := by rw [he_def, sub_eq_zero]
    rw [this, ← hsg.2]; exact_mod_cast Iff.rfl

end Mathri.Cbrt.F64
