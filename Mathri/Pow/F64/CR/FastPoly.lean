/-
The two polynomials of the fast path of `pow_cr` (`Mathri.Pow.F64.Fs`) on real numbers. Their
obligations, on the differences from Taylor's coefficients in Horner form, are checked by `interval`.

* `C1·r + r²·fQ r` is within `2^-55.6·r²` of `log2(1 + r)` for `|r| ≤ 3/1024`, but for the error of `C1`;
* `r·log 2 + r²·fE r` is within `2^-51.4·r²` of `2^r - 1` for `|r| ≤ 1/500`, and `2^-68` more.
-/
module

public import Mathri.Real.Exp2
public import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pow.F64.Fs

noncomputable def fQ (r : ℝ) : ℝ :=
  -3248660424278399 / 4503599627370496 + r * (4331547232371199 / 9007199254740992 +
    r * (-203041276513193 / 562949953421312 + r * (2598928339362887 / 9007199254740992 +
      r * (-8663178115816835 / 36028797018963968 + r * (3712791948865717 / 18014398509481984)))))

noncomputable def fE (r : ℝ) : ℝ :=
  2163768014451041 / 9007199254740992 + r * (7998985059213499 / 144115188075855872 +
    r * (5544474293546773 / 576460752303423488 + r * (6149018647146691 / 4611686018427387904)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certL : ∀ r ∈ Set.Icc (-3 / 1024 : ℝ) (3 / 1024),
    |(-3248660424278399 / 4503599627370496 + 1 / (2 * Real.log 2)) +
      r * ((4331547232371199 / 9007199254740992 - 1 / (3 * Real.log 2)) +
      r * ((-203041276513193 / 562949953421312 + 1 / (4 * Real.log 2)) +
      r * ((2598928339362887 / 9007199254740992 - 1 / (5 * Real.log 2)) +
      r * ((-8663178115816835 / 36028797018963968 + 1 / (6 * Real.log 2)) +
      r * ((3712791948865717 / 18014398509481984 - 1 / (7 * Real.log 2)) +
        r * (1 / (8 * Real.log 2) + r * (-1 / (9 * Real.log 2))))))))| ≤ 17 / 100 / 2 ^ 53 := by
  interval (precision := 160) (degree := 60) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certE : ∀ r ∈ Set.Icc (-1 / 500 : ℝ) (1 / 500),
    |(2163768014451041 / 9007199254740992 - Real.log 2 ^ 2 / 2) +
      r * ((7998985059213499 / 144115188075855872 - Real.log 2 ^ 3 / 6) +
      r * ((5544474293546773 / 576460752303423488 - Real.log 2 ^ 4 / 24) +
      r * ((6149018647146691 / 4611686018427387904 - Real.log 2 ^ 5 / 120) +
        r * (-(Real.log 2 ^ 6 / 720)))))| ≤ 1 / 2 ^ 51 := by
  interval (precision := 160) (degree := 60) (depth := 20)

theorem fQ_spec {r : ℝ} (hr : |r| ≤ 3 / 1024) :
    |r / Real.log 2 + r ^ 2 * fQ r - Real.logb 2 (1 + r)| ≤ 18 / 100 / 2 ^ 53 * r ^ 2 := by
  have hc := certL r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ Real.log 2 := by have := Mathri.Real.log2_gt; linarith only [this]
  have hT := Mathri.Real.log_one_add_taylor (w := r) (hr.trans_lt (by norm_num)) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hT
  set L := Real.log 2
  set R := (-3248660424278399 / 4503599627370496 + 1 / (2 * L)) +
      r * ((4331547232371199 / 9007199254740992 - 1 / (3 * L)) +
      r * ((-203041276513193 / 562949953421312 + 1 / (4 * L)) +
      r * ((2598928339362887 / 9007199254740992 - 1 / (5 * L)) +
      r * ((-8663178115816835 / 36028797018963968 + 1 / (6 * L)) +
      r * ((3712791948865717 / 18014398509481984 - 1 / (7 * L)) +
        r * (1 / (8 * L) + r * (-1 / (9 * L)))))))) with hR
  have h0 := abs_nonneg r
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  -- the remainder, relative to `r²`
  have h8 : |r| ^ 8 ≤ (3 / 1024) ^ 8 := pow_le_pow_left₀ h0 hr 8
  have hq : |r| ^ (9 + 1) / (1 - |r|) ≤ r ^ 2 * (1 / 100 / 2 ^ 53 * (69 / 100)) := by
    rw [div_le_iff₀ (by linarith only [hr]), ← hsq, show |r| ^ (9 + 1) = |r| ^ 2 * |r| ^ 8 by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h8.trans ?_) (by positivity)
    have : (1021 / 1024 : ℝ) ≤ 1 - |r| := by linarith only [hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    norm_num
  obtain ⟨D, hD⟩ : ∃ D, D = Real.log (1 + r) - (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5 -
    r ^ 6 / 6 + r ^ 7 / 7 - r ^ 8 / 8 + r ^ 9 / 9) := ⟨_, rfl⟩
  have hD' : |D| ≤ r ^ 2 * (1 / 100 / 2 ^ 53 * (69 / 100)) := by
    refine le_trans (le_of_eq ?_) (hT.trans hq)
    rw [hD]; congr 1; push_cast; ring
  have hDL : |D / L| ≤ 1 / 100 / 2 ^ 53 * r ^ 2 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    refine hD'.trans ?_
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 1 / 100 / 2 ^ 53 * r ^ 2)
    linarith only [this]
  have e : r / L + r ^ 2 * fQ r - Real.logb 2 (1 + r) = r ^ 2 * R - D / L := by
    rw [Mathri.Real.logb2_eq, hD, fQ, hR]; field_simp; ring
  rw [e]
  have h1 : |r ^ 2 * R| ≤ r ^ 2 * (17 / 100 / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact mul_le_mul_of_nonneg_left hc (sq_nonneg r)
  have := abs_sub (r ^ 2 * R) (D / L)
  linarith only [this, h1, hDL]

theorem fE_spec {r : ℝ} (hr : |r| ≤ 1 / 500) :
    |r * Real.log 2 + r ^ 2 * fE r - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 68 := by
  have hc := certE r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Mathri.Real.log2_lt
  set L := Real.log 2
  set R := (2163768014451041 / 9007199254740992 - L ^ 2 / 2) +
      r * ((7998985059213499 / 144115188075855872 - L ^ 3 / 6) +
      r * ((5544474293546773 / 576460752303423488 - L ^ 4 / 24) +
      r * ((6149018647146691 / 4611686018427387904 - L ^ 5 / 120) + r * (-(L ^ 6 / 720))))) with hR
  have h0 := abs_nonneg r
  have ht : |r * L| ≤ 7 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * L ≤ 1 / 500 * (7 / 10) := mul_le_mul hr (by linarith only [hL1]) hL0.le (by norm_num)
      _ = 7 / 5000 := by norm_num
  have hT := Real.exp_bound (ht.trans (by norm_num)) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  have h7 : |r * L| ^ 7 ≤ (7 / 5000) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) ht 7
  obtain ⟨D, hD⟩ : ∃ D, D = Real.exp (r * L) - (1 + r * L + (r * L) ^ 2 / 2 + (r * L) ^ 3 / 6 +
      (r * L) ^ 4 / 24 + (r * L) ^ 5 / 120 + (r * L) ^ 6 / 720) := ⟨_, rfl⟩
  have hD' : |D| ≤ 1 / 2 ^ 72 := by
    refine le_trans (le_of_eq ?_) (hT.trans ?_)
    · rw [hD]; congr 1; push_cast; ring
    · refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans ?_
      norm_num
  have e : r * L + r ^ 2 * fE r - ((2 : ℝ) ^ r - 1) = r ^ 2 * R - D := by
    rw [Mathri.Real.two_rpow_eq, hD, fE, hR]; ring
  rw [e]
  have h2 : r ^ 2 ≤ (1 / 500) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ h0 hr 2
  have h1 : |r ^ 2 * R| ≤ (1 / 500) ^ 2 * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul h2 hc (abs_nonneg _) (by positivity)
  have := abs_sub (r ^ 2 * R) D
  linarith only [this, h1, hD']

theorem fQ_near {r : ℝ} (hr : |r| ≤ 3 / 1024) :
    |fQ r - -3248660424278399 / 4503599627370496| ≤ 142 / 100000 := by
  have h : ∀ r ∈ Set.Icc (-3 / 1024 : ℝ) (3 / 1024),
      |r * (4331547232371199 / 9007199254740992 + r * (-203041276513193 / 562949953421312 +
        r * (2598928339362887 / 9007199254740992 + r * (-8663178115816835 / 36028797018963968 +
          r * (3712791948865717 / 18014398509481984)))))| ≤ 142 / 100000 := by
    interval (precision := 64) (degree := 10) (depth := 10)
  have := h r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  unfold fQ
  rwa [add_sub_cancel_left]

/-- `C1` against `1/log 2`. -/
theorem C1_spec : |(3248660424278399 / 2251799813685248 +
    1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2| ≤ 1 / 2 ^ 107 := by
  have h : ∀ r ∈ Set.Icc (0 : ℝ) 1, |(3248660424278399 / 2251799813685248 +
      1651415998432073 / 81129638414606681695789005144064 : ℝ) - 1 / Real.log 2 + 0 * r| ≤ 1 / 2 ^ 107 := by
    interval (precision := 200) (degree := 80) (depth := 10)
  have := h 0 ⟨le_rfl, zero_le_one⟩
  rwa [mul_zero, add_zero] at this

/-- The high part of `log 2` alone. -/
theorem LN_spec : |(6243314768165359 / 9007199254740992 : ℝ) - Real.log 2| ≤ 84 / 100 / 2 ^ 55 := by
  have h : ∀ r ∈ Set.Icc (0 : ℝ) 1, |(6243314768165359 / 9007199254740992 : ℝ) - Real.log 2 + 0 * r| ≤
      84 / 100 / 2 ^ 55 := by
    interval (precision := 160) (degree := 60) (depth := 10)
  have := h 0 ⟨le_rfl, zero_le_one⟩
  rwa [mul_zero, add_zero] at this

end Mathri.Pow.F64.Fs
