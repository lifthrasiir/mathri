/-
The polynomials of the kernels in plain binary64 of the binary64 powers (`Mathri.Pow.F64.LiteKer`), on
real numbers, for `|r| ≤ 3/1024` (the logarithm) and `|r| ≤ 1/500` (the exponential): `C1·r + r²·Q(r)`
against `log2(1 + r)` and `r·P(r)` against `2^r - 1`. Their obligations, on the differences from Taylor's
coefficients in Horner form, are checked by `interval`.

* `lQ12`, `lP12`: within `2^-55·|r|` and `2^-45`;
* `lQ25`, `lP25`: within `2^-37.9·|r|` and `2^-33`.
-/
module

public import Mathri.Real.Exp2
public import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pow.F64.Lite

noncomputable def lQ12 (r : ℝ) : ℝ :=
  -3248660424278399 / 4503599627370496 + r * (4331547232312285 / 9007199254740992 +
    r * (-6497320848299737 / 18014398509481984 + r * (1299475261931137 / 4503599627370496 +
      r * (-1082900258554397 / 4503599627370496))))

noncomputable def lQ25 (r : ℝ) : ℝ :=
  -6497320848491105 / 9007199254740992 + r * (541445714014269 / 1125899906842624 +
    r * (-3172545573445 / 8796093022208))

noncomputable def lP12 (r : ℝ) : ℝ :=
  195103586505165 / 281474976710656 + r * (2163768301527105 / 9007199254740992 +
    r * (7998986144312469 / 144115188075855872))

noncomputable def lP25 (r : ℝ) : ℝ :=
  3121658133944279 / 4503599627370496 + r * (8655073443922749 / 36028797018963968)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certL12 : ∀ r ∈ Set.Icc (-3 / 1024 : ℝ) (3 / 1024),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      r * ((-3248660424278399 / 4503599627370496 + 1 / (2 * Real.log 2)) +
      r * ((4331547232312285 / 9007199254740992 - 1 / (3 * Real.log 2)) +
      r * ((-6497320848299737 / 18014398509481984 + 1 / (4 * Real.log 2)) +
      r * ((1299475261931137 / 4503599627370496 - 1 / (5 * Real.log 2)) +
      r * ((-1082900258554397 / 4503599627370496 + 1 / (6 * Real.log 2)) +
      r * (-1 / (7 * Real.log 2) + r * (1 / (8 * Real.log 2) + r * (-1 / (9 * Real.log 2)))))))))| ≤
      99 / 100 / 2 ^ 55 := by
  interval (precision := 160) (degree := 60) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certL25 : ∀ r ∈ Set.Icc (-3 / 1024 : ℝ) (3 / 1024),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      r * ((-6497320848491105 / 9007199254740992 + 1 / (2 * Real.log 2)) +
      r * ((541445714014269 / 1125899906842624 - 1 / (3 * Real.log 2)) +
      r * ((-3172545573445 / 8796093022208 + 1 / (4 * Real.log 2)) +
      r * (-1 / (5 * Real.log 2) + r * (1 / (6 * Real.log 2) +
      r * (-1 / (7 * Real.log 2) + r * (1 / (8 * Real.log 2) + r * (-1 / (9 * Real.log 2)))))))))| ≤
      369 / 10 ^ 14 := by
  interval (precision := 160) (degree := 60) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certE12 : ∀ r ∈ Set.Icc (-1 / 500 : ℝ) (1 / 500),
    |r * ((195103586505165 / 281474976710656 - Real.log 2) +
      r * ((2163768301527105 / 9007199254740992 - Real.log 2 ^ 2 / 2) +
      r * ((7998986144312469 / 144115188075855872 - Real.log 2 ^ 3 / 6) +
      r * (-(Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120) + r * (-(Real.log 2 ^ 6 / 720)))))))| ≤
      99 / 100 / 2 ^ 45 := by
  interval (precision := 160) (degree := 60) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certE25 : ∀ r ∈ Set.Icc (-1 / 500 : ℝ) (1 / 500),
    |r * ((3121658133944279 / 4503599627370496 - Real.log 2) +
      r * ((8655073443922749 / 36028797018963968 - Real.log 2 ^ 2 / 2) +
      r * (-(Real.log 2 ^ 3 / 6) + r * (-(Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120) +
      r * (-(Real.log 2 ^ 6 / 720)))))))| ≤ 99 / 100 / 2 ^ 33 := by
  interval (precision := 160) (degree := 60) (depth := 20)

/-- Taylor's remainder of `log2`, relatively to `r`. -/
private theorem log_rem {r : ℝ} (hr : |r| ≤ 3 / 1024) :
    |(r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5 - r ^ 6 / 6 + r ^ 7 / 7 - r ^ 8 / 8 + r ^ 9 / 9) /
      Real.log 2 - Real.logb 2 (1 + r)| ≤ 1 / 2 ^ 74 * |r| := by
  have hL1 : 69 / 100 ≤ Real.log 2 := by have := Mathri.Real.log2_gt; linarith only [this]
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have hT := Mathri.Real.log_one_add_taylor (w := r) (hr.trans_lt (by norm_num)) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hT
  have h0 := abs_nonneg r
  have h9 : |r| ^ 9 ≤ (3 / 1024) ^ 9 := pow_le_pow_left₀ h0 hr 9
  have hq : |r| ^ (9 + 1) / (1 - |r|) ≤ |r| * (69 / 100 / 2 ^ 74) := by
    rw [div_le_iff₀ (by linarith only [hr]), pow_succ, mul_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h9.trans ?_) h0
    have : (1021 / 1024 : ℝ) ≤ 1 - |r| := by linarith only [hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    norm_num
  rw [Mathri.Real.logb2_eq, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_sub_comm]
  refine le_trans (le_of_eq ?_) (hT.trans (hq.trans ?_))
  · congr 1; push_cast; ring
  · have := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 1 / 2 ^ 74 * |r|)
    linarith only [this]

private theorem of_cert {r A B R κ κ' : ℝ} (hc : |R| ≤ κ) (h : |A - B| ≤ 1 / 2 ^ 74 * |r|) {V : ℝ}
    (e : V - A = r * R) (hκ : κ + 1 / 2 ^ 74 ≤ κ') : |V - B| ≤ κ' * |r| := by
  have a := abs_add_le (V - A) (A - B)
  rw [sub_add_sub_cancel, e, abs_mul] at a
  have b := mul_le_mul_of_nonneg_left hc (abs_nonneg r)
  have c := mul_le_mul_of_nonneg_right hκ (abs_nonneg r)
  linarith only [a, b, c, h]

theorem lQ12_spec {r : ℝ} (hr : |r| ≤ 3 / 1024) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * lQ12 r - Real.logb 2 (1 + r)| ≤ 1 / 2 ^ 55 * |r| := by
  have hc := certL12 r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact of_cert hc (log_rem hr) (by unfold lQ12; field_simp; ring) (by norm_num)

theorem lQ25_spec {r : ℝ} (hr : |r| ≤ 3 / 1024) :
    |r * (3248660424278399 / 2251799813685248) + r ^ 2 * lQ25 r - Real.logb 2 (1 + r)| ≤
      37 / 10 ^ 13 * |r| := by
  have hc := certL25 r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have hL0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact of_cert hc (log_rem hr) (by unfold lQ25; field_simp; ring) (by norm_num)

/-- Taylor's remainder of `2^r`. -/
private theorem exp_rem {r : ℝ} (hr : |r| ≤ 1 / 500) :
    |(r * Real.log 2 + (r * Real.log 2) ^ 2 / 2 + (r * Real.log 2) ^ 3 / 6 + (r * Real.log 2) ^ 4 / 24 +
      (r * Real.log 2) ^ 5 / 120 + (r * Real.log 2) ^ 6 / 720) - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 69 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Mathri.Real.log2_lt
  have h0 := abs_nonneg r
  have ht : |r * Real.log 2| ≤ |r| * (7 / 10) := by
    rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left (by linarith only [hL1]) h0
  have hT := Real.exp_bound (ht.trans (by linarith only [hr])) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  rw [← Mathri.Real.two_rpow_eq] at hT
  have h7 : |r * Real.log 2| ^ 7 ≤ (7 / 5000) ^ 7 :=
    pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith only [hr])) 7
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (hT.trans ((mul_le_mul_of_nonneg_right h7 (by positivity)).trans ?_))
  · congr 1; push_cast; ring
  · norm_num

theorem lP12_spec {r : ℝ} (hr : |r| ≤ 1 / 500) : |r * lP12 r - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 45 := by
  have hc := certE12 r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have h := abs_add_le _ _ |>.trans (add_le_add hc (exp_rem hr))
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  congr 1; unfold lP12; ring

theorem lP25_spec {r : ℝ} (hr : |r| ≤ 1 / 500) : |r * lP25 r - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 33 := by
  have hc := certE25 r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have h := abs_add_le _ _ |>.trans (add_le_add hc (exp_rem hr))
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  congr 1; unfold lP25; ring

end Mathri.Pow.F64.Lite
