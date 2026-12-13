/-
What a passing `Mathri.F32.trigOK` says about `cos` and `sin` (`trigOK_sound`): the real and
imaginary parts of the Taylor sum of `e^(iθ)` are the integer sums of `tpart`, and
`Complex.exp_bound'` bounds the remainder.
-/
module

public import Mathri.F32.TrigEnc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Mathri.F32

open Finset Complex

/-- The real and imaginary parts of `i^m`. -/
theorem I_pow_re_im (m : ℕ) :
    (I ^ m).re = (if m % 4 = 0 then 1 else 0) - (if m % 4 = 2 then 1 else 0) ∧
      (I ^ m).im = (if m % 4 = 1 then 1 else 0) - (if m % 4 = 3 then 1 else 0) := by
  have e : I ^ m = I ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  rw [e]
  have h : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = r at h ⊢
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> simp [pow_succ]

/-- A term of the sum: `θ^m/m! = tterm n m / tden`, `m ≤ trigK`. -/
private theorem tterm_div {n m : ℕ} (hm : m ≤ trigK) :
    ((n : ℝ) / 2 ^ 48) ^ m / m.factorial = (tterm n m : ℝ) / tden := by
  have hd : m.factorial ∣ trigK.factorial := Nat.factorial_dvd_factorial hm
  unfold tterm tden
  push_cast [Nat.cast_div hd (by positivity : (m.factorial : ℝ) ≠ 0)]
  have e : (2 : ℝ) ^ (48 * trigK) = 2 ^ (48 * (trigK - m)) * (2 ^ 48) ^ m := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e]
  have h1 : (0 : ℝ) < m.factorial := by positivity
  have h2 : (0 : ℝ) < trigK.factorial := by positivity
  rw [div_pow]
  field_simp

/-- The Taylor sum of `e^(iθ)`: its real part and imaginary part. -/
private theorem tsum_re_im (n : ℕ) :
    (∑ m ∈ range trigK, ((n : ℝ) / 2 ^ 48 * I : ℂ) ^ m / m.factorial).re =
        ((tpart n 0 : ℝ) - tpart n 2) / tden ∧
      (∑ m ∈ range trigK, ((n : ℝ) / 2 ^ 48 * I : ℂ) ^ m / m.factorial).im =
        ((tpart n 1 : ℝ) - tpart n 3) / tden := by
  have hterm : ∀ m ∈ range trigK, ((n : ℝ) / 2 ^ 48 * I : ℂ) ^ m / m.factorial =
      (((n : ℝ) / 2 ^ 48) ^ m / m.factorial : ℝ) * I ^ m := by
    intro m _
    rw [mul_pow]; push_cast; ring
  rw [sum_congr rfl hterm, re_sum, im_sum]
  simp only [tpart, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  constructor
  · rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ trigK := (mem_range.1 hm).le
    rw [re_ofReal_mul, (I_pow_re_im m).1, tterm_div hm']
    split_ifs <;> ring
  · rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ trigK := (mem_range.1 hm).le
    rw [im_ofReal_mul, (I_pow_re_im m).2, tterm_div hm']
    split_ifs <;> ring

/-- **A passing `trigOK`**: `clo ≤ 2^P·cos θ·2^kn/2^kp ≤ chi` and the same for `sin`,
`θ = n·2^-48`. -/
theorem trigOK_sound {P n kp kn clo chi slo shi : ℕ} (h : trigOK P n kp kn clo chi slo shi = true) :
    let θ : ℝ := n / 2 ^ 48
    let s : ℝ := 2 ^ P * 2 ^ kn / 2 ^ kp
    (clo : ℝ) ≤ s * Real.cos θ ∧ s * Real.cos θ ≤ chi ∧
      (slo : ℝ) ≤ s * Real.sin θ ∧ s * Real.sin θ ≤ shi := by
  intro θ s
  simp only [trigOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  -- the remainder
  set x : ℂ := (θ : ℂ) * I
  have hθ0 : 0 ≤ θ := by positivity
  have hx : ‖x‖ = θ := by simp [x, Complex.norm_real, abs_of_nonneg hθ0]
  have hb := Complex.exp_bound' (x := x) (n := trigK) (by
    rw [hx]
    have : ((2 * n : ℕ) : ℝ) ≤ ((trigK + 1) * 2 ^ 48 : ℕ) := by exact_mod_cast h0
    push_cast at this
    rw [div_le_iff₀ (by positivity)]; simp only [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast; linarith only [this])
  rw [hx] at hb
  set Sm := ∑ m ∈ range trigK, x ^ m / (m.factorial : ℂ)
  have hR : θ ^ trigK / trigK.factorial * 2 = ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have := tterm_div (n := n) (m := trigK) le_rfl
    unfold tterm at this; simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.div_self
      (Nat.factorial_pos _)] at this
    push_cast at this ⊢
    simp only [θ]; rw [this]; ring
  rw [hR] at hb
  have hre := (tsum_re_im n).1
  have him := (tsum_re_im n).2
  have ex : x = ((n : ℝ) / 2 ^ 48 * I : ℂ) := by simp [x, θ]
  rw [← ex] at hre him
  have hc : |Real.cos θ - Sm.re| ≤ ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have : Real.cos θ = (Complex.exp x).re := by simp [x, Complex.exp_ofReal_mul_I_re]
    rw [this, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hb
  have hs : |Real.sin θ - Sm.im| ≤ ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have : Real.sin θ = (Complex.exp x).im := by simp [x, Complex.exp_ofReal_mul_I_im]
    rw [this, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hb
  rw [hre] at hc
  rw [him] at hs
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  -- the comparisons, as reals
  have hD : (0 : ℝ) < tden := by unfold tden; positivity
  generalize hT0 : tpart n 0 = T0 at h1 h2 c1 c2
  generalize hT1 : tpart n 1 = T1 at h3 h4 s1 s2
  generalize hT2 : tpart n 2 = T2 at h1 h2 c1 c2
  generalize hT3 : tpart n 3 = T3 at h3 h4 s1 s2
  generalize hRn : 2 * n ^ trigK = Rn at h1 h2 h3 h4 c1 c2 s1 s2
  generalize hDn : tden = D at h1 h2 h3 h4 c1 c2 s1 s2 hD
  have hs0 : 0 < s := by positivity
  have key : ∀ {lo a b : ℝ}, lo * (D * 2 ^ kp) + 2 ^ (P + kn) * (b + (Rn : ℝ)) ≤ 2 ^ (P + kn) * a →
      lo ≤ s * ((a - b) / D - (Rn : ℝ) / D) := by
    intro lo a b hh
    have e : s * ((a - b) / D - (Rn : ℝ) / D) = 2 ^ (P + kn) * (a - b - (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [s]; rw [pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith only [hh]
  have key' : ∀ {hi a b : ℝ}, 2 ^ (P + kn) * (a + (Rn : ℝ)) ≤ hi * (D * 2 ^ kp) + 2 ^ (P + kn) * b →
      s * ((a - b) / D + (Rn : ℝ) / D) ≤ hi := by
    intro hi a b hh
    have e : s * ((a - b) / D + (Rn : ℝ) / D) = 2 ^ (P + kn) * (a - b + (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [s]; rw [pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith only [hh]
  have g1 : (clo : ℝ) * (D * 2 ^ kp) + 2 ^ (P + kn) * (T2 + (Rn : ℝ)) ≤ 2 ^ (P + kn) * T0 := by
    exact_mod_cast h1
  have g2 : 2 ^ (P + kn) * ((T0 : ℝ) + (Rn : ℝ)) ≤ chi * (D * 2 ^ kp) + 2 ^ (P + kn) * T2 := by
    exact_mod_cast h2
  have g3 : (slo : ℝ) * (D * 2 ^ kp) + 2 ^ (P + kn) * (T3 + (Rn : ℝ)) ≤ 2 ^ (P + kn) * T1 := by
    exact_mod_cast h3
  have g4 : 2 ^ (P + kn) * ((T1 : ℝ) + (Rn : ℝ)) ≤ shi * (D * 2 ^ kp) + 2 ^ (P + kn) * T3 := by
    exact_mod_cast h4
  refine ⟨(key g1).trans ?_, le_trans ?_ (key' g2), (key g3).trans ?_, le_trans ?_ (key' g4)⟩ <;>
    gcongr <;> linarith only [c1, c2, s1, s2]

/-- **A passing `trigNOK`**: as `trigOK_sound`, with `-cos θ`. -/
theorem trigNOK_sound {P n kp kn clo chi slo shi : ℕ} (h : trigNOK P n kp kn clo chi slo shi = true) :
    let θ : ℝ := n / 2 ^ 48
    let s : ℝ := 2 ^ P * 2 ^ kn / 2 ^ kp
    (clo : ℝ) ≤ s * -Real.cos θ ∧ s * -Real.cos θ ≤ chi ∧
      (slo : ℝ) ≤ s * Real.sin θ ∧ s * Real.sin θ ≤ shi := by
  intro θ s
  simp only [trigNOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  -- the remainder
  set x : ℂ := (θ : ℂ) * I
  have hθ0 : 0 ≤ θ := by positivity
  have hx : ‖x‖ = θ := by simp [x, Complex.norm_real, abs_of_nonneg hθ0]
  have hb := Complex.exp_bound' (x := x) (n := trigK) (by
    rw [hx]
    have : ((2 * n : ℕ) : ℝ) ≤ ((trigK + 1) * 2 ^ 48 : ℕ) := by exact_mod_cast h0
    push_cast at this
    rw [div_le_iff₀ (by positivity)]; simp only [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast; linarith only [this])
  rw [hx] at hb
  set Sm := ∑ m ∈ range trigK, x ^ m / (m.factorial : ℂ)
  have hR : θ ^ trigK / trigK.factorial * 2 = ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have := tterm_div (n := n) (m := trigK) le_rfl
    unfold tterm at this; simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.div_self
      (Nat.factorial_pos _)] at this
    push_cast at this ⊢
    simp only [θ]; rw [this]; ring
  rw [hR] at hb
  have hre := (tsum_re_im n).1
  have him := (tsum_re_im n).2
  have ex : x = ((n : ℝ) / 2 ^ 48 * I : ℂ) := by simp [x, θ]
  rw [← ex] at hre him
  have hc : |Real.cos θ - Sm.re| ≤ ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have : Real.cos θ = (Complex.exp x).re := by simp [x, Complex.exp_ofReal_mul_I_re]
    rw [this, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hb
  have hs : |Real.sin θ - Sm.im| ≤ ((2 * n ^ trigK : ℕ) : ℝ) / tden := by
    have : Real.sin θ = (Complex.exp x).im := by simp [x, Complex.exp_ofReal_mul_I_im]
    rw [this, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hb
  rw [hre] at hc
  rw [him] at hs
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  -- the comparisons, as reals
  have hD : (0 : ℝ) < tden := by unfold tden; positivity
  generalize hT0 : tpart n 0 = T0 at h1 h2 c1 c2
  generalize hT1 : tpart n 1 = T1 at h3 h4 s1 s2
  generalize hT2 : tpart n 2 = T2 at h1 h2 c1 c2
  generalize hT3 : tpart n 3 = T3 at h3 h4 s1 s2
  generalize hRn : 2 * n ^ trigK = Rn at h1 h2 h3 h4 c1 c2 s1 s2
  generalize hDn : tden = D at h1 h2 h3 h4 c1 c2 s1 s2 hD
  have hs0 : 0 < s := by positivity
  have key : ∀ {lo a b : ℝ}, lo * (D * 2 ^ kp) + 2 ^ (P + kn) * (b + (Rn : ℝ)) ≤ 2 ^ (P + kn) * a →
      lo ≤ s * ((a - b) / D - (Rn : ℝ) / D) := by
    intro lo a b hh
    have e : s * ((a - b) / D - (Rn : ℝ) / D) = 2 ^ (P + kn) * (a - b - (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [s]; rw [pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith only [hh]
  have key' : ∀ {hi a b : ℝ}, 2 ^ (P + kn) * (a + (Rn : ℝ)) ≤ hi * (D * 2 ^ kp) + 2 ^ (P + kn) * b →
      s * ((a - b) / D + (Rn : ℝ) / D) ≤ hi := by
    intro hi a b hh
    have e : s * ((a - b) / D + (Rn : ℝ) / D) = 2 ^ (P + kn) * (a - b + (Rn : ℝ)) / (D * 2 ^ kp) := by
      simp only [s]; rw [pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]; linarith only [hh]
  have g1 : (clo : ℝ) * (D * 2 ^ kp) + 2 ^ (P + kn) * (T0 + (Rn : ℝ)) ≤ 2 ^ (P + kn) * T2 := by
    exact_mod_cast h1
  have g2 : 2 ^ (P + kn) * ((T2 : ℝ) + (Rn : ℝ)) ≤ chi * (D * 2 ^ kp) + 2 ^ (P + kn) * T0 := by
    exact_mod_cast h2
  have g3 : (slo : ℝ) * (D * 2 ^ kp) + 2 ^ (P + kn) * (T3 + (Rn : ℝ)) ≤ 2 ^ (P + kn) * T1 := by
    exact_mod_cast h3
  have g4 : 2 ^ (P + kn) * ((T1 : ℝ) + (Rn : ℝ)) ≤ shi * (D * 2 ^ kp) + 2 ^ (P + kn) * T3 := by
    exact_mod_cast h4
  have hneg : ((T2 : ℝ) - T0) / D = -(((T0 : ℝ) - T2) / D) := by ring
  refine ⟨(key g1).trans (mul_le_mul_of_nonneg_left ?_ hs0.le),
    le_trans (mul_le_mul_of_nonneg_left ?_ hs0.le) (key' g2),
    (key g3).trans (mul_le_mul_of_nonneg_left ?_ hs0.le),
    le_trans (mul_le_mul_of_nonneg_left ?_ hs0.le) (key' g4)⟩ <;>
    linarith only [c1, c2, s1, s2, hneg]

/-- **A passing `trigListOK`**: `cs[i]` encloses `2^P·cos` and `2^P·sin` at `2^i·n·2^-48`. -/
theorem trigListOK_sound {P : ℕ} : ∀ {n : ℕ} {cs : List Mathri.LaneGeo.RQ},
    trigListOK P n cs = true → ∀ i (h : i < cs.length),
      let θ : ℝ := 2 ^ i * (n / 2 ^ 48)
      (cs[i].cLo : ℝ) ≤ 2 ^ P * Real.cos θ ∧ 2 ^ P * Real.cos θ ≤ cs[i].cHi ∧
        (cs[i].sLo : ℝ) ≤ 2 ^ P * Real.sin θ ∧ 2 ^ P * Real.sin θ ≤ cs[i].sHi
  | _, [], _, i, h => absurd h (by simp)
  | n, c :: cs, hc, i, h => by
    simp only [trigListOK, Bool.and_eq_true] at hc
    cases i with
    | zero =>
      have := trigOK_sound hc.1
      simp only [pow_zero, mul_one, div_one] at this
      simpa using this
    | succ i =>
      have := trigListOK_sound hc.2 i (by simpa using h)
      have e : (2 : ℝ) ^ i * (((2 * n : ℕ) : ℝ) / 2 ^ 48) = 2 ^ (i + 1) * (n / 2 ^ 48) := by
        push_cast; ring
      simp only [List.getElem_cons_succ]
      rw [e] at this
      exact this

end Mathri.F32
