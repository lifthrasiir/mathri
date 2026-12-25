/-
The quotient of the first stage of the correctly rounded binary64 `tan`, on real numbers.

With `s = sin X`, `c = cos X` and `m = |s|·|c|`, every error is measured against `m`: an error `σ` of
the sine side and `κ` of the cosine side move `s/c` by `(|σ|·|c| + |κ|·|s|)/m`, relatively, and next to
a zero or a pole only one of the two rows is small. From cheap approximations `sA ≈ s`, `cA ≈ c`, good
to `2^-33`, `q0 = sA/cA` and `inv = 1/cA`, the accurate rows `(sh, sl)`, `(ch, cl)` correct `q0` by
`((sh + sl) - q0·(ch + cl))·inv`, which leaves the product of the two approximations' errors, `2^-66`
(`tq_main`), and the errors of the rows (`tq_rows`) and of the remainder's roundings (`tq_rem`).
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tan

open Mathri.F64

/-- The first quotient and the inverse, from approximations good to `d`. -/
theorem tq_q0 {s c sA cA q0 inv d e : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2 ^ 10) (hs0 : 1 / 2 ^ 62 ≤ |s|) (hc0 : 1 / 2 ^ 62 ≤ |c|)
    (h2 : |cA - c| ≤ d * |c|)
    (h : |sA - s| * |c| + |cA - c| * |s| ≤ d * (|s| * |c|))
    (hc1 : |c| ≤ 1)
    (hq : |q0 - sA / cA| ≤ 1 / 9007199254740992 * |sA / cA| + 1 / 2 ^ 200)
    (he0 : 0 ≤ e) (hi : |inv - 1 / cA| ≤ e * |1 / cA|) :
    |s - q0 * c| ≤ ((1 + 1 / 2 ^ 9) * d + 1 / 2 ^ 50) * |s| ∧
      |inv * c - 1| ≤ (1 + 1 / 2 ^ 9) * d + 2 * e := by
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  have hdc : d * |c| ≤ 1 / 2 ^ 10 * |c| := mul_le_mul_of_nonneg_right hd hcp.le
  have hcA : (1 - 1 / 2 ^ 10) * |c| ≤ |cA| := by
    have := abs_sub_abs_le_abs_sub c cA; rw [abs_sub_comm] at this; linarith only [this, h2, hdc]
  have hcAp : 0 < |cA| := lt_of_lt_of_le (mul_pos (by norm_num) hcp) hcA
  have hcA0 : cA ≠ 0 := abs_pos.1 hcAp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = sA / cA := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = 1 / cA := ⟨_, rfl⟩
  have hQc : Q * cA = sA := by rw [hQ]; field_simp
  have hIc : I * cA = 1 := by rw [hI]; field_simp
  rw [← hQ] at hq; rw [← hI] at hi
  -- divide by `|cA|`, at least `(1 - 9/2^37)·|c|`
  have cancel : ∀ {x M : ℝ}, 0 ≤ M → |x| * |cA| ≤ M * |c| → |x| ≤ (1 + 1 / 2 ^ 9) * M := by
    intro x M hM hx
    have h3 : |x| * ((1 - 1 / 2 ^ 10) * |c|) ≤ M * |c| :=
      (mul_le_mul_of_nonneg_left hcA (abs_nonneg x)).trans hx
    have h4 : |x| * (1 - 1 / 2 ^ 10) ≤ M := le_of_mul_le_mul_right (by linarith only [h3]) hcp
    linarith only [h4, hM, abs_nonneg x]
  have g1 : |s - Q * c| ≤ (1 + 1 / 2 ^ 9) * (d * |s|) := by
    refine cancel (by positivity) ?_
    rw [← abs_mul, show (s - Q * c) * cA = s * (cA - c) - c * (sA - s) by
      rw [sub_mul, show Q * c * cA = c * (Q * cA) by ring, hQc]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith only [h]
  have g2 : |I * c - 1| ≤ (1 + 1 / 2 ^ 9) * (d) := by
    refine cancel hd0 ?_
    rw [← abs_mul, show (I * c - 1) * cA = -(cA - c) by
      rw [sub_mul, show I * c * cA = c * (I * cA) by ring, hIc]; ring, abs_neg]
    exact h2
  have hs0' := abs_nonneg s
  have hds : d * |s| ≤ 1 / 2 ^ 10 * |s| := mul_le_mul_of_nonneg_right hd hs0'
  have gQ : |Q * c| ≤ 2 * |s| := by
    have := abs_sub_abs_le_abs_sub (Q * c) s
    rw [abs_sub_comm] at this; linarith only [this, g1, hds, hs0']
  have gI : |I * c| ≤ 2 := by
    have := abs_le_of_sub g2; rw [abs_one] at this; linarith only [this, hd]
  constructor
  · have k := mul_le_mul_of_nonneg_right hq hcp.le
    rw [← abs_mul, add_mul, mul_assoc, ← abs_mul] at k
    rw [show s - q0 * c = (s - Q * c) - (q0 - Q) * c by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [g1, k, gQ, hs0, hc1]
  · have k := mul_le_mul_of_nonneg_right hi hcp.le
    rw [← abs_mul, mul_assoc, ← abs_mul] at k
    have k2 := mul_le_mul_of_nonneg_left gI he0
    rw [show inv * c - 1 = (I * c - 1) + (inv - I) * c by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [g2, k, k2]

/-- **The reciprocal without a division**: `1/c = c + s·(s/c)` where `s² + c² = 1`. -/
theorem tq_inv {sA cA q0 inv κ : ℝ} (hc0 : 0 < |cA|) (hc1 : |cA| ≤ 2) (hκ1 : κ ≤ 1)
    (hκ : |sA * sA + cA * cA - 1| ≤ κ)
    (hq : |q0 - sA / cA| ≤ 1 / 9007199254740992 * |sA / cA| + 1 / 2 ^ 200)
    (hi : |inv - (q0 * sA + cA)| ≤ 1 / 9007199254740992 * |q0 * sA + cA| + 1 / 2 ^ 200) :
    |inv - 1 / cA| ≤ (κ + 1 / 2 ^ 50) * |1 / cA| := by
  have hcA0 : cA ≠ 0 := abs_pos.1 hc0
  obtain ⟨I, hI⟩ : ∃ I, I = 1 / cA := ⟨_, rfl⟩
  have hQ : sA / cA = sA * I := by rw [hI]; ring
  have hIc : cA * I = 1 := by rw [hI]; field_simp
  rw [← hI]; rw [hQ, abs_mul] at hq
  have hI0 := abs_nonneg I
  have hI2 : 1 / 2 ≤ |I| := by
    have h : |cA| * |I| = 1 := by rw [← abs_mul, hIc, abs_one]
    have := mul_le_mul_of_nonneg_right hc1 hI0; linarith only [this, h]
  obtain ⟨-, k1⟩ := abs_le.1 hκ
  have hss : |sA| * |sA| ≤ 2 := by
    rw [abs_mul_abs_self]; linarith only [k1, hκ1, mul_self_nonneg cA]
  have hs2 : |sA| ≤ 2 := by
    by_contra h; rw [not_le] at h
    have := mul_le_mul h.le h.le (by norm_num) (abs_nonneg sA); linarith only [this, hss]
  have e1 : q0 * sA + cA - I = (sA * sA + cA * cA - 1) * I + (q0 - sA * I) * sA := by
    linear_combination (-cA) * hIc
  have m1 := mul_le_mul_of_nonneg_right hκ hI0
  have m2 := mul_le_mul_of_nonneg_right hq (abs_nonneg sA)
  have m3 := mul_le_mul_of_nonneg_right hss hI0
  have m4 := mul_le_mul_of_nonneg_right hκ1 hI0
  have h1 : |q0 * sA + cA - I| ≤ κ * |I| + 1 / 2 ^ 52 * |I| + 1 / 2 ^ 199 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith only [m1, m2, m3, hs2]
  have h2 := abs_le_of_sub h1
  rw [show inv - I = (inv - (q0 * sA + cA)) + (q0 * sA + cA - I) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hi, h1, h2, m4, hI2]

/-- **The corrected quotient.** `ŝ`, `ĉ` the accurate rows, `rr` their remainder. -/
theorem tq_main {s c sH cH q0 inv rr M1 M2 : ℝ} (hc0 : 0 < |c|)
    (hq : |s - q0 * c| ≤ 1 / 2 ^ 33 * |s|) (hi : |inv * c - 1| ≤ 1 / 2 ^ 33)
    (h1 : |sH - s| * |c| + |cH - c| * |s| ≤ M1 * (|s| * |c|))
    (h2 : |rr - (sH - q0 * cH)| * |c| ≤ M2 * (|s| * |c|))
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM : M1 + M2 ≤ 1 / 2 ^ 60) :
    |q0 + rr * inv - s / c| ≤ (M1 + M2 + 1 / 2 ^ 66 + 1 / 2 ^ 80) * |s / c| ∧
      |rr * inv| ≤ 1 / 2 ^ 32 * |s / c| := by
  have hs0 := abs_nonneg s
  have hcne : c ≠ 0 := abs_pos.1 hc0
  have hm0 : 0 ≤ |s| * |c| := mul_nonneg hs0 hc0.le
  have hMm : (M1 + M2) * (|s| * |c|) ≤ 1 / 2 ^ 60 * (|s| * |c|) := mul_le_mul_of_nonneg_right hM hm0
  have hMm0 : 0 ≤ (M1 + M2) * (|s| * |c|) := mul_nonneg (add_nonneg hM1 hM2) hm0
  -- the remainder without the first quotient's error
  obtain ⟨w, hw⟩ : ∃ w, w = (sH - s) - q0 * (cH - c) + (rr - (sH - q0 * cH)) := ⟨_, rfl⟩
  have hq0 : |q0| * |c| ≤ (1 + 1 / 2 ^ 33) * |s| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (q0 * c) s; rw [abs_sub_comm] at this
    linarith only [this, hq]
  have hwb : |w| * |c| ≤ (1 + 1 / 2 ^ 33) * ((M1 + M2) * (|s| * |c|)) := by
    have k1 : |w| ≤ |sH - s| + |q0| * |cH - c| + |rr - (sH - q0 * cH)| := by
      rw [hw]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
      rw [abs_mul]
    have k2 := mul_le_mul_of_nonneg_right k1 hc0.le
    have k3 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg (cH - c))
    have k4 : 0 ≤ |sH - s| * |c| := mul_nonneg (abs_nonneg _) hc0.le
    have k5 : 0 ≤ |cH - c| * |s| := mul_nonneg (abs_nonneg _) hs0
    have k6 : 0 ≤ |rr - (sH - q0 * cH)| * |c| := mul_nonneg (abs_nonneg _) hc0.le
    linarith only [k2, k3, k4, k5, k6, h1, h2]
  have er : rr = (s - q0 * c) + w := by rw [hw]; ring
  have hinv : |inv * c| ≤ 1 + 1 / 2 ^ 33 := by
    have := abs_le_of_sub hi; rwa [abs_one] at this
  have hdiv : ∀ {x M : ℝ}, |x * c| * |c| ≤ M * (|s| * |c|) → |x| ≤ M * |s / c| := by
    intro x M h
    have h3 : |x * c| ≤ M * |s| := le_of_mul_le_mul_right (by linarith only [h]) hc0
    rw [abs_div, ← mul_div_assoc, le_div_iff₀ hc0, ← abs_mul]; exact h3
  have a1 : |inv * c - 1| * |s - q0 * c| ≤ 1 / 2 ^ 33 * (1 / 2 ^ 33 * |s|) :=
    mul_le_mul hi hq (abs_nonneg _) (by norm_num)
  have a1' := mul_le_mul_of_nonneg_right a1 hc0.le
  have a2 : |inv * c| * (|w| * |c|) ≤ (1 + 1 / 2 ^ 33) * ((1 + 1 / 2 ^ 33) * ((M1 + M2) * (|s| * |c|))) :=
    mul_le_mul hinv hwb (mul_nonneg (abs_nonneg _) hc0.le) (by norm_num)
  constructor
  · refine hdiv ?_
    have e : (q0 + rr * inv - s / c) * c = (inv * c - 1) * (s - q0 * c) + inv * c * w := by
      rw [er]; field_simp; ring
    rw [e]
    have k := mul_le_mul_of_nonneg_right (abs_add_le ((inv * c - 1) * (s - q0 * c)) (inv * c * w)) hc0.le
    rw [abs_mul (inv * c - 1), abs_mul (inv * c) w] at k
    linarith only [k, a1', a2, hMm, hMm0, hm0]
  · refine hdiv ?_
    have e : rr * inv * c = inv * c * (s - q0 * c) + inv * c * w := by rw [er]; ring
    rw [e]
    have k := mul_le_mul_of_nonneg_right (abs_add_le (inv * c * (s - q0 * c)) (inv * c * w)) hc0.le
    rw [abs_mul (inv * c), abs_mul (inv * c) w] at k
    have a3 : |inv * c| * |s - q0 * c| ≤ (1 + 1 / 2 ^ 33) * (1 / 2 ^ 33 * |s|) :=
      mul_le_mul hinv hq (abs_nonneg _) (by norm_num)
    have a3' := mul_le_mul_of_nonneg_right a3 hc0.le
    linarith only [k, a3', a2, hMm, hMm0, hm0]

/-! ## The rows and the remainder -/

/-- **The rows' errors** weighted by the other side: `234/2^69`. -/
theorem tq_rows {s c S C ρ r L X sH cH : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1 / 6561)
    (hm0 : 1 / 2 ^ 63 ≤ |s| * |c|) (hr : 99 / 100 * |r| ≤ |s| * |c|) (hr1 : |r| ≤ 123 / 10000)
    (hW : |S| * |c| + |C| * |s| ≤ 303 / 100 * (|s| * |c|)) (hsc : |s| + |c| ≤ 1 + |s| * |c|)
    (hm1 : |s| * |c| ≤ 1 / 2) (hD : |ρ - r| ≤ 9 / 2 ^ 69 * (|s| * |c|))
    (hL : |L| ≤ 11 / 10 / 2 ^ 14 * (|s| * |c|))
    (hs : |sH - s| ≤ 1 / 9007199254740992 * (563 / 100 * (|S| * X) + 221 / 100 * (|ρ| * X) +
      41 / 10 * |L|) + 1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 + |ρ - r|)
    (hc : |cH - c| ≤ 1 / 9007199254740992 * (563 / 100 * (|C| * X) + 221 / 100 * (|ρ| * X) +
      41 / 10 * |L|) + 1 / 2 ^ 97 * (|C| + |ρ|) + 1 / 2 ^ 170 + |ρ - r|) :
    |sH - s| * |c| + |cH - c| * |s| ≤ 235 / 2 ^ 69 * (|s| * |c|) := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  obtain ⟨m, hm⟩ : ∃ m, m = |s| * |c| := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = |S| * |c| + |C| * |s| := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWd]; positivity
  have h15 : |s| + |c| ≤ 3 / 2 := by linarith only [hsc, hm1]
  have hρ : |ρ| * (|s| + |c|) ≤ 103 / 100 * m := by
    have k0 := abs_le_of_sub hD
    have k1 := mul_le_mul_of_nonneg_right k0 (add_nonneg hs0 hc0)
    have k2 := mul_le_mul_of_nonneg_left hsc (abs_nonneg r)
    have k3 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hs0 hc0)
    have k4 := mul_le_mul_of_nonneg_left h15 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2 ^ 69)
      (mul_nonneg hs0 hc0))
    rw [hm]
    linarith only [k1, k2, k3, k4, hr, hm0]
  have hρ0 : 0 ≤ |ρ| * (|s| + |c|) := by positivity
  have hLm : |L| * (|s| + |c|) ≤ 3 / 2 * (11 / 10 / 2 ^ 14 * m) := by
    have := mul_le_mul hL h15 (add_nonneg hs0 hc0) (by positivity); rw [hm]; linarith only [this]
  have hDm : |ρ - r| * (|s| + |c|) ≤ 3 / 2 * (9 / 2 ^ 69 * m) := by
    have := mul_le_mul hD h15 (add_nonneg hs0 hc0) (by positivity); rw [hm]; linarith only [this]
  have hWX : W * X ≤ 303 / 100 * m * (1 / 6561) := by
    rw [hWd]; rw [hm]; exact mul_le_mul hW h1 h0 (by positivity)
  have hρX : |ρ| * (|s| + |c|) * X ≤ 103 / 100 * m * (1 / 6561) :=
    mul_le_mul hρ h1 h0 (by rw [hm]; positivity)
  have k1 := mul_le_mul_of_nonneg_right hs hc0
  have k2 := mul_le_mul_of_nonneg_right hc hs0
  have e : (1 / 9007199254740992 * (563 / 100 * (|S| * X) + 221 / 100 * (|ρ| * X) + 41 / 10 * |L|) +
      1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 + |ρ - r|) * |c| +
      (1 / 9007199254740992 * (563 / 100 * (|C| * X) + 221 / 100 * (|ρ| * X) + 41 / 10 * |L|) +
      1 / 2 ^ 97 * (|C| + |ρ|) + 1 / 2 ^ 170 + |ρ - r|) * |s| =
      1 / 9007199254740992 * (563 / 100 * (W * X) + 221 / 100 * (|ρ| * (|s| + |c|) * X) +
        41 / 10 * (|L| * (|s| + |c|))) + 1 / 2 ^ 97 * (W + |ρ| * (|s| + |c|)) +
        1 / 2 ^ 170 * (|s| + |c|) + |ρ - r| * (|s| + |c|) := by rw [hWd]; ring
  rw [← hWd, ← hm] at hW
  rw [← hm] at hm0 ⊢
  linarith only [k1, k2, e, hWX, hρX, hLm, hDm, hW, hρ, h15, hm0]

/-- **The remainder's roundings**, weighted: `48/2^69`. -/
theorem tq_rem {s c S C ρ L X sh sl ch cl q0 e1 e2 rr M1 : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1 / 6561)
    (hm0 : 1 / 2 ^ 63 ≤ |s| * |c|) (hc1 : |c| ≤ 1)
    (hW : |S| * |c| + |C| * |s| ≤ 303 / 100 * (|s| * |c|)) (h15 : |s| + |c| ≤ 3 / 2)
    (hρ : |ρ| * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|)) (hL : |L| ≤ 11 / 10 / 2 ^ 14 * (|s| * |c|))
    (hsl : |sl| ≤ 502 / 1000 * (|S| * X) + 168 / 1000 * (|ρ| * X) + 101 / 100 * |L| +
      1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170)
    (hcl : |cl| ≤ 502 / 1000 * (|C| * X) + 168 / 1000 * (|ρ| * X) + 101 / 100 * |L| +
      1 / 2 ^ 47 * (|C| + |ρ|) + 1 / 2 ^ 170)
    (hq : |s - q0 * c| ≤ 1 / 2 ^ 33 * |s|)
    (hR : |sh + sl - s| * |c| + |ch + cl - c| * |s| ≤ M1 * (|s| * |c|)) (hM1 : M1 ≤ 1 / 2 ^ 60)
    (ee1 : |e1 - (sh - q0 * ch)| ≤ 1 / 9007199254740992 * |sh - q0 * ch| + 1 / 2 ^ 200)
    (ee2 : |e2 - (sl - q0 * cl)| ≤ 1 / 9007199254740992 * |sl - q0 * cl| + 1 / 2 ^ 200)
    (er : |rr - (e1 + e2)| ≤ 1 / 9007199254740992 * |e1 + e2| + 1 / 2 ^ 200) :
    |rr - (sh + sl - q0 * (ch + cl))| * |c| ≤ 48 / 2 ^ 69 * (|s| * |c|) := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  obtain ⟨m, hm⟩ : ∃ m, m = |s| * |c| := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = |S| * |c| + |C| * |s| := ⟨_, rfl⟩
  have hq0 : |q0| * |c| ≤ (1 + 1 / 2 ^ 33) * |s| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (q0 * c) s; rw [abs_sub_comm] at this
    linarith only [this, hq]
  have hm00 : 0 ≤ m := by rw [hm]; positivity
  -- the low parts, weighted
  have hLm : |L| * (|s| + |c|) ≤ 3 / 2 * (11 / 10 / 2 ^ 14 * m) := by
    have := mul_le_mul hL h15 (add_nonneg hs0 hc0) (by positivity); rw [hm]; linarith only [this]
  have hWX : W * X ≤ 303 / 100 * m * (1 / 6561) := by
    rw [hWd]; rw [hm]; exact mul_le_mul hW h1 h0 (by positivity)
  have hρX : |ρ| * (|s| + |c|) * X ≤ 103 / 100 * m * (1 / 6561) :=
    mul_le_mul (by rw [hm]; exact hρ) h1 h0 (by positivity)
  have hlow : |sl| * |c| + |cl| * |s| ≤ 362 / 1000000 * m := by
    have k1 := mul_le_mul_of_nonneg_right hsl hc0
    have k2 := mul_le_mul_of_nonneg_right hcl hs0
    have e : (502 / 1000 * (|S| * X) + 168 / 1000 * (|ρ| * X) + 101 / 100 * |L| +
        1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170) * |c| + (502 / 1000 * (|C| * X) +
        168 / 1000 * (|ρ| * X) + 101 / 100 * |L| + 1 / 2 ^ 47 * (|C| + |ρ|) + 1 / 2 ^ 170) * |s| =
        502 / 1000 * (W * X) + 168 / 1000 * (|ρ| * (|s| + |c|) * X) +
          101 / 100 * (|L| * (|s| + |c|)) + 1 / 2 ^ 47 * (W + |ρ| * (|s| + |c|)) +
          1 / 2 ^ 170 * (|s| + |c|) := by rw [hWd]; ring
    rw [← hWd] at hW
    rw [← hm] at hW hρ hm0
    linarith only [k1, k2, e, hWX, hρX, hLm, hW, hρ, h15, hm0]
  have hsl0 : 0 ≤ |sl| * |c| := by positivity
  have hcl0 : 0 ≤ |cl| * |s| := by positivity
  have hP2 : |sl - q0 * cl| * |c| ≤ 363 / 1000000 * m := by
    have k1 := mul_le_mul_of_nonneg_right (abs_sub sl (q0 * cl)) hc0
    rw [abs_mul q0 cl] at k1
    have k2 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg cl)
    linarith only [k1, k2, hlow, hsl0, hcl0, hm00]
  -- the whole remainder
  have hMm : M1 * (|s| * |c|) ≤ 1 / 2 ^ 60 * m := by
    rw [hm]; exact mul_le_mul_of_nonneg_right hM1 (by positivity)
  have hG : |sh + sl - q0 * (ch + cl)| * |c| ≤ 1 / 2 ^ 32 * m := by
    have k0 : |sh + sl - q0 * (ch + cl)| ≤ |s - q0 * c| + |sh + sl - s| + |q0| * |ch + cl - c| := by
      rw [show sh + sl - q0 * (ch + cl) = (s - q0 * c) + (sh + sl - s) - q0 * (ch + cl - c) by ring]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul]
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    have k2 := mul_le_mul_of_nonneg_right hq hc0
    have k3 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg (ch + cl - c))
    have k4 : 0 ≤ |sh + sl - s| * |c| := by positivity
    have k5 : 0 ≤ |ch + cl - c| * |s| := by positivity
    rw [mul_assoc, ← hm] at k2
    linarith only [k1, k2, k3, k4, k5, hR, hMm, hm00]
  have hP1 : |sh - q0 * ch| * |c| ≤ 364 / 1000000 * m := by
    have k0 : |sh - q0 * ch| ≤ |sh + sl - q0 * (ch + cl)| + |sl - q0 * cl| := by
      rw [show sh - q0 * ch = (sh + sl - q0 * (ch + cl)) - (sl - q0 * cl) by ring]
      exact abs_sub _ _
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    linarith only [k1, hG, hP2, hm00]
  have c1 := mul_le_mul_of_nonneg_right ee1 hc0
  have c2 := mul_le_mul_of_nonneg_right ee2 hc0
  have c3 := mul_le_mul_of_nonneg_right er hc0
  have hE : |e1 + e2| * |c| ≤ 1 / 2 ^ 31 * m := by
    have k0 : |e1 + e2| ≤ |sh + sl - q0 * (ch + cl)| + |e1 - (sh - q0 * ch)| +
        |e2 - (sl - q0 * cl)| := by
      rw [show e1 + e2 = (sh + sl - q0 * (ch + cl)) + (e1 - (sh - q0 * ch)) +
        (e2 - (sl - q0 * cl)) by ring]
      exact abs_add_three _ _ _
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    rw [← hm] at hm0
    linarith only [k1, hG, c1, c2, hP1, hP2, hm0, hc1]
  have k0 : |rr - (sh + sl - q0 * (ch + cl))| ≤ |rr - (e1 + e2)| + |e1 - (sh - q0 * ch)| +
      |e2 - (sl - q0 * cl)| := by
    rw [show rr - (sh + sl - q0 * (ch + cl)) = (rr - (e1 + e2)) + (e1 - (sh - q0 * ch)) +
      (e2 - (sl - q0 * cl)) by ring]
    exact abs_add_three _ _ _
  have k1 := mul_le_mul_of_nonneg_right k0 hc0
  rw [← hm] at hm0 ⊢
  linarith only [k1, c1, c2, c3, hE, hP1, hP2, hm0, hc1]

end Mathri.Tan
