/-
The error of the first stage of the correctly rounded binary64 `tanh` (`Mathri.Sinh.tanhQuickTL`), on
the reals: the computed `l` with `tanh (c + R) ≈ T + l`, for the table's `T + Tl ≈ tanh c`,
`A + Al ≈ 1 - tanh² c` and `|R| ≤ 1/32` (`tq_err`): within `1.45·2^-53·|l| + 2^-101`.

    w = R²;  P ≈ 1 + 2w/21;  Q ≈ 1 + 3w/7 + w²/105;  h ≈ P - Q;  v = T·R
    g = (h - v·P)/(Q + v·P);  z = A·R;  l = A·R + (z·g + (R·Al + Tl))

`l`'s own rounding is one unit; `g`, below `1/30`, costs `0.24` with its five roundings (`tq_g`), and
the convergent, the dropped `Al·g` and `Tl` in `g` the rest (`tq_formula`).
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathri.Sinh.F64.CR.TanhQuickConv
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64

/-- The unit of the relative errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-- The exact quotient. -/
noncomputable def tqG (T R : ℝ) : ℝ :=
  (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) - T * R * (1 + 2 / 21 * R ^ 2)) /
    (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * (1 + 2 / 21 * R ^ 2))

private theorem sq_le {R : ℝ} (hR : |R| ≤ 1 / 32) : 0 ≤ R ^ 2 ∧ R ^ 2 ≤ 1 / 1024 := by
  refine ⟨by positivity, ?_⟩
  rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg R) hR 2; norm_num at this ⊢; exact this

private theorem tq_den {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32) :
    |T * R * (1 + 2 / 21 * R ^ 2)| ≤ 31254 / 10 ^ 6 ∧
    96874 / 10 ^ 5 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * (1 + 2 / 21 * R ^ 2) := by
  obtain ⟨w0, w1⟩ := sq_le hR
  have hv : |T * R| ≤ 1 * (1 / 32) := pm (by rw [abs_of_nonneg hT0]; exact hT1) hR
  have hP : |1 + 2 / 21 * R ^ 2| ≤ 10001 / 10000 := by
    rw [abs_of_nonneg (by positivity)]; linarith only [w1]
  have h := pm hv hP
  refine ⟨h.trans (by norm_num), ?_⟩
  have : 0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) := by positivity
  have := (abs_le.1 h).1
  linarith only [this, ‹0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2)›]

theorem tq_G_le {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32) :
    |tqG T R| ≤ 326 / 10 ^ 4 := by
  obtain ⟨w0, w1⟩ := sq_le hR
  obtain ⟨hv, hD⟩ := tq_den hT0 hT1 hR
  unfold tqG
  have hD0 : 0 < 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * (1 + 2 / 21 * R ^ 2) := by
    linarith only [hD]
  rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have h2 : |-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ 1 / 1024 * (1 / 3 + 1 / 105 * (1 / 1024)) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul w1 (by linarith only [w1]) (by positivity) (by norm_num)
  have := abs_sub (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) (T * R * (1 + 2 / 21 * R ^ 2))
  linarith only [this, h2, hv, hD]

/-- **The quotient with its roundings.** -/
theorem tq_g {T R w c1 c2 c3 c4 c5 P q Q h1 h v n D g : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hR : |R| ≤ 1 / 32) (k1 : |c1 - 2 / 21| ≤ 1 / 2 ^ 56) (k2 : |c2 - 1 / 105| ≤ 1 / 2 ^ 58)
    (k3 : |c3 - 3 / 7| ≤ 1 / 2 ^ 54) (k4 : |c4 + 1 / 105| ≤ 1 / 2 ^ 58) (k5 : |c5 + 1 / 3| ≤ 1 / 2 ^ 54)
    (ew : |w - R ^ 2| ≤ e₅₃ / 1000) (eP : |P - (w * c1 + 1)| ≤ e₅₃ * (1001 / 1000))
    (eq : |q - (w * c2 + c3)| ≤ e₅₃) (eQ : |Q - (w * q + 1)| ≤ e₅₃ * (1001 / 1000))
    (e1 : |h1 - (w * c4 + c5)| ≤ e₅₃) (eh : |h - w * h1| ≤ e₅₃ / 1000)
    (ev : |v - T * R| ≤ e₅₃ / 31) (en : |n - (-v * P + h)| ≤ e₅₃ / 31)
    (eD : |D - (v * P + Q)| ≤ e₅₃ * (1001 / 1000)) (eg : |g - n / D| ≤ e₅₃ / 29) :
    |g - tqG T R| ≤ e₅₃ * (212 / 1000) := by
  obtain ⟨w0, w1⟩ := sq_le hR
  obtain ⟨hv0, hD0⟩ := tq_den hT0 hT1 hR
  have hG := tq_G_le hT0 hT1 hR
  set W := R ^ 2
  have hW : |W| ≤ 1 / 1024 := by rw [abs_of_nonneg w0]; exact w1
  have hw : |w| ≤ 1 / 1023 := by have := abs_le_of_sub ew; linarith only [this, hW]
  -- P
  have dP : |P - (1 + 2 / 21 * W)| ≤ e₅₃ * (1002 / 1000) := by
    have m1 := pm hw k1
    have e : P - (1 + 2 / 21 * W) = (P - (w * c1 + 1)) + w * (c1 - 2 / 21) + 2 / 21 * (w - W) := by ring
    rw [e]
    have a1 := abs_add_le ((P - (w * c1 + 1)) + w * (c1 - 2 / 21)) (2 / 21 * (w - W))
    have a2 := abs_add_le (P - (w * c1 + 1)) (w * (c1 - 2 / 21))
    rw [abs_mul (2 / 21) (w - W), abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21)] at a1
    linarith only [a1, a2, eP, m1, ew]
  -- Q
  have hq0 : |w * c2 + c3| ≤ 1 / 2 := by
    have b2 : |c2| ≤ 1 / 100 := by have := abs_le_of_sub k2; norm_num at this ⊢; linarith only [this]
    have b3 : |c3| ≤ 43 / 100 := by have := abs_le_of_sub k3; norm_num at this ⊢; linarith only [this]
    exact (abs_add_le _ _).trans ((add_le_add (pm hw b2) b3).trans (by norm_num))
  have hq : |q| ≤ 1 := by have := abs_le_of_sub eq; linarith only [this, hq0]
  have dq : |q - (3 / 7 + 1 / 105 * W)| ≤ e₅₃ * 2 := by
    have m1 := pm hw k2
    have e : q - (3 / 7 + 1 / 105 * W) =
        (q - (w * c2 + c3)) + w * (c2 - 1 / 105) + (c3 - 3 / 7) + 1 / 105 * (w - W) := by ring
    rw [e]
    have a1 := abs_add4 (q - (w * c2 + c3)) (w * (c2 - 1 / 105)) (c3 - 3 / 7) (1 / 105 * (w - W))
    rw [abs_mul (1 / 105) (w - W), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at a1
    linarith only [a1, eq, m1, k3, ew]
  have dQ : |Q - (1 + W * (3 / 7 + 1 / 105 * W))| ≤ e₅₃ * (1006 / 1000) := by
    have m1 := pm ew hq
    have m2 := pm hW dq
    have e : Q - (1 + W * (3 / 7 + 1 / 105 * W)) =
        (Q - (w * q + 1)) + (w - W) * q + W * (q - (3 / 7 + 1 / 105 * W)) := by ring
    rw [e]
    have a1 := abs_add_le ((Q - (w * q + 1)) + (w - W) * q) (W * (q - (3 / 7 + 1 / 105 * W)))
    have a2 := abs_add_le (Q - (w * q + 1)) ((w - W) * q)
    linarith only [a1, a2, eQ, m1, m2]
  -- h
  have hh0 : |w * c4 + c5| ≤ 2 / 5 := by
    have b4 : |c4| ≤ 1 / 100 := by
      obtain ⟨a, b⟩ := abs_le.1 k4
      rw [abs_le]; constructor <;> linarith only [a, b]
    have b5 : |c5| ≤ 34 / 100 := by
      obtain ⟨a, b⟩ := abs_le.1 k5
      rw [abs_le]; constructor <;> linarith only [a, b]
    exact (abs_add_le _ _).trans ((add_le_add (pm hw b4) b5).trans (by norm_num))
  have hh1 : |h1| ≤ 1 := by have := abs_le_of_sub e1; linarith only [this, hh0]
  have d1 : |h1 - -(1 / 3 + 1 / 105 * W)| ≤ e₅₃ * 2 := by
    have m1 := pm hw k4
    have e : h1 - -(1 / 3 + 1 / 105 * W) =
        (h1 - (w * c4 + c5)) + w * (c4 + 1 / 105) + (c5 + 1 / 3) + -(1 / 105) * (w - W) := by ring
    rw [e]
    have a1 := abs_add4 (h1 - (w * c4 + c5)) (w * (c4 + 1 / 105)) (c5 + 1 / 3) (-(1 / 105) * (w - W))
    rw [abs_mul (-(1 / 105)) (w - W), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at a1
    linarith only [a1, e1, m1, k5, ew]
  have dh : |h - -(W * (1 / 3 + 1 / 105 * W))| ≤ e₅₃ * (4 / 1000) := by
    have m1 := pm ew hh1
    have m2 := pm hW d1
    have e : h - -(W * (1 / 3 + 1 / 105 * W)) =
        (h - w * h1) + (w - W) * h1 + W * (h1 - -(1 / 3 + 1 / 105 * W)) := by ring
    rw [e]
    have a1 := abs_add_le ((h - w * h1) + (w - W) * h1) (W * (h1 - -(1 / 3 + 1 / 105 * W)))
    have a2 := abs_add_le (h - w * h1) ((w - W) * h1)
    linarith only [a1, a2, eh, m1, m2]
  -- v·P
  have hTa : |T| ≤ 1 := by rw [abs_of_nonneg hT0]; exact hT1
  have hv : |T * R| ≤ 1 / 32 := (pm hTa hR).trans (by norm_num)
  have hP2 : |P| ≤ 1001 / 1000 := by
    have h0 : |1 + 2 / 21 * W| ≤ 10001 / 10000 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [w1]
    have := abs_le_of_sub dP; linarith only [this, h0]
  have dvP : |v * P - T * R * (1 + 2 / 21 * W)| ≤ e₅₃ * (637 / 10000) := by
    have m1 := pm ev hP2
    have m2 := pm hv dP
    have e : v * P - T * R * (1 + 2 / 21 * W) = (v - T * R) * P + T * R * (P - (1 + 2 / 21 * W)) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [m1, m2]
  -- the numerator and the denominator
  set N0 := -(W * (1 / 3 + 1 / 105 * W)) - T * R * (1 + 2 / 21 * W) with hN0
  set D0 := 1 + W * (3 / 7 + 1 / 105 * W) + T * R * (1 + 2 / 21 * W) with hD0d
  have dn : |n - N0| ≤ e₅₃ * (1001 / 10000) := by
    have e : n - N0 = (n - (-v * P + h)) + -(v * P - T * R * (1 + 2 / 21 * W)) +
        (h - -(W * (1 / 3 + 1 / 105 * W))) := by rw [hN0]; ring
    rw [e]
    have a1 := abs_add_le ((n - (-v * P + h)) + -(v * P - T * R * (1 + 2 / 21 * W)))
      (h - -(W * (1 / 3 + 1 / 105 * W)))
    have a2 := abs_add_le (n - (-v * P + h)) (-(v * P - T * R * (1 + 2 / 21 * W)))
    rw [abs_neg] at a2
    linarith only [a1, a2, en, dvP, dh]
  have dD : |D - D0| ≤ e₅₃ * (2072 / 1000) := by
    have e : D - D0 = (D - (v * P + Q)) + (v * P - T * R * (1 + 2 / 21 * W)) +
        (Q - (1 + W * (3 / 7 + 1 / 105 * W))) := by rw [hD0d]; ring
    rw [e]
    have a1 := abs_add_le ((D - (v * P + Q)) + (v * P - T * R * (1 + 2 / 21 * W)))
      (Q - (1 + W * (3 / 7 + 1 / 105 * W)))
    have a2 := abs_add_le (D - (v * P + Q)) (v * P - T * R * (1 + 2 / 21 * W))
    linarith only [a1, a2, eD, dvP, dQ]
  have hGe : tqG T R = N0 / D0 := rfl
  have hD0' : D0 ≠ 0 := by linarith only [hD0]
  have hD1 : 9687 / 10000 ≤ D := by have := (abs_le.1 dD).1; linarith only [this, hD0]
  have hDp : 0 < D := by linarith only [hD1]
  have dq2 : |n / D - tqG T R| ≤ e₅₃ * (1739 / 10000) := by
    have e : n / D - tqG T R = ((n - N0) - tqG T R * (D - D0)) / D := by
      have : tqG T R * D0 = N0 := by rw [hGe]; field_simp
      field_simp; linear_combination -this
    rw [e, abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    have a1 := abs_sub (n - N0) (tqG T R * (D - D0))
    have m := pm hG dD
    linarith only [a1, m, dn, hD1]
  rw [show g - tqG T R = (g - n / D) + (n / D - tqG T R) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [eg, dq2]

/-- **The formula**, with the table's values and the convergent for `tanh R`. -/
theorem tq_formula {T Tl A Al R c : ℝ} (hT0 : 1 / 20 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hA0 : 0 < A) (hAl : |Al| ≤ A / 2 ^ 53)
    (tT : |T + Tl - Real.tanh c| ≤ 1 / 2 ^ 104) (tA : |A + Al - (1 - Real.tanh c ^ 2)| ≤ 1 / 2 ^ 101) :
    |T + (A * R + (A * R * tqG T R + (R * Al + Tl))) - Real.tanh (c + R)| ≤
      e₅₃ * (152 / 1000) * |A * R| + 1 / 2 ^ 102 := by
  obtain ⟨w0, w1⟩ := sq_le hR
  obtain ⟨hv0, hD0⟩ := tq_den (by linarith only [hT0]) hT1 hR
  have hG := tq_G_le (by linarith only [hT0]) hT1 hR
  have hconv := tanh_conv (hR.trans (by norm_num))
  have hadd := tanh_add' c R
  set Th := Real.tanh c
  set τ := Real.tanh R
  set P := 1 + 2 / 21 * R ^ 2 with hP
  set Q := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) with hQ
  set τ' := R * P / Q with hτ'
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) := by positivity
    rw [hQ]; linarith only [this]
  have hQ0 : Q ≠ 0 := by linarith only [hQ1]
  -- `τ'` and `τ` near `R`
  have hPa : |P| ≤ 10001 / 10000 := by
    rw [hP, abs_of_nonneg (by positivity)]; linarith only [w1]
  have t1 : |τ'| ≤ 10001 / 10000 * |R| := by
    rw [hτ', abs_div, abs_mul, abs_of_pos (by linarith only [hQ1] : 0 < Q),
      div_le_iff₀ (by linarith only [hQ1])]
    have a := mul_le_mul_of_nonneg_left hPa (abs_nonneg R)
    have b := mul_le_mul_of_nonneg_left hQ1 (by positivity : 0 ≤ 10001 / 10000 * |R|)
    linarith only [a, b]
  have cv : |τ - τ'| ≤ e₅₃ * (92 / 1000) * |R| := by
    refine hconv.trans ?_
    have : (R ^ 2) ^ 4 / 90000 ≤ e₅₃ * (92 / 1000) := by
      have := pow_le_pow_left₀ w0 w1 4; norm_num at this ⊢; linarith only [this]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hRa := abs_nonneg R
  have t2 : |τ| ≤ 10002 / 10000 * |R| := by
    have := abs_le_of_sub cv; linarith only [this, t1, hRa]
  -- `F(τ)` against `R·(1 + G)`
  have hTT : |T - Th| ≤ 1 / 2 ^ 53 := by
    rw [show T - Th = (T + Tl - Th) - Tl by ring]
    refine (abs_sub _ _).trans ?_; norm_num at tT hTl ⊢; linarith only [tT, hTl]
  have hThb : |Th| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub Th T
    rw [abs_sub_comm, abs_of_pos (by linarith only [hT0] : 0 < T)] at this
    linarith only [this, hTT, hT1]
  have d1 : 9687 / 10000 ≤ 1 + Th * τ := by
    have := pm hThb (t2.trans (mul_le_mul_of_nonneg_left hR (by norm_num)))
    have := (abs_le.1 this).1; norm_num at this ⊢; linarith only [this]
  have d2 : 9687 / 10000 ≤ 1 + T * τ' := by
    have hTa : |T| ≤ 1 := by rw [abs_of_pos (by linarith only [hT0])]; exact hT1
    have := pm hTa (t1.trans (mul_le_mul_of_nonneg_left hR (by norm_num)))
    have := (abs_le.1 this).1; norm_num at this ⊢; linarith only [this]
  have hGe : R * (1 + tqG T R) = τ' / (1 + T * τ') := by
    have hD : Q + T * R * P ≠ 0 := ne_of_gt (by linarith only [hD0])
    have e1 : 1 + T * τ' = (Q + T * R * P) / Q := by rw [hτ']; field_simp
    have e2 : 1 + tqG T R = P / (Q + T * R * P) := by
      unfold tqG
      change 1 + (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) - T * R * P) / (Q + T * R * P) = _
      rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD, hQ, hP]; ring
    rw [e1, e2, hτ']; field_simp
  have dF : |τ / (1 + Th * τ) - R * (1 + tqG T R)| ≤ e₅₃ * (116 / 1000) * |R| := by
    rw [hGe]
    have p1 : 0 < 1 + Th * τ := by linarith only [d1]
    have p2 : 0 < 1 + T * τ' := by linarith only [d2]
    have e : τ / (1 + Th * τ) - τ' / (1 + T * τ') =
        ((τ - τ') + τ * (τ' * (T - Th))) / ((1 + Th * τ) * (1 + T * τ')) := by
      rw [div_sub_div _ _ p1.ne' p2.ne']; congr 1; ring
    rw [e, abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    have hd : 938 / 1000 ≤ (1 + Th * τ) * (1 + T * τ') := by
      have := mul_le_mul d1 d2 (by norm_num) p1.le; linarith only [this]
    have t1' : |τ'| ≤ 3126 / 10 ^ 5 := t1.trans (by linarith only [hR])
    -- `T` differs from `tanh c` by half a unit
    have hTT' : |T - Th| ≤ e₅₃ * (501 / 1000) := by
      rw [show T - Th = (T + Tl - Th) - Tl by ring]
      refine (abs_sub _ _).trans ?_; norm_num at tT hTl ⊢; linarith only [tT, hTl]
    have m := pm t2 (pm t1' hTT')
    have a := abs_add_le (τ - τ') (τ * (τ' * (T - Th)))
    have b := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ e₅₃ * (116 / 1000) * |R|)
    linarith only [a, m, cv, b, hRa]
  -- together
  have hF : |τ / (1 + Th * τ)| ≤ 34 / 1000 := by
    have h1 : |R * (1 + tqG T R)| ≤ 1 / 32 * (1 + 326 / 10 ^ 4) :=
      pm hR ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [hG]))
    have := abs_le_of_sub dF; linarith only [this, h1, hR]
  have hAR : |A * R| = A * |R| := by rw [abs_mul, abs_of_pos hA0]
  have e : T + (A * R + (A * R * tqG T R + (R * Al + Tl))) - Real.tanh (c + R) =
      (T + Tl - Th) + -(A * (τ / (1 + Th * τ) - R * (1 + tqG T R))) +
        (A + Al - (1 - Th ^ 2)) * (τ / (1 + Th * τ)) +
        -(Al * (τ / (1 + Th * τ) - R * (1 + tqG T R)) + Al * (R * tqG T R)) := by
    rw [hadd]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  rw [abs_neg, abs_neg]
  have m1 : |A * (τ / (1 + Th * τ) - R * (1 + tqG T R))| ≤ A * (e₅₃ * (116 / 1000) * |R|) :=
    pm (abs_of_pos hA0).le dF
  have m2 := pm tA hF
  have m3 := pm hAl dF
  have m4 : |Al * (R * tqG T R)| ≤ A / 2 ^ 53 * (|R| * (326 / 10 ^ 4)) := pm hAl (pm le_rfl hG)
  have a1 := abs_add_le (Al * (τ / (1 + Th * τ) - R * (1 + tqG T R))) (Al * (R * tqG T R))
  have hA' : 0 ≤ A * |R| := by positivity
  rw [hAR]
  norm_num at tT m1 m2 m3 m4 a1 ⊢; linarith only [tT, m1, m2, m3, m4, a1, hA']

/-- **The error of `T + l`.** -/
theorem tq_err {T Tl A Al R c g z i j l : ℝ} (hT0 : 1 / 20 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hA0 : 0 < A) (hA1 : A ≤ 1) (hAl : |Al| ≤ A / 2 ^ 53)
    (tT : |T + Tl - Real.tanh c| ≤ 1 / 2 ^ 104) (tA : |A + Al - (1 - Real.tanh c ^ 2)| ≤ 1 / 2 ^ 101)
    (eg : |g - tqG T R| ≤ e₅₃ * (212 / 1000)) (ez : |z - A * R| ≤ e₅₃ * |A * R| + 1 / 2 ^ 200)
    (ei : |i - (R * Al + Tl)| ≤ 1 / 2 ^ 106) (ej : |j - (z * g + i)| ≤ e₅₃ * |z * g + i| + 1 / 2 ^ 200)
    (el : |l - (A * R + j)| ≤ e₅₃ * |A * R + j| + 1 / 2 ^ 200) :
    |T + l - Real.tanh (c + R)| ≤ e₅₃ * (145 / 100) * |l| + 1 / 2 ^ 101 ∧ |l| ≤ 34 / 1000 := by
  have hG := tq_G_le (by linarith only [hT0]) hT1 hR
  have hF := tq_formula hT0 hT1 hR hTl hA0 hAl tT tA
  set G := tqG T R
  set X := |A * R| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hXs : X ≤ 1 / 32 := by
    rw [hX, abs_mul, abs_of_pos hA0]
    have := mul_le_mul hA1 hR (abs_nonneg _) (by norm_num); linarith only [this]
  have hz : |z| ≤ X * (1 + e₅₃) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ez; linarith only [this]
  have hg : |g| ≤ 327 / 10 ^ 4 := by have := abs_le_of_sub eg; linarith only [this, hG]
  have hi0 : |R * Al + Tl| ≤ 1 / 2 ^ 53 := by
    have h1 : |R * Al| ≤ 1 / 32 * (1 / 2 ^ 53) :=
      pm hR (hAl.trans (div_le_div_of_nonneg_right hA1 (by positivity)))
    refine (abs_add_le _ _).trans ?_; norm_num at h1 hTl ⊢; linarith only [h1, hTl]
  have hi : |i| ≤ 1 / 2 ^ 52 := by
    have := abs_le_of_sub ei; norm_num at this hi0 ⊢; linarith only [this, hi0]
  -- `z·g` against `A·R·G`
  have dzg : |z * g - A * R * G| ≤ e₅₃ * (245 / 1000) * X + 1 / 2 ^ 200 := by
    have m1 := pm ez hg
    have m2 := pm (le_refl |A * R|) eg
    rw [show z * g - A * R * G = (z - A * R) * g + A * R * (g - G) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [m1, m2, hX0]
  have hzg : |z * g + i| ≤ 328 / 10 ^ 4 * X + 1 / 2 ^ 51 := by
    have m := pm hz hg
    refine (abs_add_le _ _).trans ?_; norm_num at m hi ⊢; linarith only [m, hi, hX0]
  set L0 := A * R + (A * R * G + (R * Al + Tl)) with hL0
  have dj : |A * R + j - L0| ≤ e₅₃ * (278 / 1000) * X + 1 / 2 ^ 103 := by
    have e : A * R + j - L0 = (j - (z * g + i)) + (z * g - A * R * G) + (i - (R * Al + Tl)) := by
      rw [hL0]; ring
    rw [e]
    have a1 := abs_add_le ((j - (z * g + i)) + (z * g - A * R * G)) (i - (R * Al + Tl))
    have a2 := abs_add_le (j - (z * g + i)) (z * g - A * R * G)
    norm_num at a1 a2 ej dzg ei hzg ⊢; linarith only [a1, a2, ej, dzg, ei, hzg, hX0]
  -- `A·R` against `l`
  have hj : |j| ≤ 329 / 10 ^ 4 * X + 1 / 2 ^ 50 := by
    have := abs_le_of_sub ej; norm_num at this hzg ⊢; linarith only [this, hzg, hX0]
  have hY1 : |A * R + j| ≤ (1 + 329 / 10 ^ 4) * X + 1 / 2 ^ 50 := by
    refine (abs_add_le _ _).trans ?_; linarith only [hj]
  have hY2 : (1 - 329 / 10 ^ 4) * X - 1 / 2 ^ 50 ≤ |A * R + j| := by
    have := abs_sub_abs_le_abs_sub (A * R) (-j)
    rw [abs_neg, sub_neg_eq_add] at this; linarith only [this, hj]
  have hl1 : |A * R + j| * (1 - e₅₃) ≤ |l| + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (A * R + j) l
    rw [abs_sub_comm] at this; linarith only [this, el]
  have hY0 := abs_nonneg (A * R + j)
  have hl0 := abs_nonneg l
  have hYl : |A * R + j| ≤ 1001 / 1000 * |l| + 1 / 2 ^ 199 := by
    norm_num at hl1 ⊢; linarith only [hl1, hl0, hY0]
  have hXl : X ≤ 1036 / 1000 * |l| + 1 / 2 ^ 49 := by
    norm_num at hY2 hYl ⊢; linarith only [hY2, hYl, hl0]
  constructor
  · have e : T + l - Real.tanh (c + R) =
        (l - (A * R + j)) + (A * R + j - L0) + (T + L0 - Real.tanh (c + R)) := by ring
    rw [e]
    have a1 := abs_add_le ((l - (A * R + j)) + (A * R + j - L0)) (T + L0 - Real.tanh (c + R))
    have a2 := abs_add_le (l - (A * R + j)) (A * R + j - L0)
    norm_num at a1 a2 el dj hF hXl hYl ⊢
    linarith only [a1, a2, el, dj, hF, hXl, hYl, hl0]
  · have := abs_le_of_sub el
    norm_num at this hY1 ⊢; linarith only [this, hY1, hXs]

end Mathri.Sinh
