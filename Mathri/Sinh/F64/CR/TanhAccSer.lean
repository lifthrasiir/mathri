/-
The series of the binary64 `tanh` accurate path is accurate (`thSer_spec`): on the word `w` of
`a ∈ [2^-27, 1/8)`, `Y1/X1` of `Mathri.Sinh.thSerXY` is within `2^-120·tanh a` of `tanh a`.

With `Ce`, `So` the even and odd parts of `exp` to degree `21` at `s = a²`, `sinh a` and `cosh a`
are within `a^22/2^69` of `a·So` and `Ce` (`Mathri.Sinh.thCR_exp22`), `a·So ≤ Ce`, `Ce ≥ 1`, so
`a·So/Ce` is within `a^22/2^68 ≤ 2^-122·tanh a` of `tanh a` (`thCR_ser_tanh`). Horner's schemes
are within `4` of `F·Ce` and `F·So`, which moves the quotient by less than `2^-122·tanh a`.
-/
module

public import Mathri.Sinh.F64.CR.TanhAccPoly
public import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.Atan (aF arcA)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `Ce(s)` and `So(s)`. -/
noncomputable abbrev thCe (s : ℝ) : ℝ := thCRP (fun k => 2 * k) 0 11 s
noncomputable abbrev thSo (s : ℝ) : ℝ := thCRP (fun k => 2 * k + 1) 0 11 s

theorem thCR_tanh_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 8) : a / 2 ≤ Real.tanh a := by
  have h := abs_le.1 (tanh_tiny_nonneg h0 h1)
  have : a ^ 3 ≤ a * (1 / 64) := by
    rw [show a ^ 3 = a * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h0, h1]) h0
  linarith only [h.1, this, h0]

/-- **The series against `tanh`** on `(0, 1/8]`. -/
private theorem thCR_ser_tanh {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 8) :
    |a * thSo (a ^ 2) / thCe (a ^ 2) - Real.tanh a| ≤ Real.tanh a / 2 ^ 122 := by
  have hs := sq_nonneg a
  have hC := thCR_even_ge hs
  have hSC := thCR_odd_le hs
  have hS0 := thCRP_nonneg (fun k => 2 * k + 1) hs 11 0
  have e1 := thCR_exp22 (x := a) (by rw [abs_of_pos h0]; linarith only [h1])
  have e2 := thCR_exp22 (x := -a) (by rw [abs_neg, abs_of_pos h0]; linarith only [h1])
  rw [abs_of_pos h0] at e1
  rw [abs_neg, abs_of_pos h0, neg_sq] at e2
  set Ce := thCe (a ^ 2)
  set So := thSo (a ^ 2)
  have hch : 1 ≤ Real.cosh a := Real.one_le_cosh a
  set η := a ^ 22 / 2 ^ 69 with hη
  have hη0 : 0 ≤ η := by positivity
  -- `sinh = a·So + e₁`, `cosh = Ce + e₂`
  have ha1 : a ≤ 1 := by linarith only [h1]
  have hS : |Real.sinh a - a * So| ≤ η := by
    rw [Real.sinh_eq]
    have := abs_sub (Real.exp a - (Ce + a * So)) (Real.exp (-a) - (Ce + -a * So))
    have e : (Real.exp a - Real.exp (-a)) / 2 - a * So =
        ((Real.exp a - (Ce + a * So)) - (Real.exp (-a) - (Ce + -a * So))) / 2 := by ring
    rw [e, abs_div, abs_two]; linarith only [this, e1, e2]
  have hCh : |Real.cosh a - Ce| ≤ η := by
    rw [Real.cosh_eq]
    have := abs_add_le (Real.exp a - (Ce + a * So)) (Real.exp (-a) - (Ce + -a * So))
    have e : (Real.exp a + Real.exp (-a)) / 2 - Ce =
        ((Real.exp a - (Ce + a * So)) + (Real.exp (-a) - (Ce + -a * So))) / 2 := by ring
    rw [e, abs_div, abs_two]; linarith only [this, e1, e2]
  have haS : a * So ≤ Ce := by nlinarith only [hSC, hS0, ha1, h0]
  have haS0 : 0 ≤ a * So := mul_nonneg h0.le hS0
  have hCe0 : 0 < Ce := by linarith only [hC]
  have key : a * So / Ce - Real.tanh a =
      ((a * So - Real.sinh a) * Real.cosh a + Real.sinh a * (Real.cosh a - Ce)) /
        (Ce * Real.cosh a) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring
  -- `|sinh a| ≤ cosh a`
  have hsc : |Real.sinh a| ≤ Real.cosh a := by
    rw [abs_le]; constructor
    · have := Real.cosh_add_sinh a; have := Real.exp_pos a; linarith
    · have := Real.cosh_sub_sinh a; have := Real.exp_pos (-a); linarith
  have hnum : |(a * So - Real.sinh a) * Real.cosh a + Real.sinh a * (Real.cosh a - Ce)| ≤
      η * Real.cosh a + Real.cosh a * η := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sub_comm (a * So), abs_of_pos (by linarith only [hch] : (0 : ℝ) < Real.cosh a)]
      exact mul_le_mul_of_nonneg_right hS (by linarith only [hch])
    · rw [abs_mul]; exact mul_le_mul hsc hCh (abs_nonneg _) (by linarith only [hch])
  have hCc : 0 < Ce * Real.cosh a := mul_pos hCe0 (by linarith only [hch])
  rw [key, abs_div, abs_of_pos hCc, div_le_iff₀ hCc]
  have hT := thCR_tanh_ge h0.le h1
  -- `2η ≤ (a/2)/2^122`
  have ha21 : a ^ 21 ≤ 1 / 8 ^ 21 := by
    calc a ^ 21 ≤ (1 / 8) ^ 21 := pow_le_pow_left₀ h0.le h1 21
      _ = 1 / 8 ^ 21 := by norm_num
  have hη2 : 2 * η ≤ a / 2 / 2 ^ 122 := by
    rw [hη, show a ^ 22 = a * a ^ 21 by ring]
    have : a * a ^ 21 ≤ a * (1 / 8 ^ 21) := mul_le_mul_of_nonneg_left ha21 h0.le
    have : (2 : ℝ) * (a * (1 / 8 ^ 21) / 2 ^ 69) ≤ a / 2 / 2 ^ 122 := by
      have : (2 : ℝ) * (1 / 8 ^ 21 / 2 ^ 69) ≤ 1 / 2 / 2 ^ 122 := by norm_num
      nlinarith only [this, h0]
    have : (2 : ℝ) * (a * a ^ 21 / 2 ^ 69) ≤ 2 * (a * (1 / 8 ^ 21) / 2 ^ 69) := by
      have := ‹a * a ^ 21 ≤ a * (1 / 8 ^ 21)›; linarith only [this]
    linarith only [this, ‹(2 : ℝ) * (a * (1 / 8 ^ 21) / 2 ^ 69) ≤ a / 2 / 2 ^ 122›]
  have hcC : Real.cosh a ≤ Ce * Real.cosh a := le_mul_of_one_le_left (by linarith only [hch]) hC
  have : (η * Real.cosh a + Real.cosh a * η) = 2 * η * Real.cosh a := by ring
  rw [this] at hnum
  refine hnum.trans ?_
  calc 2 * η * Real.cosh a ≤ Real.tanh a / 2 ^ 122 * Real.cosh a :=
        mul_le_mul_of_nonneg_right (by linarith only [hη2, hT]) (by linarith only [hch])
    _ ≤ Real.tanh a / 2 ^ 122 * (Ce * Real.cosh a) :=
        mul_le_mul_of_nonneg_left hcC (div_nonneg (by linarith only [hT, h0]) (by positivity))

private theorem thCe_ge {s : ℝ} (hs : 0 ≤ s) : 1 + s / 2 ≤ thCe s := by
  have h0 := thCRP_nonneg (fun k => 2 * k) hs 9 2
  have e : thCe s = 1 / ((2 * 0).factorial : ℝ) + s * (1 / ((2 * 1).factorial : ℝ) +
      s * thCRP (fun k => 2 * k) 2 9 s) := rfl
  rw [e]
  have : 0 ≤ s * (s * thCRP (fun k => 2 * k) 2 9 s) := by positivity
  norm_num [Nat.factorial]; nlinarith only [this, hs]

/-- The quotient on reals: `y ≈ 128·a·Hs` from below, `Hs`, `Hc` within `4` of `F·So`, `F·Ce`. -/
private theorem thCR_ser_quot {a So Ce Hs Hc y : ℝ} (ha0 : 1 / 2 ^ 27 ≤ a) (_ha1 : a < 1 / 8)
    (hSo : 0 ≤ So) (hSC : So ≤ Ce) (hCe : 1 ≤ Ce) (hHc : 2 ^ 190 ≤ Hc)
    (eS : |Hs - 2 ^ 190 * So| ≤ 4) (eC : |Hc - 2 ^ 190 * Ce| ≤ 4)
    (hy1 : y ≤ 128 * a * Hs) (hy2 : 128 * a * Hs < y + 1) :
    |y / (Hc * 128) - a * So / Ce| ≤ a / 2 / 2 ^ 122 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hC0 : 0 < Ce := by linarith only [hCe]
  have hH0 : 0 < Hc := lt_of_lt_of_le (by norm_num) hHc
  have e : y / (Hc * 128) - a * So / Ce =
      (128 * a * ((Hs - 2 ^ 190 * So) * Ce - So * (Hc - 2 ^ 190 * Ce)) - (128 * a * Hs - y) * Ce) /
        (128 * Hc * Ce) := by
    field_simp; ring
  have hD : 0 < 128 * Hc * Ce := by positivity
  rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have k1 : |(Hs - 2 ^ 190 * So) * Ce| ≤ 4 * Ce := by
    rw [abs_mul, abs_of_pos hC0]; exact mul_le_mul_of_nonneg_right eS hC0.le
  have k2 : |So * (Hc - 2 ^ 190 * Ce)| ≤ Ce * 4 := by
    rw [abs_mul, abs_of_nonneg hSo]; exact mul_le_mul hSC eC (abs_nonneg _) hC0.le
  have k3 : |(Hs - 2 ^ 190 * So) * Ce - So * (Hc - 2 ^ 190 * Ce)| ≤ 8 * Ce := by
    have := abs_sub ((Hs - 2 ^ 190 * So) * Ce) (So * (Hc - 2 ^ 190 * Ce)); linarith only [this, k1, k2]
  have k4 : |128 * a * ((Hs - 2 ^ 190 * So) * Ce - So * (Hc - 2 ^ 190 * Ce))| ≤ 128 * a * (8 * Ce) := by
    rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left k3 (by positivity)
  have k5 : |(128 * a * Hs - y) * Ce| ≤ 1 * Ce := by
    rw [abs_mul, abs_of_pos hC0]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [hy1, hy2]) hC0.le
  have k6 := abs_sub (128 * a * ((Hs - 2 ^ 190 * So) * Ce - So * (Hc - 2 ^ 190 * Ce)))
    ((128 * a * Hs - y) * Ce)
  have k7 : 128 * a * (8 * Ce) + 1 * Ce ≤ a / 2 / 2 ^ 122 * (128 * 2 ^ 190 * Ce) := by
    have : 1024 * a + 1 ≤ a / 2 / 2 ^ 122 * (128 * 2 ^ 190) := by
      have : (1 : ℝ) ≤ a * 2 ^ 47 := by
        have : (1 / 2 ^ 27 : ℝ) * 2 ^ 47 ≤ a * 2 ^ 47 := mul_le_mul_of_nonneg_right ha0 (by positivity)
        linarith only [this]
      have e2 : a / 2 / 2 ^ 122 * (128 * 2 ^ 190) = a * 2 ^ 74 := by ring
      rw [e2]; nlinarith only [this, ha]
    have e3 : a / 2 / 2 ^ 122 * (128 * 2 ^ 190 * Ce) = a / 2 / 2 ^ 122 * (128 * 2 ^ 190) * Ce := by ring
    rw [e3]; nlinarith only [this, hC0]
  have k8 : a / 2 / 2 ^ 122 * (128 * 2 ^ 190 * Ce) ≤ a / 2 / 2 ^ 122 * (128 * Hc * Ce) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hHc hC0.le
    linarith only [this]
  exact k6.trans ((add_le_add k4 k5).trans (k7.trans k8))

/-- **The series is accurate**: on the word `w` of `a ∈ [2^-27, 1/8)`, `X1 ∈ [2^197, 2^199)`,
`Y1 ≤ X1` and `Y1/X1` within `2^-120·tanh a` of `tanh a`. -/
theorem thSer_spec {w : ℕ} {a : ℝ} (hA : (arcA w : ℝ) = a * 2 ^ 190) (ha0 : 1 / 2 ^ 27 ≤ a)
    (ha1 : a < 1 / 8) :
    2 ^ 197 ≤ (thSerXY w).1 ∧ (thSerXY w).1 < 2 ^ 199 ∧ (thSerXY w).2 ≤ (thSerXY w).1 ∧
      |((thSerXY w).2 : ℝ) / (thSerXY w).1 - Real.tanh a| ≤ Real.tanh a / 2 ^ 120 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  set A := arcA w with hAd
  set U := A * A / aF with hUd
  set s := a ^ 2 with hsd
  have hs0 : 0 ≤ s := sq_nonneg a
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha, ha1]
  -- `U`
  have hU : |(U : ℝ) - s * 2 ^ 190| ≤ 1 := by
    have q1 : ((A * A / aF : ℕ) : ℝ) * 2 ^ 190 ≤ (A : ℝ) * A := by
      have := Nat.div_mul_le_self (A * A) aF
      have : ((A * A / aF * aF : ℕ) : ℝ) ≤ ((A * A : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    have q2 : (A : ℝ) * A < ((A * A / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 := by
      have := Nat.lt_div_mul_add (a := A * A) (show 0 < aF by norm_num [aF])
      have : ((A * A : ℕ) : ℝ) < ((A * A / aF * aF + aF : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    rw [hA] at q1 q2
    have e : a * 2 ^ 190 * (a * 2 ^ 190) = s * 2 ^ 190 * 2 ^ 190 := by rw [hsd]; ring
    rw [e] at q1 q2
    have l1 : (U : ℝ) ≤ s * 2 ^ 190 := le_of_mul_le_mul_right q1 hF
    have l2 : s * 2 ^ 190 < (U : ℝ) + 1 := by
      have : s * 2 ^ 190 * 2 ^ 190 < ((U : ℝ) + 1) * 2 ^ 190 := by
        calc s * 2 ^ 190 * 2 ^ 190 < (U : ℝ) * 2 ^ 190 + 2 ^ 190 := q2
          _ = ((U : ℝ) + 1) * 2 ^ 190 := by ring
      exact lt_of_mul_lt_mul_right this hF.le
    rw [abs_le]; constructor <;> linarith only [l1, l2]
  have eC := thCRHor_err hs0 hs1 hU (fun k => 2 * k) 11 0
  have eS := thCRHor_err hs0 hs1 hU (fun k => 2 * k + 1) 11 0
  have hCe := thCe_ge hs0
  have hCe1 := thCRP_le (fun k => 2 * k) hs0 hs1 11 0
  have hSC := thCR_odd_le hs0
  have hSo := thCRP_nonneg (fun k => 2 * k + 1) hs0 11 0
  change |(thHc U : ℝ) - 2 ^ 190 * thCe s| ≤ 4 at eC
  change |(thHs U : ℝ) - 2 ^ 190 * thSo s| ≤ 4 at eS
  change thSo s ≤ thCe s at hSC
  change 0 ≤ thSo s at hSo
  change thCe s ≤ 2 at hCe1
  set Ce := thCe s
  set So := thSo s
  have eC' := abs_le.1 eC
  have eS' := abs_le.1 eS
  -- `Hc ≥ F`
  have hs54 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hHc : (2 : ℝ) ^ 190 ≤ thHc U := by
    have : (2 : ℝ) ^ 190 * (1 + 1 / 2 ^ 55) ≤ 2 ^ 190 * Ce :=
      mul_le_mul_of_nonneg_left (by linarith only [hCe, hs54]) hF.le
    linarith only [eC'.1, this]
  -- `Y1`
  have hy1 : ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) ≤ 128 * a * thHs U := by
    have := Nat.div_mul_le_self (A * thHs U) (2 ^ 183)
    have : ((A * thHs U / 2 ^ 183 * 2 ^ 183 : ℕ) : ℝ) ≤ ((A * thHs U : ℕ) : ℝ) := by exact_mod_cast this
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; rw [hA] at this
    have e : a * 2 ^ 190 * (thHs U : ℝ) = 128 * a * thHs U * 2 ^ 183 := by ring
    rw [e] at this; exact le_of_mul_le_mul_right this (by positivity)
  have hy2 : 128 * a * thHs U < ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := A * thHs U) (show 0 < 2 ^ 183 by positivity)
    have : ((A * thHs U : ℕ) : ℝ) < ((A * thHs U / 2 ^ 183 * 2 ^ 183 + 2 ^ 183 : ℕ) : ℝ) := by
      exact_mod_cast this
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at this; rw [hA] at this
    have e : a * 2 ^ 190 * (thHs U : ℝ) = 128 * a * thHs U * 2 ^ 183 := by ring
    rw [e] at this
    have : 128 * a * thHs U * 2 ^ 183 < (((A * thHs U / 2 ^ 183 : ℕ) : ℝ) + 1) * 2 ^ 183 := by
      linarith only [this]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hq := thCR_ser_quot ha0 ha1 hSo hSC (by linarith only [hCe, hs0]) hHc eS eC hy1 hy2
  have hT := thCR_ser_tanh ha (by linarith only [ha1])
  rw [← hsd] at hT
  change |a * So / Ce - Real.tanh a| ≤ _ at hT
  have hT2 := thCR_tanh_ge ha.le (by linarith only [ha1])
  have hX : ((thSerXY w).1 : ℝ) = thHc U * 128 := by simp [thSerXY, hAd, hUd]
  have hY : ((thSerXY w).2 : ℝ) = ((A * thHs U / 2 ^ 183 : ℕ) : ℝ) := by simp [thSerXY, hAd, hUd]
  -- the ranges
  have hX1 : (2 : ℝ) ^ 197 ≤ (thSerXY w).1 := by rw [hX]; linarith only [hHc]
  have hX2 : ((thSerXY w).1 : ℝ) < 2 ^ 199 := by rw [hX]; linarith only [eC'.2, hCe1]
  have hYX : ((thSerXY w).2 : ℝ) ≤ (thSerXY w).1 := by
    rw [hX, hY]
    have : a * thHs U ≤ a * (2 ^ 190 * So + 4) := mul_le_mul_of_nonneg_left (by linarith only [eS'.2]) ha.le
    have : a * (2 ^ 190 * So) ≤ 1 / 8 * (2 ^ 190 * Ce) := by
      have := mul_le_mul_of_nonneg_left hSC hF.le
      have h8 : a * (2 ^ 190 * So) ≤ 1 / 8 * (2 ^ 190 * So) :=
        mul_le_mul_of_nonneg_right ha1.le (by positivity)
      linarith only [h8, this]
    linarith only [hy1, this, ‹a * thHs U ≤ a * (2 ^ 190 * So + 4)›, eC'.1, hCe, hs0, ha1]
  refine ⟨by exact_mod_cast hX1, by exact_mod_cast hX2, by exact_mod_cast hYX, ?_⟩
  rw [hX, hY]
  refine (abs_sub_le _ (a * So / Ce) _).trans ?_
  linarith only [hq, hT, hT2, ha]

end Mathri.Sinh
