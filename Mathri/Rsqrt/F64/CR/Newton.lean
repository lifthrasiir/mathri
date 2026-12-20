/-
The integer Newton step of the binary64 `rsqrt_cr`, on integers alone. For `M ∈ [2^52, 2^54)` let
`F = 2^80/√M` (`bigF`, in `(2^53, 2^54]`: `1/√m·2^54` for `m = M·2^-52`) and let `R0` be within
`13·2^-54` of `F`, relatively. Then:

* `D = M·R0² - 2^160` is below `2^111` in magnitude (`dD_lt`), so `D` is the high bits of
  `M·R0²` modulo `2^128`;
* `Wk = -⌊⌊R0/2^23⌋·⌊D/2^80⌋ / 2^28⌋` (`wK`), from products that stay below `2^62`, is within
  `32` of `W = (F - R0)·2^30` (`wK_near`): `-D·R0/2^131` is Newton's correction, within `1` of `W`,
  and the three floors add at most `18`;
* `n = ⌊(Wk + 2^29)/2^30⌋` and `fr = Wk - n·2^30 ∈ [-2^29, 2^29)` (`stage`): `b = R0 + n` is within
  `1` of `F`, and `fr ≥ 256` (`fr < -256`) gives `F > b` (`F < b`);
* for an integer `b` within `1` of `F`, `M·b² - 2^160` is below `2^109` in magnitude and has the
  sign of `b - F` (`side`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Rsqrt.F64

/-- `F = 2^80/√M`. -/
noncomputable def bigF (M : ℕ) : ℝ := 2 ^ 80 / Real.sqrt M

/-- `M·R² - 2^160`. -/
def dD (M R : ℕ) : ℤ := (M : ℤ) * (R : ℤ) ^ 2 - 2 ^ 160

/-- The correction `-⌊⌊R/2^23⌋·⌊D/2^80⌋ / 2^28⌋`. -/
def wK (M R : ℕ) : ℤ := -((((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80)) / 2 ^ 28)

theorem bigF_sq {M : ℕ} (hM : 0 < M) : (M : ℝ) * bigF M ^ 2 = 2 ^ 160 := by
  have hs : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.2 (by exact_mod_cast hM)
  unfold bigF
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem bigF_bounds {M : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54) :
    2 ^ 53 < bigF M ∧ bigF M ≤ 2 ^ 54 := by
  have h1' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast h1
  have h2' : (M : ℝ) < 2 ^ 54 := by exact_mod_cast h2
  have hs1 : (2 : ℝ) ^ 26 ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num at h1' ⊢; linarith only [h1']
  have hs2 : Real.sqrt M < 2 ^ 27 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num at h2' ⊢; linarith only [h2']
  have hs0 : (0 : ℝ) < Real.sqrt M := lt_of_lt_of_le (by positivity) hs1
  unfold bigF
  constructor
  · rw [lt_div_iff₀ hs0]
    have := mul_lt_mul_of_pos_left hs2 (show (0 : ℝ) < 2 ^ 53 by positivity)
    norm_num at this ⊢; linarith only [this]
  · rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ 2 ^ 54 by positivity)
    norm_num at this ⊢; linarith only [this]

/-- `D·F² = 2^160·e·(2F + e)` for `e = R - F`. -/
private theorem dD_mul {M R : ℕ} (hM : 0 < M) :
    (dD M R : ℝ) * bigF M ^ 2 = 2 ^ 160 * ((R : ℝ) - bigF M) * (2 * bigF M + ((R : ℝ) - bigF M)) := by
  have h := bigF_sq hM
  unfold dD; push_cast
  linear_combination (R : ℝ) ^ 2 * h

/-- **`|D| < 2^111`.** -/
theorem dD_lt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) : |(dD M R : ℝ)| < 2 ^ 111 := by
  have hk := dD_mul (R := R) (show 0 < M by omega)
  obtain ⟨hF1, hF2⟩ := bigF_bounds h1 h2
  set F := bigF M
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1.le
  set e := (R : ℝ) - F
  have h2e : |2 * F + e| ≤ 2 * F + 13 / 2 ^ 54 * F := by
    rw [abs_le] at hR ⊢; constructor <;> linarith only [hR.1, hR.2, hF0]
  have hprod : |e| * |2 * F + e| ≤ 13 / 2 ^ 54 * F * (2 * F + 13 / 2 ^ 54 * F) :=
    mul_le_mul hR h2e (abs_nonneg _) (by positivity)
  have habs : |(dD M R : ℝ)| * F ^ 2 = 2 ^ 160 * (|e| * |2 * F + e|) := by
    rw [← abs_of_pos (pow_pos hF0 2), ← abs_mul, hk, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160)]
    ring
  have hlt : |(dD M R : ℝ)| * F ^ 2 < 2 ^ 111 * F ^ 2 := by
    rw [habs]
    have : 13 / 2 ^ 54 * F * (2 * F + 13 / 2 ^ 54 * F) = (26 / 2 ^ 54 + 169 / 2 ^ 108) * F ^ 2 := by ring
    rw [this] at hprod
    have hF2p : 0 < F ^ 2 := pow_pos hF0 2
    have := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 ^ 160 by positivity)
    have h3 : (2 : ℝ) ^ 160 * ((26 / 2 ^ 54 + 169 / 2 ^ 108) * F ^ 2) < 2 ^ 111 * F ^ 2 := by
      have : (2 : ℝ) ^ 160 * (26 / 2 ^ 54 + 169 / 2 ^ 108) < 2 ^ 111 := by norm_num
      nlinarith only [this, hF2p]
    linarith only [this, h3]
  exact lt_of_mul_lt_mul_right hlt (sq_nonneg F)

/-- `R < 2^54 + 2^23`, so `⌊R/2^23⌋ ≤ 2^31`. -/
theorem r_lt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) : R < 2 ^ 54 + 2 ^ 23 := by
  obtain ⟨-, hF2⟩ := bigF_bounds h1 h2
  have := (abs_le.1 hR).2
  have h : (R : ℝ) < 2 ^ 54 + 2 ^ 23 := by nlinarith only [this, hF2]
  exact_mod_cast h

/-- The floors of `R/2^23` and `D/2^80`, as reals. -/
private theorem floors {M R : ℕ} :
    (((R / 2 ^ 23 : ℕ) : ℤ) : ℝ) ≤ (R : ℝ) / 2 ^ 23 ∧ (R : ℝ) / 2 ^ 23 - 1 < (((R / 2 ^ 23 : ℕ) : ℤ) : ℝ) ∧
      ((dD M R / 2 ^ 80 : ℤ) : ℝ) ≤ (dD M R : ℝ) / 2 ^ 80 ∧
      (dD M R : ℝ) / 2 ^ 80 - 1 < ((dD M R / 2 ^ 80 : ℤ) : ℝ) := by
  have ha1 : (R / 2 ^ 23) * 2 ^ 23 ≤ R := Nat.div_mul_le_self R _
  have ha2 : R < (R / 2 ^ 23 + 1) * 2 ^ 23 := by
    have := Nat.lt_div_mul_add (a := R) (b := 2 ^ 23) (by positivity); linarith only [this]
  have hq1 : (dD M R / 2 ^ 80) * 2 ^ 80 ≤ dD M R := Int.ediv_mul_le _ (by positivity)
  have hq2 : dD M R < (dD M R / 2 ^ 80 + 1) * 2 ^ 80 := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have ha1' : (((R / 2 ^ 23 : ℕ) : ℤ) : ℝ) * 2 ^ 23 ≤ R := by exact_mod_cast ha1
  have ha2' : (R : ℝ) < ((((R / 2 ^ 23 : ℕ) : ℤ) : ℝ) + 1) * 2 ^ 23 := by exact_mod_cast ha2
  have hq1' : ((dD M R / 2 ^ 80 : ℤ) : ℝ) * 2 ^ 80 ≤ (dD M R : ℝ) := by exact_mod_cast hq1
  have hq2' : (dD M R : ℝ) < (((dD M R / 2 ^ 80 : ℤ) : ℝ) + 1) * 2 ^ 80 := by exact_mod_cast hq2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; exact ha1'
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith only [ha2']
  · rw [le_div_iff₀ (by positivity)]; exact hq1'
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith only [hq2']

/-- **The product `⌊R/2^23⌋·⌊D/2^80⌋` is below `2^62` in magnitude.** -/
theorem prod_lt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) :
    |((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80)| ≤ 2 ^ 62 := by
  have hD := dD_lt h1 h2 hR
  have hRl := r_lt h1 h2 hR
  have ha : R / 2 ^ 23 ≤ 2 ^ 31 := by omega
  obtain ⟨-, -, hq1, hq2⟩ := floors (M := M) (R := R)
  have hq : |dD M R / 2 ^ 80| ≤ 2 ^ 31 := by
    have hDl := abs_lt.1 hD
    have h3 : ((dD M R / 2 ^ 80 : ℤ) : ℝ) < 2 ^ 31 := by
      have : (dD M R : ℝ) / 2 ^ 80 < 2 ^ 31 := by rw [div_lt_iff₀ (by positivity)]; linarith only [hDl.2]
      linarith only [this, hq1]
    have h4 : (-2 ^ 31 : ℝ) - 1 < ((dD M R / 2 ^ 80 : ℤ) : ℝ) := by
      have : -2 ^ 31 < (dD M R : ℝ) / 2 ^ 80 := by rw [lt_div_iff₀ (by positivity)]; linarith only [hDl.1]
      linarith only [this, hq2]
    have h3' : dD M R / 2 ^ 80 < 2 ^ 31 := by exact_mod_cast h3
    have h4' : -2 ^ 31 - 1 < dD M R / 2 ^ 80 := by exact_mod_cast h4
    rw [abs_le]; constructor <;> omega
  rw [abs_mul]
  have ha' : |((R / 2 ^ 23 : ℕ) : ℤ)| ≤ 2 ^ 31 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast ha
  calc |((R / 2 ^ 23 : ℕ) : ℤ)| * |dD M R / 2 ^ 80| ≤ 2 ^ 31 * |dD M R / 2 ^ 80| :=
        mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
    _ ≤ 2 ^ 31 * 2 ^ 31 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2 ^ 62 := by norm_num

/-- `-D·R/2^131` is within `1` of `W = (F - R)·2^30`. -/
private theorem newton_real {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) :
    |-(dD M R : ℝ) * R / 2 ^ 131 - (bigF M - R) * 2 ^ 30| < 1 := by
  have hk := dD_mul (R := R) (show 0 < M by omega)
  obtain ⟨hF1, hF2⟩ := bigF_bounds h1 h2
  set F := bigF M
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1.le
  set e := (R : ℝ) - F with he_def
  have hRe : (R : ℝ) = F + e := by rw [he_def]; ring
  -- `(X - W)·F² = -2^29·e²·(3F + e)`
  have hx : (-(dD M R : ℝ) * R / 2 ^ 131 - (F - R) * 2 ^ 30) * F ^ 2 = -2 ^ 29 * e ^ 2 * (3 * F + e) := by
    have : (-(dD M R : ℝ) * R / 2 ^ 131 - (F - R) * 2 ^ 30) * F ^ 2 =
        -((dD M R : ℝ) * F ^ 2) * R / 2 ^ 131 + e * 2 ^ 30 * F ^ 2 := by rw [he_def]; ring
    rw [this, hk, hRe]; ring
  have he2 : e ^ 2 ≤ (13 / 2 ^ 54 * F) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have h3 : |3 * F + e| ≤ 4 * F := by
    rw [abs_le]; have := abs_le.1 hR; constructor <;> nlinarith only [this.1, this.2, hF0]
  have hb : |(-(dD M R : ℝ) * R / 2 ^ 131 - (F - R) * 2 ^ 30)| * F ^ 2 ≤
      2 ^ 29 * (13 / 2 ^ 54 * F) ^ 2 * (4 * F) := by
    rw [← abs_of_pos (pow_pos hF0 2), ← abs_mul, hx, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 29), abs_of_nonneg (sq_nonneg e)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he2 (by positivity)) h3 (abs_nonneg _) (by positivity)
  have hc : 2 ^ 29 * (13 / 2 ^ 54 * F) ^ 2 * (4 * F) = (676 / 2 ^ 79 * F) * F ^ 2 := by ring
  rw [hc] at hb
  have hF2p : 0 < F ^ 2 := pow_pos hF0 2
  have hlt : 676 / 2 ^ 79 * F < 1 := by
    have : 676 / 2 ^ 79 * F ≤ 676 / 2 ^ 79 * 2 ^ 54 := mul_le_mul_of_nonneg_left hF2 (by positivity)
    exact lt_of_le_of_lt this (by norm_num)
  have := le_of_mul_le_mul_right hb hF2p
  linarith only [this, hlt]

/-- **`Wk` is within `32` of `W = (F - R)·2^30`.** -/
theorem wK_near {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) :
    |((wK M R : ℤ) : ℝ) - (bigF M - R) * 2 ^ 30| < 32 := by
  have hD := dD_lt h1 h2 hR
  have hRl := r_lt h1 h2 hR
  obtain ⟨ha1, ha2, hq1, hq2⟩ := floors (M := M) (R := R)
  have hN := newton_real h1 h2 hR
  set a : ℝ := (((R / 2 ^ 23 : ℕ) : ℤ) : ℝ)
  set q : ℝ := ((dD M R / 2 ^ 80 : ℤ) : ℝ)
  set D : ℝ := (dD M R : ℝ)
  have hR' : (R : ℝ) < 2 ^ 54 + 2 ^ 23 := by exact_mod_cast hRl
  have ha0 : 0 ≤ a := by positivity
  have haB : a ≤ 2 ^ 31 + 1 := by
    have : (R : ℝ) / 2 ^ 23 < 2 ^ 31 + 1 := by rw [div_lt_iff₀ (by positivity)]; norm_num at hR' ⊢; linarith only [hR']
    linarith only [this, ha1]
  have hDB : |D / 2 ^ 80| ≤ 2 ^ 31 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), div_le_iff₀ (by positivity)]
    norm_num at hD ⊢; linarith only [hD]
  -- `|a·q - R·D/2^103| ≤ 2^32 + 2^31`
  have hP : |a * q - R / 2 ^ 23 * (D / 2 ^ 80)| ≤ (2 ^ 31 + 1) + 2 ^ 31 := by
    have e : a * q - R / 2 ^ 23 * (D / 2 ^ 80) = a * (q - D / 2 ^ 80) + (a - R / 2 ^ 23) * (D / 2 ^ 80) := by ring
    rw [e]
    have hq : |q - D / 2 ^ 80| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hq1, hq2]
    have ha : |a - R / 2 ^ 23| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [ha1, ha2]
    have t1 : |a * (q - D / 2 ^ 80)| ≤ (2 ^ 31 + 1) * 1 := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_mul haB hq (abs_nonneg _) (by positivity)
    have t2 : |(a - R / 2 ^ 23) * (D / 2 ^ 80)| ≤ 1 * 2 ^ 31 := by
      rw [abs_mul]; exact mul_le_mul ha hDB (abs_nonneg _) (by norm_num)
    have := abs_add_le (a * (q - D / 2 ^ 80)) ((a - R / 2 ^ 23) * (D / 2 ^ 80))
    linarith only [this, t1, t2]
  -- the last floor
  set P : ℤ := ((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80)
  have hPr : (P : ℝ) = a * q := by simp only [P, a, q]; push_cast; ring
  have hf1 : (P / 2 ^ 28) * 2 ^ 28 ≤ P := Int.ediv_mul_le _ (by positivity)
  have hf2 : P < (P / 2 ^ 28 + 1) * 2 ^ 28 := Int.lt_ediv_add_one_mul_self _ (by positivity)
  have hf1' : ((P / 2 ^ 28 : ℤ) : ℝ) * 2 ^ 28 ≤ (P : ℝ) := by exact_mod_cast hf1
  have hf2' : (P : ℝ) < (((P / 2 ^ 28 : ℤ) : ℝ) + 1) * 2 ^ 28 := by exact_mod_cast hf2
  have hw : ((wK M R : ℤ) : ℝ) = -((P / 2 ^ 28 : ℤ) : ℝ) := by unfold wK; push_cast; rfl
  have e2 : -D * R / 2 ^ 131 = -(R / 2 ^ 23 * (D / 2 ^ 80)) / 2 ^ 28 := by ring
  rw [e2] at hN
  rw [hw]
  rw [abs_lt] at hN ⊢
  rw [hPr] at hf1' hf2'
  rw [abs_le] at hP
  constructor <;> nlinarith only [hN.1, hN.2, hP.1, hP.2, hf1', hf2']

/-- **The rounding to `2^30`**: `n = ⌊(Wk + 2^29)/2^30⌋`, `fr = Wk - n·2^30`. -/
theorem stage {Wk : ℤ} {W : ℝ} (h : |(Wk : ℝ) - W| < 32) :
    -2 ^ 29 ≤ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 ∧ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 < 2 ^ 29 ∧
      |W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30| < 2 ^ 30 ∧
      (256 ≤ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 → 0 < W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30) ∧
      (Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 < -256 →
        W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30 < 0) ∧
      (-256 ≤ Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 → Wk - (Wk + 2 ^ 29) / 2 ^ 30 * 2 ^ 30 < 256 →
        |W - (((Wk + 2 ^ 29) / 2 ^ 30 : ℤ) : ℝ) * 2 ^ 30| < 2 ^ 9) := by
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
  refine ⟨hf1, hf2, ?_, fun h3 => ?_, fun h3 => ?_, fun h3 h4 => ?_⟩
  · rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hf1', hf2', hfr']
  · have : (256 : ℝ) ≤ fr := by exact_mod_cast h3
    linarith only [h.1, h.2, hfr', this]
  · have : (fr : ℝ) < -256 := by exact_mod_cast h3
    linarith only [h.1, h.2, hfr', this]
  · have : (-256 : ℝ) ≤ fr := by exact_mod_cast h3
    have : (fr : ℝ) < 256 := by exact_mod_cast h4
    rw [abs_lt]; constructor <;> linarith

/-- **The exact side**: for an integer `b` within `1` of `F`, `M·b² - 2^160` is below `2^109` in
magnitude, and negative, zero or positive as `b` is below, at or above `F`. -/
theorem side {M : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54) {b : ℕ} (hb : |(b : ℝ) - bigF M| < 1) :
    |dD M b| < 2 ^ 109 ∧ (dD M b < 0 ↔ (b : ℝ) < bigF M) ∧ (dD M b = 0 ↔ (b : ℝ) = bigF M) := by
  have hk := dD_mul (R := b) (show 0 < M by omega)
  obtain ⟨hF1, hF2⟩ := bigF_bounds h1 h2
  set F := bigF M
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1.le
  set e := (b : ℝ) - F with he_def
  have hF2p : 0 < F ^ 2 := pow_pos hF0 2
  have hpos : 0 < 2 * F + e := by have := abs_lt.1 hb; linarith only [this.1, hF1]
  -- the sign: `D·F²` has the sign of `e`
  have hsg : ((dD M b : ℝ) < 0 ↔ e < 0) ∧ ((dD M b : ℝ) = 0 ↔ e = 0) := by
    constructor
    · constructor
      · intro h
        by_contra hc; push Not at hc
        have : 0 ≤ 2 ^ 160 * e * (2 * F + e) := by positivity
        rw [← hk] at this
        nlinarith only [this, h, hF2p]
      · intro h
        have : 2 ^ 160 * e * (2 * F + e) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h) hpos
        rw [← hk] at this
        by_contra hc; push Not at hc
        nlinarith only [this, hc, hF2p]
    · constructor
      · intro h
        rw [h, zero_mul] at hk
        rcases mul_eq_zero.1 hk.symm with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · norm_num at h''
          · exact h''
        · linarith only [h', hpos]
      · intro h
        rw [h] at hk
        simp only [mul_zero, zero_mul] at hk
        rcases mul_eq_zero.1 hk with h' | h'
        · exact h'
        · exact absurd h' hF2p.ne'
  have hD : |(dD M b : ℝ)| < 2 ^ 109 := by
    have habs : |(dD M b : ℝ)| * F ^ 2 = 2 ^ 160 * (|e| * (2 * F + e)) := by
      rw [← abs_of_pos hF2p, ← abs_mul, hk, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160),
        abs_of_pos hpos]
      ring
    have he1 : |e| < 1 := hb
    have h3 : |e| * (2 * F + e) ≤ 1 * (2 * F + 1) := by
      have := abs_lt.1 hb
      exact mul_le_mul he1.le (by linarith only [this.2]) hpos.le (by norm_num)
    have h4 : (2 : ℝ) ^ 160 * (1 * (2 * F + 1)) < 2 ^ 109 * F ^ 2 := by
      have : (2 : ℝ) ^ 160 * (2 * F + 1) < 2 ^ 160 * (3 * F) := by
        have : (1 : ℝ) < F := lt_of_lt_of_le (by norm_num) hF1.le
        nlinarith only [this]
      have h5 : (2 : ℝ) ^ 160 * (3 * F) ≤ 2 ^ 109 * F ^ 2 := by
        have : (3 : ℝ) * 2 ^ 51 ≤ F := by linarith only [hF1]
        nlinarith only [this, hF0]
      linarith only [this, h5]
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ 160 by positivity)
    exact lt_of_mul_lt_mul_right (by rw [habs]; linarith only [this, h4]) hF2p.le
  refine ⟨by exact_mod_cast hD, ?_, ?_⟩
  · have : (b : ℝ) < F ↔ e < 0 := by rw [he_def, sub_neg]
    rw [this, ← hsg.1]; exact_mod_cast Iff.rfl
  · have : (b : ℝ) = F ↔ e = 0 := by rw [he_def, sub_eq_zero]
    rw [this, ← hsg.2]; exact_mod_cast Iff.rfl

end Mathri.Rsqrt.F64
