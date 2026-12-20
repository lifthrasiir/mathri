/-
The corrections of Stirling's series in binary64 (`stirTailM`, docs/lgamma.md), every operation
rounding in the mode `m`, for `35 ≤ y ≤ 2^123`:

    iy = 1/y,  i2 = iy·iy,  s = iy·(S1 + i2·(S3 + i2·(S5 + i2·S7)))     ≈ 1/(12y) - 1/(360y³) + …

by Horner's scheme (`Mathri.Exp10m1.hornerM_err`). `stirTail_err`: within `2^-58` of `stirCorr y`.
-/
module

public import Mathri.Lgamma.F32.Log
public import Mathri.Exp10m1.Horner
public import Mathri.Real.Stirling
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerB hornerM_err)

set_option exponentiation.threshold 2000

/-- `1/12, -1/360, 1/1260, -1/1680`, rounded to nearest. -/
def stirWs : List Nat := [0x3fb5555555555555, 0xbf66c16c16c16c17, 0x3f4a01a01a01a01a, 0xbf43813813813814]
/-- Their values. -/
def stirCs : List ℚ := [6004799503160661 / 72057594037927936, -6405119470038039 / 2305843009213693952,
  3660068268593165 / 4611686018427387904, -1372525600722437 / 2305843009213693952]

/-- The corrections `s ≈ 1/(12y) - 1/(360y³) + 1/(1260y⁵) - 1/(1680y⁷)`. -/
noncomputable def stirTailM (m : Mode) (y : Binary64) : Binary64 :=
  let iy := div64M m (f64w wLOne) y
  mul64M m iy (hornerM m (mul64M m iy iy) stirWs)

theorem wLOne_spec : Fin64 (f64w wLOne) ∧ val (f64w wLOne) = 1 := by
  simpa using of_decodes (w := wLOne) (q := 1) (by decide +kernel)
private theorem stirWs_dec : List.Forall₂ (fun w c => decodes w c = true) stirWs stirCs := by
  unfold stirWs stirCs
  refine .cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
    (.cons (by decide +kernel) .nil)))

/-! ## The corrections -/

/-- The corrections as a polynomial in `T² = 1/y²`. -/
theorem corr_eq {y : ℝ} (hy : y ≠ 0) :
    Mathri.Real.stirCorr y = (1 / y) * (1 / 12 - (1 / y) ^ 2 / 360 + (1 / y) ^ 4 / 1260 -
      (1 / y) ^ 6 / 1680) := by
  unfold Mathri.Real.stirCorr
  field_simp

/-- Horner's scheme at `X ≈ T²` against the exact polynomial at `T²`. -/
private theorem horner_poly {X T2 : ℝ} (hT0 : 0 ≤ T2) (hT : T2 ≤ 1 / 1225) (hX : |X| ≤ 1 / 1200)
    (hXT : |X - T2| ≤ 1 / 2 ^ 60) :
    |hornerR X stirCs - (1 / 12 - T2 / 360 + T2 ^ 2 / 1260 - T2 ^ 3 / 1680)| ≤ 1 / 2 ^ 57 := by
  have key : hornerR X stirCs - (1 / 12 - T2 / 360 + T2 ^ 2 / 1260 - T2 ^ 3 / 1680) =
      ((6004799503160661 / 72057594037927936 : ℝ) - 1 / 12) +
      ((-6405119470038039 / 2305843009213693952 : ℝ) + 1 / 360) * T2 +
      ((3660068268593165 / 4611686018427387904 : ℝ) - 1 / 1260) * T2 ^ 2 +
      ((-1372525600722437 / 2305843009213693952 : ℝ) + 1 / 1680) * T2 ^ 3 +
      (X - T2) * ((-6405119470038039 / 2305843009213693952 : ℝ) +
        (3660068268593165 / 4611686018427387904 : ℝ) * (X + T2) +
        (-1372525600722437 / 2305843009213693952 : ℝ) * (X ^ 2 + X * T2 + T2 ^ 2)) := by
    simp only [hornerR, stirCs]
    push_cast
    ring
  rw [key]
  obtain ⟨x1, x2⟩ := abs_le.1 hX
  have hT2 : T2 ^ 2 ≤ 1 / 1225 ^ 2 := by
    have := pow_le_pow_left₀ hT0 hT 2
    rw [div_pow, one_pow] at this; exact this
  have hT3 : T2 ^ 3 ≤ 1 / 1225 ^ 3 := by
    have : T2 ^ 3 = T2 ^ 2 * T2 := by ring
    rw [this]; have := mul_le_mul hT2 hT hT0 (by norm_num); linarith only [this]
  have hT20 : 0 ≤ T2 ^ 2 := by positivity
  have hT30 : 0 ≤ T2 ^ 3 := by positivity
  -- the last factor is at most 1
  have hQ : |(-6405119470038039 / 2305843009213693952 : ℝ) +
      (3660068268593165 / 4611686018427387904 : ℝ) * (X + T2) +
      (-1372525600722437 / 2305843009213693952 : ℝ) * (X ^ 2 + X * T2 + T2 ^ 2)| ≤ 1 := by
    have hX2 : X ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith only [x1]) (by linarith only [x2])
    have hXT2 : |X * T2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hT0]
      have := mul_le_mul hX hT hT0 (by norm_num)
      linarith only [this]
    have hX0 := sq_nonneg X
    rw [abs_le] at hXT2 ⊢
    constructor <;> linarith only [x1, x2, hT0, hT, hX2, hXT2.1, hXT2.2, hT20, hT2, hX0]
  have hp : |(X - T2) * ((-6405119470038039 / 2305843009213693952 : ℝ) +
      (3660068268593165 / 4611686018427387904 : ℝ) * (X + T2) +
      (-1372525600722437 / 2305843009213693952 : ℝ) * (X ^ 2 + X * T2 + T2 ^ 2))| ≤ 1 / 2 ^ 60 := by
    rw [abs_mul]
    have := mul_le_mul hXT hQ (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rw [abs_le]
  constructor <;> linarith only [p1, p2, hT0, hT, hT2, hT3, hT20, hT30]

/-- **The corrections** in binary64: within `2^-58` of `stirCorr y`, below `1/250`. -/
theorem stirTail_err (m : Mode) {y : Binary64} (fy : Fin64 y) (h0 : 35 ≤ val y)
    (h1 : val y ≤ 2 ^ 123) :
    Fin64 (stirTailM m y) ∧ |val (stirTailM m y) - Mathri.Real.stirCorr (val y)| ≤ 1 / 2 ^ 58 ∧
      |val (stirTailM m y)| ≤ 1 / 250 := by
  have hy0 : 0 < val y := by linarith only [h0]
  set T := 1 / val y with hTd
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 / 35 := by
    rw [hTd]; exact one_div_le_one_div_of_le (by norm_num) h0
  have hTlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ T := by
    rw [hTd, le_div_iff₀ hy0]
    have : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 123 ≤ 1 := by norm_num
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ (-1022 : ℤ))
    linarith only [this, ‹(2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 123 ≤ 1›]
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  -- iy = 1/y
  obtain ⟨fiy, eiy⟩ := divM_relErr m wLOne_spec.1 fy hy0.ne'
    (by rw [wLOne_spec.2, ← hTd, abs_of_pos hT0]; exact hTlo)
    (by rw [wLOne_spec.2, ← hTd, abs_of_pos hT0]; exact hT1.trans (by norm_num))
  rw [wLOne_spec.2, ← hTd, abs_of_pos hT0, h2u] at eiy
  unfold stirTailM
  dsimp only
  set iy := div64M m (f64w wLOne) y with hiyd
  obtain ⟨y1, y2⟩ := abs_le.1 eiy
  have hiy0 : 0 ≤ val iy := by linarith only [y1, hT0]
  have hiy1 : val iy ≤ 1 / 34 := by linarith only [y2, hT1]
  -- i2 = iy²
  obtain ⟨fi2, ei2⟩ := mulM_err m fiy fiy (by
    rw [abs_mul, abs_of_nonneg hiy0]
    have := mul_le_mul hiy1 hiy1 hiy0 (by norm_num)
    have : (1 / 34 : ℝ) * (1 / 34) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  set i2 := mul64M m iy iy with hi2d
  rw [h2u] at ei2
  have hsq : |val iy * val iy - T ^ 2| ≤ 3 / 2 ^ 52 * T ^ 2 := by
    have e : val iy * val iy - T ^ 2 = (val iy - T) * (val iy + T) := by ring
    rw [e, abs_mul]
    have : |val iy + T| ≤ 3 * T := by
      rw [abs_le]; constructor <;> linarith only [y1, y2, hT0]
    have := mul_le_mul eiy this (abs_nonneg _) (by positivity)
    have e2 : 1 / 2 ^ 52 * T * (3 * T) = 3 / 2 ^ 52 * T ^ 2 := by ring
    linarith only [this, e2]
  have hsq0 : val iy * val iy ≤ 1 / 1156 := by
    have := mul_le_mul hiy1 hiy1 hiy0 (by norm_num)
    linarith only [this]
  have hT2 : T ^ 2 ≤ 1 / 1225 := by
    have := pow_le_pow_left₀ hT0.le hT1 2
    norm_num at this ⊢; exact this
  have hi2T : |val i2 - T ^ 2| ≤ 1 / 2 ^ 60 := by
    have a1 : 1 / 2 ^ 52 * |val iy * val iy| ≤ 1 / 2 ^ 52 * (1 / 1156) := by
      rw [abs_of_nonneg (mul_nonneg hiy0 hiy0)]
      exact mul_le_mul_of_nonneg_left hsq0 (by norm_num)
    have := abs_sub_le (val i2) (val iy * val iy) (T ^ 2)
    have a2 : 3 / 2 ^ 52 * T ^ 2 ≤ 3 / 2 ^ 52 * (1 / 1225) :=
      mul_le_mul_of_nonneg_left hT2 (by norm_num)
    linarith only [this, a1, a2, ei2, hsq, h2η]
  have hi2R : |val i2| ≤ ((1 / 1200 : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub (val i2) (T ^ 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ T ^ 2)] at this
    linarith only [hT2, hi2T, this]
  -- the polynomial
  obtain ⟨fa, ea⟩ := hornerM_err m (R := 1 / 1200) (by norm_num) (by norm_num) fi2 hi2R stirWs_dec
    (by simp only [stirCs, List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl | rfl) <;> norm_num [abs_le])
    (by simp [stirCs])
  have hE : (hornerE (1 / 1200) stirCs : ℝ) ≤ 1 / 2 ^ 55 := by
    have : hornerE (1 / 1200) stirCs ≤ 1 / 2 ^ 55 := by
      simp only [hornerE, hornerB, stirCs, Mathri.Exp10m1.hU, Mathri.Exp10m1.hH]
      norm_num [abs_of_nonneg, abs_of_nonpos]
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    exact this
  have hP := horner_poly (by positivity) hT2 (by simpa using hi2R) hi2T
  set a := hornerM m i2 stirWs with had
  set P := 1 / 12 - T ^ 2 / 360 + (T ^ 2) ^ 2 / 1260 - (T ^ 2) ^ 3 / 1680 with hPd
  have haP : |val a - P| ≤ 1 / 2 ^ 54 := by
    have := abs_sub_le (val a) (hornerR (val i2) stirCs) P
    linarith only [this, ea, hE, hP]
  have hP0 : |P - 1 / 12| ≤ 1 / 300 := by
    have q0 : 0 ≤ T ^ 2 := by positivity
    have q2 : (T ^ 2) ^ 2 ≤ 1 := pow_le_one₀ q0 (hT2.trans (by norm_num))
    have q3 : (T ^ 2) ^ 3 ≤ 1 := pow_le_one₀ q0 (hT2.trans (by norm_num))
    have q2' : 0 ≤ (T ^ 2) ^ 2 := by positivity
    have q3' : 0 ≤ (T ^ 2) ^ 3 := by positivity
    rw [hPd, abs_le]; constructor <;> linarith only [q0, q2, q3, q2', q3', hT2]
  have ha1 : |val a| ≤ 1 / 11 := by
    rw [abs_le] at haP hP0 ⊢; constructor <;> linarith only [haP, hP0]
  -- the product
  obtain ⟨ft, et⟩ := mulM_err m fiy fa (by
    rw [abs_mul]
    have := mul_le_mul (show |val iy| ≤ 1 / 34 by rw [abs_of_nonneg hiy0]; exact hiy1) ha1
      (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  rw [h2u] at et
  have hcorr : Mathri.Real.stirCorr (val y) = T * P := by
    rw [corr_eq hy0.ne', hPd, ← hTd]; ring
  have hprod : |val iy * val a - T * P| ≤ T * (11 / 32) / 2 ^ 52 := by
    have e : val iy * val a - T * P = (val iy - T) * val a + T * (val a - P) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hT0]
    have b1 := mul_le_mul eiy ha1 (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left haP hT0.le
    linarith only [b1, b2, hT0]
  have hpa : |val iy * val a| ≤ 1 / 300 := by
    rw [abs_mul]
    have := mul_le_mul (show |val iy| ≤ 1 / 34 by rw [abs_of_nonneg hiy0]; exact hiy1) ha1
      (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  refine ⟨ft, ?_, ?_⟩
  · rw [hcorr]
    have := abs_sub_le (val (mul64M m iy a)) (val iy * val a) (T * P)
    have a3 : 1 / 2 ^ 52 * |val iy * val a| ≤ 1 / 2 ^ 52 * (1 / 300) :=
      mul_le_mul_of_nonneg_left hpa (by norm_num)
    have a4 : T * (11 / 32) / 2 ^ 52 ≤ 1 / 35 * (11 / 32) / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_right hT1 (show (0 : ℝ) ≤ 11 / 32 by norm_num)
      exact div_le_div_of_nonneg_right this (by norm_num)
    linarith only [this, a3, a4, et, hprod, h2η]
  · have := abs_sub_abs_le_abs_sub (val (mul64M m iy a)) (val iy * val a)
    have a3 : 1 / 2 ^ 52 * |val iy * val a| ≤ 1 / 2 ^ 52 * (1 / 300) :=
      mul_le_mul_of_nonneg_left hpa (by norm_num)
    linarith only [this, a3, et, hpa, h2η]

end Mathri.Lgamma
