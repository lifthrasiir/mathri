/-
The binary64 core of `hypotf`: from finite binary32 `x`, `y`,

    X = |x|, Y = |y|     in binary64, exact
    P = X·X, Q = Y·Y     exact: 24-bit factors
    s = P + Q            RN(x² + y²)
    r = √s               within (3/2 + 2^-28)·2^-53·h of h = √(x² + y²)

and the words of `P`, `Q` and `r`: `+0` at zero, otherwise positive and normal.
-/
import Mathri.Hypot.F32.Fn
import Mathri.F64.Cvt
import Mathri.F64.Scale

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|x|` in binary64. -/
def X64 (x : Binary32) : Binary64 := extF (ExecFloat.Binary.abs x)

/-- `|x|²` in binary64. -/
def sqF (x : Binary32) : Binary64 := X64 x * X64 x

/-- `RN(x² + y²)`. -/
def sF (x y : Binary32) : Binary64 := sqF x + sqF y

/-- `RN(√RN(x² + y²))`. -/
def rF (x y : Binary32) : Binary64 := ExecFloat.Binary.sqrt (sF x y)

/-! ## Values -/

theorem X64_spec {x : Binary32} (hx : F32.Fin32 x) : Fin64 (X64 x) ∧ val (X64 x) = |F32.val x| := by
  obtain ⟨h1, h2⟩ := ext_spec (F32.abs_fin hx)
  exact ⟨h1, h2.trans (F32.val_abs hx)⟩

/-- The square of a binary32 value is a binary64 value. -/
theorem onGrid_sq {x : Binary32} (hx : F32.Fin32 x) : OnGrid (F32.val x ^ 2) := by
  obtain ⟨M, E, hv, hM, hE⟩ := F32.onGrid_val hx
  refine ⟨M * M, 2 * E, ?_, ?_, by omega⟩
  · rw [hv]; push_cast
    rw [show (2 : ℤ) * E = E + E by ring, zpow_add₀ (by norm_num)]; ring
  · rw [abs_mul]
    have h0 := abs_nonneg M
    have : |M| * |M| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hM hM h0 h0
    omega

set_option maxRecDepth 8000 in
theorem sq_le {x : Binary32} (hx : F32.Fin32 x) : F32.val x ^ 2 ≤ (2 ^ (128 : ℤ)) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (F32.abs_val_lt x hx).le 2

set_option maxRecDepth 8000 in
theorem two_sq_le : 2 * ((2 : ℝ) ^ (128 : ℤ)) ^ 2 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
theorem sqF_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (sqF x) ∧ val (sqF x) = F32.val x ^ 2 := by
  obtain ⟨f, v⟩ := X64_spec hx
  have hvv : val (X64 x) * val (X64 x) = F32.val x ^ 2 := by rw [v, ← sq, sq_abs]
  have hf : Fin64 (sqF x) := mul_fin f f (by
    rw [hvv, abs_of_nonneg (sq_nonneg _)]
    have h1 := sq_le hx
    have h2 := two_sq_le
    generalize ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = B at h1 h2
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h2 ⊢
    linarith only [h1, h2, sq_nonneg (F32.val x)])
  exact ⟨hf, by rw [sqF, mul_exact hf (hvv ▸ onGrid_sq hx), hvv]⟩

set_option maxRecDepth 8000 in
theorem sF_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (sF x y) ∧ val (sF x y) = Model.roundAt fmt (F32.val x ^ 2 + F32.val y ^ 2) := by
  obtain ⟨fx, vx⟩ := sqF_spec hx
  obtain ⟨fy, vy⟩ := sqF_spec hy
  have hf : Fin64 (sF x y) := add_fin fx fy (by
    rw [vx, vy, abs_of_nonneg (by positivity)]
    have h1 := sq_le hx
    have h2 := sq_le hy
    have h3 := two_sq_le
    generalize ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = B at h1 h2 h3
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h3 ⊢
    linarith only [h1, h2, h3])
  exact ⟨hf, by rw [sF, add_val hf, vx, vy]⟩

theorem roundAt_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ Model.roundAt fmt v := by
  have := Model.roundAt_mono fmt h
  rwa [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero] at this

theorem rF_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (rF x y) ∧ val (rF x y) = Model.roundAt fmt (Real.sqrt (val (sF x y))) ∧
      0 ≤ val (rF x y) := by
  obtain ⟨fs, vs⟩ := sF_spec hx hy
  have hs0 : 0 ≤ val (sF x y) := vs ▸ roundAt_nonneg (by positivity)
  have hv := sqrt_val fs hs0
  exact ⟨sqrt_fin fs hs0, hv, hv ▸ roundAt_nonneg (Real.sqrt_nonneg _)⟩

/-! ## The error of `r` -/

/-- Two roundings around a square root, relative to a tiny absolute error: `s` within `u·N + η`
of `N`, `r` within `u·√s + η` of `√s`. -/
theorem sqrt_chain {N s r u η : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 50)
    (hN : 0 < N) (hηN : η ≤ u * N / 2 ^ 40) (hηh : η ≤ u * Real.sqrt N / 2 ^ 40) (hs0 : 0 ≤ s)
    (hs : |s - N| ≤ u * N + η) (hr : |r - Real.sqrt s| ≤ u * Real.sqrt s + η) :
    |r - Real.sqrt N| ≤ (3 / 2 + 1 / 2 ^ 28) * u * Real.sqrt N := by
  set h := Real.sqrt N with hh
  set q := Real.sqrt s with hq
  have h0 : 0 < h := Real.sqrt_pos.2 hN
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have hN' : N = h ^ 2 := (Real.sq_sqrt hN.le).symm
  have hs' : s = q ^ 2 := (Real.sq_sqrt hs0).symm
  set v := u * (1 + 1 / 2 ^ 40) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 / 2 ^ 49 := by rw [hv]; nlinarith only [hu, hu0]
  -- `|q² - h²| ≤ v·h²`
  have h1 : |q ^ 2 - h ^ 2| ≤ v * h ^ 2 := by
    rw [← hs', ← hN']; rw [hv]; nlinarith only [hs, hηN]
  have h1' := abs_le.1 h1
  -- `q ≥ (1 - v)·h`
  have h2 : (1 - v) * h ≤ q := by
    have hsq : ((1 - v) * h) ^ 2 ≤ q ^ 2 := by
      have : (1 - v) ^ 2 ≤ 1 - v := by nlinarith only [hv0, hv1]
      nlinarith only [this, h1'.1, sq_nonneg h]
    exact (pow_le_pow_iff_left₀ (by nlinarith only [hv1, h0]) q0 (by norm_num)).1 hsq
  -- `|q - h|·(2 - v)·h ≤ v·h²`
  have h3 : |q - h| ≤ v * (1 / 2 + v) * h := by
    have hqh : q + h ≥ (2 - v) * h := by linarith only [h2]
    have hprod : |q - h| * (q + h) ≤ v * h ^ 2 := by
      rw [← abs_of_nonneg (show 0 ≤ q + h by linarith only [q0, h0]), ← abs_mul,
        show (q - h) * (q + h) = q ^ 2 - h ^ 2 by ring]
      exact h1
    have hd := abs_nonneg (q - h)
    have : |q - h| * ((2 - v) * h) ≤ v * h ^ 2 :=
      (mul_le_mul_of_nonneg_left hqh hd).trans hprod
    have h2v : 0 < 2 - v := by linarith only [hv1]
    -- divide by `h`, then by `2 - v`
    have e1 : |q - h| * (2 - v) ≤ v * h := by
      have : |q - h| * (2 - v) * h ≤ v * h * h := by nlinarith only [this]
      exact le_of_mul_le_mul_right this h0
    have key : v * h ≤ v * (1 / 2 + v) * h * (2 - v) := by
      have h1v : 1 ≤ (1 / 2 + v) * (2 - v) := by nlinarith only [hv0, hv1]
      calc v * h = v * h * 1 := (mul_one _).symm
        _ ≤ v * h * ((1 / 2 + v) * (2 - v)) :=
            mul_le_mul_of_nonneg_left h1v (mul_nonneg hv0 h0.le)
        _ = v * (1 / 2 + v) * h * (2 - v) := by ring
    exact le_of_mul_le_mul_right (e1.trans key) h2v
  have h3' := abs_le.1 h3
  -- `|r - q| ≤ u·q + η`
  have h4 : |r - h| ≤ |r - q| + |q - h| := by
    calc |r - h| = |(r - q) + (q - h)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hq' : q ≤ h + v * (1 / 2 + v) * h := by linarith only [h3'.2]
  have h5 : u * q ≤ u * h + u * (v * (1 / 2 + v) * h) := by nlinarith only [hq', hu0]
  have hvv : v * (1 / 2 + v) ≤ u * (1 / 2 + 1 / 2 ^ 30) := by
    rw [hv]; nlinarith only [hu0, hu]
  have h6 : v * (1 / 2 + v) * h ≤ u * (1 / 2 + 1 / 2 ^ 30) * h := by
    nlinarith only [hvv, h0]
  have h7 : u * (v * (1 / 2 + v) * h) ≤ u * h / 2 ^ 40 := by
    have h40 : v * (1 / 2 + v) ≤ 1 / 2 ^ 40 := by nlinarith only [hvv, hu, hu0]
    calc u * (v * (1 / 2 + v) * h) = u * h * (v * (1 / 2 + v)) := by ring
      _ ≤ u * h * (1 / 2 ^ 40) := mul_le_mul_of_nonneg_left h40 (mul_nonneg hu0 h0.le)
      _ = u * h / 2 ^ 40 := by ring
  calc |r - h| ≤ |r - q| + |q - h| := h4
    _ ≤ (u * q + η) + v * (1 / 2 + v) * h := add_le_add hr h3
    _ ≤ (3 / 2 + 1 / 2 ^ 28) * u * h := by
        linarith only [h5, h6, h7, hηh, mul_nonneg hu0 h0.le]

/-- A nonzero binary32 value is at least `2^-149` in magnitude. -/
theorem abs_ge_of_ne {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨M, E, hv, -, hE⟩ := F32.onGrid_val hx
  have hM : M ≠ 0 := by rintro rfl; simp [hv] at h0
  have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM
  rw [hv, abs_mul, abs_of_pos (two_zpow_pos E)]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) hE
    _ = 1 * 2 ^ E := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (two_zpow_pos E).le

/-- `x² + y²` is zero or at least `2^-298`. -/
theorem norm2_ge {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    (2 : ℝ) ^ (-298 : ℤ) ≤ F32.val x ^ 2 + F32.val y ^ 2 := by
  have e : (2 : ℝ) ^ (-298 : ℤ) = ((2 : ℝ) ^ (-149 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [e]
  by_cases hx0 : F32.val x = 0
  · have hy0 : F32.val y ≠ 0 := by rintro hy0; rw [hx0, hy0] at h0; norm_num at h0
    have := pow_le_pow_left₀ (two_zpow_pos _).le (abs_ge_of_ne hy hy0) 2
    rw [sq_abs] at this
    linarith only [this, sq_nonneg (F32.val x)]
  · have := pow_le_pow_left₀ (two_zpow_pos _).le (abs_ge_of_ne hx hx0) 2
    rw [sq_abs] at this
    linarith only [this, sq_nonneg (F32.val y)]

/-- **The error of `r`**: within `(3/2 + 2^-28)·2^-53·h` of `h = √(x² + y²)`. -/
theorem rF_err {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    |val (rF x y) - norm (F32.val x) (F32.val y)| ≤
      (3 / 2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * norm (F32.val x) (F32.val y) := by
  set N := F32.val x ^ 2 + F32.val y ^ 2 with hN
  have hNl := norm2_ge hx hy h0
  obtain ⟨-, vs⟩ := sF_spec hx hy
  obtain ⟨-, vr, -⟩ := rF_spec hx hy
  have hs0 : 0 ≤ val (sF x y) := vs ▸ roundAt_nonneg h0.le
  have hsq : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sqrt N := by
    rw [show (2 : ℝ) ^ (-149 : ℤ) = Real.sqrt (((2 : ℝ) ^ (-149 : ℤ)) ^ 2) from
      (Real.sqrt_sq (two_zpow_pos _).le).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact hNl
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 50 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηN : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * N / 2 ^ 40 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-298 : ℤ) / 2 ^ 40 := by
      rw [← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by gcongr)
  have hηh : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * Real.sqrt N / 2 ^ 40 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-149 : ℤ) / 2 ^ 40 := by
      rw [← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by gcongr)
  have hs : |val (sF x y) - N| ≤ 2 ^ (-53 : ℤ) * N + 2 ^ (-1075 : ℤ) := by
    have := round_err N
    rwa [← vs, abs_of_pos h0] at this
  have hr : |val (rF x y) - Real.sqrt (val (sF x y))| ≤
      2 ^ (-53 : ℤ) * Real.sqrt (val (sF x y)) + 2 ^ (-1075 : ℤ) := by
    have := round_err (Real.sqrt (val (sF x y)))
    rwa [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  exact sqrt_chain (two_zpow_pos _).le hu h0 hηN hηh hs0 hs hr

end Mathri.Hypot.F32
