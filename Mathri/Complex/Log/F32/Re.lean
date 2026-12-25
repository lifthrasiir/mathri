/-
The real part of the binary32 complex logarithms, in binary64: with `w = u + iy`, `u` the real part
of `z` or of `1 + z`, and `W = u² + y²`, it is `log(W)/(2L)` below `W = 1/2` and
`log1p(W - 1)/(2L)` from there up, by the correctly rounded real functions.

The squares of binary32 values are binary64 values, so `W - 1` is a sum of three of them
(`x² + y² - 1`, or `2x + y² + x²`), which `sum3F` gives to within `2^-51` of itself however it
cancels; below `1/2` the sum `1 + x` is exact as well, and so is its square. `reF_rel`: the result is
within `2^-46` of the exact real part, relatively.
-/
module

public import Mathri.Complex.Log.Sum3
public import Mathri.Complex.Log.Spec
public import Mathri.Complex.Err
import Mathri.Complex.Log.Real
import Mathri.F32.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 rndF extF OnGrid fmt)

set_option exponentiation.threshold 2000

/-- What the real functions called promise, `log(x)/L` and `log(1 + x)/L` correctly rounded. -/
structure LogsOK (L : ℝ) (lg lp : Binary64 → Binary64) : Prop where
  lg_rn : ∀ x, Fin64 x → 0 < val x →
    Fin64 (lg x) ∧ val (lg x) = Model.roundAt fmt (Real.log (val x) / L)
  lg_zero : ∀ x, Fin64 x → val x = 0 → lg x = F64.ninf64
  lp_rn : ∀ x, Fin64 x → -1 < val x →
    Fin64 (lp x) ∧ val (lp x) = Model.roundAt fmt (Real.log (1 + val x) / L)

/-! ## The program -/

/-- The word of `1/2`, of `1` and of `-1`. -/
def wHalf : ℕ := 0x3fe0000000000000
def wOne : ℕ := 0x3ff0000000000000
def wMOne : ℕ := 0xbff0000000000000

/-- `u`: the real part of `w`. -/
def uF (one : Bool) (X : Binary64) : Binary64 := if one then d64 wOne + X else X

/-- `W - 1`. -/
def tF (one : Bool) (X Y : Binary64) : Binary64 :=
  if one then sum3F (X + X) (Y * Y) (X * X) else sum3F (X * X) (Y * Y) (d64 wMOne)

/-- `W`, where it is below `1/2`. -/
def nF (U Y : Binary64) : Binary64 := U * U + Y * Y

/-- The real part, before the last rounding. -/
def reF (one : Bool) (lg lp : Binary64 → Binary64) (X Y : Binary64) : Binary64 :=
  d64 wHalf * (if decide (nF (uF one X) Y < d64 wHalf) then lg (nF (uF one X) Y)
    else lp (tF one X Y))

/-! ## The constants -/

theorem wHalf_spec : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := F64.of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩
theorem wOne_spec : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩
theorem wMOne_spec : Fin64 (d64 wMOne) ∧ val (d64 wMOne) = -1 := by
  have := F64.of_decodes (w := wMOne) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The grid of binary32 values and their squares -/

/-- What the proof uses of a binary32 value `v`: its size, and that it is a 24-bit multiple of a
power of two from `2^-149` up. -/
def Is32 (v : ℝ) : Prop := |v| ≤ 2 ^ 128 ∧ F32.OnGrid v

theorem is32 {x : Binary32} (h : F32.Fin32 x) : Is32 (F32.val x) := by
  refine ⟨?_, F32.onGrid_val h⟩
  have h1 : |F32.val x| ≤ (Model.posMaxFinite F32.fmt).toReal :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ h
  rw [F32.posMax_eq] at h1
  exact h1.trans (by norm_num)

private theorem pow_split {k : ℤ} (h : -298 ≤ k) :
    (2 : ℝ) ^ k = 2 ^ (k + 298).toNat * 2 ^ (-298 : ℤ) := by
  rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
  congr 1; omega

theorem Is32.sq {v : ℝ} (h : Is32 v) : OnGrid (v * v) ∧ |v * v| ≤ 2 ^ 256 ∧
    ∃ n : ℤ, v * v = n * 2 ^ (-298 : ℤ) := by
  obtain ⟨hb, m, e, rfl, hm, he⟩ := h
  have e1 : (m : ℝ) * 2 ^ e * (m * 2 ^ e) = ((m * m : ℤ) : ℝ) * 2 ^ (e + e) := by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring
  refine ⟨⟨m * m, e + e, e1, ?_, by omega⟩, ?_, ?_⟩
  · rw [abs_mul]
    have := abs_nonneg m
    nlinarith only [hm, this]
  · rw [abs_mul, show (2 : ℝ) ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num]
    exact mul_le_mul hb hb (abs_nonneg _) (by positivity)
  · refine ⟨m * m * 2 ^ (e + e + 298).toNat, ?_⟩
    rw [e1, pow_split (by omega)]; push_cast; ring

theorem Is32.dbl {v : ℝ} (h : Is32 v) : OnGrid (v + v) ∧ |v + v| ≤ 2 ^ 129 ∧
    ∃ n : ℤ, v + v = n * 2 ^ (-298 : ℤ) := by
  obtain ⟨hb, m, e, rfl, hm, he⟩ := h
  have e1 : (m : ℝ) * 2 ^ e + m * 2 ^ e = (m : ℝ) * 2 ^ (e + 1) := by
    rw [zpow_add₀ (by norm_num)]; ring
  refine ⟨⟨m, e + 1, e1, by omega, by omega⟩, ?_, ?_⟩
  · have := abs_add_le ((m : ℝ) * 2 ^ e) (m * 2 ^ e)
    rw [show (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 by norm_num]; linarith only [this, hb]
  · refine ⟨m * 2 ^ (e + 1 + 298).toNat, ?_⟩
    rw [e1, pow_split (by omega)]; push_cast; ring

/-- For `|1 + x| ≤ 3/4`, the sum and its square are binary64 values. -/
theorem Is32.one_add {v : ℝ} (h : Is32 v) (h1 : |1 + v| ≤ 3 / 4) :
    OnGrid (1 + v) ∧ OnGrid ((1 + v) * (1 + v)) := by
  obtain ⟨a, b⟩ := abs_le.1 h1
  have hv : (2 : ℝ) ^ (-2 : ℤ) ≤ |v| := by
    rw [abs_of_nonpos (by linarith only [b])]; norm_num; linarith only [b]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le h.2 (-2) hv
  have e1 : 1 + v = ((n + 2 ^ 25 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
    rw [hn]; push_cast; rw [add_mul]; norm_num; ring
  have hk : |n + 2 ^ 25| ≤ 2 ^ 25 := by
    have h2 : |((n + 2 ^ 25 : ℤ) : ℝ)| * 2 ^ (-25 : ℤ) ≤ 3 / 4 := by
      rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-25 : ℤ))] at h1; exact h1
    have h3 : |((n + 2 ^ 25 : ℤ) : ℝ)| ≤ 2 ^ 25 := by
      norm_num at h2 ⊢; linarith only [h2]
    exact_mod_cast h3
  rw [e1]
  generalize n + 2 ^ 25 = k at hk
  refine ⟨⟨k, -25, rfl, by omega, by norm_num⟩, ⟨k * k, -50, ?_, ?_, by norm_num⟩⟩
  · rw [show (-50 : ℤ) = -25 + -25 by norm_num, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]; have := abs_nonneg k; nlinarith only [hk, this]

/-! ## `u` and `W` -/

/-- `u`, below `3/4` exact with its square. -/
theorem uF_spec (one : Bool) {X : Binary64} (fX : Fin64 X) (hX : Is32 (val X)) :
    Fin64 (uF one X) ∧ |val (uF one X)| ≤ 2 ^ 130 ∧
      |val (uF one X) - (off one + val X)| ≤ 2 ^ (-53 : ℤ) * |off one + val X| ∧
      (|off one + val X| < 3 / 4 ∨ |val (uF one X)| < 3 / 4 →
        val (uF one X) = off one + val X ∧ OnGrid (val (uF one X) * val (uF one X))) := by
  cases one
  · simp only [uF, off, Bool.false_eq_true, ite_false, zero_add, sub_self, abs_zero]
    exact ⟨fX, hX.1.trans (by norm_num), by positivity, fun _ => ⟨trivial, hX.sq.1⟩⟩
  · simp only [uF, off, ite_true]
    obtain ⟨f1, v1⟩ := wOne_spec
    have hs := abs_add_le (1 : ℝ) (val X)
    rw [abs_one] at hs
    obtain ⟨f, v, e⟩ := F64.op_add f1 fX (by
      rw [v1]; exact (hs.trans (add_le_add_right hX.1 1)).trans (by norm_num))
    rw [v1] at v e
    have hr : |val (d64 wOne + X) - (1 + val X)| ≤ 2 ^ (-53 : ℤ) * |1 + val X| := by
      by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 + val X|
      · rw [v]; exact Mathri.Complex.rn_rel h
      · have h2 := (not_le.1 h).trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) < 3 / 4)
        rw [v, F64.roundAt_of_onGrid (hX.one_add h2.le).1, sub_self, abs_zero]; positivity
    refine ⟨f, ?_, hr, fun h => ?_⟩
    · have h1 := abs_sub_abs_le_abs_sub (val (d64 wOne + X)) (1 + val X)
      have h2 := hX.1
      norm_num at *
      linarith only [h1, h2, hr, hs]
    · have h34 : |1 + val X| ≤ 3 / 4 := by
        rcases h with h | h
        · exact h.le
        · by_contra hc
          have hc := not_le.1 hc
          have g : OnGrid (3 / 4) := ⟨3, -2, by norm_num, by norm_num, by norm_num⟩
          rw [v] at h
          rcases lt_abs.1 hc with hc | hc
          · have := F64.rn_ge g hc.le
            exact absurd h (not_lt.2 (this.trans (le_abs_self _)))
          · have := F64.rn_le (F64.onGrid_neg g) (by linarith only [hc] : 1 + val X ≤ -(3 / 4))
            exact absurd h (not_lt.2 (by linarith only [this, neg_le_abs (Model.roundAt fmt (1 + val X))]))
      obtain ⟨g1, g2⟩ := hX.one_add h34
      have e1 : val (d64 wOne + X) = 1 + val X := by rw [v, F64.roundAt_of_onGrid g1]
      exact ⟨e1, by rw [e1]; exact g2⟩

/-- `W`: below `1/2` it is one rounding of the exact one, and otherwise the exact one is at least
`15/32`. -/
theorem nF_spec (one : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hX : Is32 (val X))
    (hY : Is32 (val Y)) :
    Fin64 (nF (uF one X) Y) ∧
      (val (nF (uF one X) Y) < 1 / 2 →
        val (nF (uF one X) Y) = Model.roundAt fmt ((off one + val X) ^ 2 + val Y ^ 2) ∧
          (off one + val X) ^ 2 + val Y ^ 2 < 1 / 2) ∧
      (1 / 2 ≤ val (nF (uF one X) Y) → 15 / 32 ≤ (off one + val X) ^ 2 + val Y ^ 2) := by
  obtain ⟨fU, bU, -, hU⟩ := uF_spec one fX hX
  set U := uF one X
  set u := off one + val X
  obtain ⟨gY, bY, -⟩ := hY.sq
  have bUU : |val U * val U| ≤ 2 ^ 260 := by
    rw [abs_mul, show (2 : ℝ) ^ 260 = 2 ^ 130 * 2 ^ 130 by norm_num]
    exact mul_le_mul bU bU (abs_nonneg _) (by positivity)
  obtain ⟨f1, v1, e1⟩ := F64.op_mul fU fU (bUU.trans (by norm_num))
  obtain ⟨f2, v2, -⟩ := F64.op_mul fY fY (bY.trans (by norm_num))
  rw [F64.roundAt_of_onGrid gY] at v2
  have b3 : |val (U * U) + val (Y * Y)| ≤ 2 ^ 1000 := by
    have h1 := abs_add_le (val (U * U)) (val (Y * Y))
    have h2 := abs_sub_abs_le_abs_sub (val (U * U)) (val U * val U)
    rw [v2] at h1 ⊢
    norm_num at *; linarith only [h1, h2, e1, bUU, bY]
  obtain ⟨f3, v3, -⟩ := F64.op_add f1 f2 b3
  have g12 : OnGrid (1 / 2) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  have g15 : OnGrid (15 / 32) := ⟨15, -5, by norm_num, by norm_num, by norm_num⟩
  have g0 : OnGrid 0 := F64.onGrid_zero
  have hy2 : 0 ≤ val Y * val Y := mul_self_nonneg _
  have hu2 : 0 ≤ val (U * U) := by rw [v1]; exact F64.rn_ge g0 (mul_self_nonneg _)
  refine ⟨f3, fun h => ?_, fun h => ?_⟩
  · change val (U * U + Y * Y) < 1 / 2 at h
    have s1 : val (U * U) + val (Y * Y) < 1 / 2 := by
      by_contra hc; rw [v3] at h; exact absurd h (not_lt.2 (F64.rn_ge g12 (not_lt.1 hc)))
    have s2 : val U * val U < 1 / 2 := by
      by_contra hc
      have := F64.rn_ge g12 (not_lt.1 hc)
      rw [← v1] at this; rw [v2] at s1; linarith only [this, s1, hy2]
    have s3 : |val U| < 3 / 4 := abs_lt_of_sq_lt_sq (by nlinarith only [s2]) (by norm_num)
    obtain ⟨eu, gu⟩ := hU (.inr s3)
    rw [F64.roundAt_of_onGrid gu, eu] at v1
    change val (U * U + Y * Y) = _ ∧ _
    rw [v3, v1, v2, ← pow_two, ← pow_two]
    rw [v1, v2, ← pow_two, ← pow_two] at s1
    exact ⟨rfl, s1⟩
  · change 1 / 2 ≤ val (U * U + Y * Y) at h
    by_contra hc
    have hc := not_le.1 hc
    have s3 : |u| < 3 / 4 := abs_lt_of_sq_lt_sq (by nlinarith only [hc, sq_nonneg (val Y)]) (by norm_num)
    obtain ⟨eu, gu⟩ := hU (.inl s3)
    rw [F64.roundAt_of_onGrid gu, eu] at v1
    rw [v3, v1, v2] at h
    have := F64.rn_le g15 (by rw [← pow_two, ← pow_two]; exact hc.le : u * u + val Y * val Y ≤ 15 / 32)
    linarith only [h, this]

/-- `W - 1`, to within `2^-51` of itself. -/
theorem tF_spec (one : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hX : Is32 (val X))
    (hY : Is32 (val Y)) :
    Fin64 (tF one X Y) ∧
      |val (tF one X Y) - ((off one + val X) ^ 2 + val Y ^ 2 - 1)| ≤
        1 / 2 ^ 51 * |(off one + val X) ^ 2 + val Y ^ 2 - 1| ∧
      (∃ n : ℤ, (off one + val X) ^ 2 + val Y ^ 2 - 1 = n * 2 ^ (-298 : ℤ)) ∧
      |(off one + val X) ^ 2 + val Y ^ 2 - 1| ≤ 2 ^ 300 := by
  obtain ⟨gY, bY, nY, hnY⟩ := hY.sq
  obtain ⟨gX, bX, nX, hnX⟩ := hX.sq
  obtain ⟨gD, bD, nD, hnD⟩ := hX.dbl
  obtain ⟨f2, v2, -⟩ := F64.op_mul fY fY (bY.trans (by norm_num))
  rw [F64.roundAt_of_onGrid gY] at v2
  obtain ⟨f1, v1, -⟩ := F64.op_mul fX fX (bX.trans (by norm_num))
  rw [F64.roundAt_of_onGrid gX] at v1
  cases one
  · obtain ⟨f3, v3⟩ := wMOne_spec
    have e : (off false + val X) ^ 2 + val Y ^ 2 - 1 = val X * val X + val Y * val Y + -1 := by
      simp only [off, Bool.false_eq_true, ite_false]; ring
    have := sum3F_rel f1 f2 f3 (by rw [v1]; exact bX.trans (by norm_num))
      (by rw [v2]; exact bY.trans (by norm_num)) (by rw [v3]; norm_num)
    rw [v1, v2, v3] at this
    rw [e]
    refine ⟨this.1, this.2, ⟨nX + nY - 2 ^ 298, ?_⟩, ?_⟩
    · rw [hnX, hnY]; push_cast; rw [sub_mul, add_mul]; norm_num; ring
    · have h1 := abs_add_le (val X * val X + val Y * val Y) (-1)
      have h2 := abs_add_le (val X * val X) (val Y * val Y)
      rw [abs_neg, abs_one] at h1
      norm_num at *; linarith only [h1, h2, bX, bY]
  · obtain ⟨f3, v3, -⟩ := F64.op_add fX fX (bD.trans (by norm_num))
    rw [F64.roundAt_of_onGrid gD] at v3
    have e : (off true + val X) ^ 2 + val Y ^ 2 - 1 =
        (val X + val X) + val Y * val Y + val X * val X := by
      simp only [off, ite_true]; ring
    have := sum3F_rel f3 f2 f1 (by rw [v3]; exact bD.trans (by norm_num))
      (by rw [v2]; exact bY.trans (by norm_num)) (by rw [v1]; exact bX.trans (by norm_num))
    rw [v1, v2, v3] at this
    rw [e]
    refine ⟨this.1, this.2, ⟨nD + nY + nX, ?_⟩, ?_⟩
    · rw [hnX, hnY, hnD]; push_cast; ring
    · have h1 := abs_add_le (val X + val X + val Y * val Y) (val X * val X)
      have h2 := abs_add_le (val X + val X) (val Y * val Y)
      norm_num at *; linarith only [h1, h2, bX, bY, bD]

/-! ## The real part -/

/-- A correctly rounded value of `v'`, near `v`, times `1/2`. -/
private theorem half_rel {R : Binary64} {v v' : ℝ} (fR : Fin64 R) (hR : val R = Model.roundAt fmt v')
    (h : |v' - v| ≤ 2 ^ (-47 : ℤ) * |v|) (hn : v = 0 ∨ (1 / 2 ^ 400 ≤ |v| ∧ |v| ≤ 2 ^ 400)) :
    Rel (d64 wHalf * R) (v / 2) (2 ^ (-40 : ℤ)) := by
  have hn' : v = 0 ∨ Nml v := hn.imp_right fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  have hn2 : 1 / 2 * v = 0 ∨ Nml (1 / 2 * v) := by
    rcases hn with rfl | hb
    · left; ring
    · right
      have e : |1 / 2 * v| = |v| / 2 := by rw [abs_mul]; norm_num; ring
      constructor <;> rw [e] <;> norm_num at hb ⊢ <;> linarith only [hb.1, hb.2]
  have r1 : Rel R v (2 ^ (-46 : ℤ)) :=
    .of_op (z := v') (k := 2 ^ (-47 : ℤ)) (by norm_num) h hn' (fun _ => ⟨fR, hR⟩) (by norm_num)
  have r2 : Rel (d64 wHalf) (1 / 2) 0 := by
    have := Rel.exact wHalf_spec.1; rwa [wHalf_spec.2] at this
  rw [show v / 2 = 1 / 2 * v by ring]
  exact r2.mul r1 le_rfl (by norm_num) hn2 (by norm_num)

private theorem div_bounds {a L : ℝ} (hL : 1 / 2 ≤ L) (hL4 : L ≤ 4) (h0 : 1 / 2 ^ 320 ≤ |a|)
    (h1 : |a| ≤ 2 ^ 320) : 1 / 2 ^ 400 ≤ |a / L| ∧ |a / L| ≤ 2 ^ 400 := by
  have hL0 : 0 < L := by linarith only [hL]
  rw [abs_div, abs_of_pos hL0]
  constructor
  · rw [le_div_iff₀ hL0]
    have a1 : (1 : ℝ) / 2 ^ 400 * 4 ≤ 1 / 2 ^ 320 := by norm_num
    have b := mul_le_mul_of_nonneg_left hL4 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
    linarith only [a1, b, h0]
  · rw [div_le_iff₀ hL0]
    have a1 : (2 : ℝ) ^ 320 ≤ 2 ^ 400 * (1 / 2) := by norm_num
    have b := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 ^ 400)
    linarith only [a1, b, h1]

private theorem div_err {a b e L : ℝ} (hL : 1 / 2 ≤ L) (h : |a - b| ≤ e * |b|) :
    |a / L - b / L| ≤ e * |b / L| := by
  have hL0 : 0 < L := by linarith only [hL]
  rw [← sub_div, abs_div, abs_div, abs_of_pos hL0, mul_div_assoc']
  exact div_le_div_of_nonneg_right h hL0.le

/-- The branch below `1/2`. -/
private theorem re_small {W N L : ℝ} {R : Binary64} (hL : 1 / 2 ≤ L) (hL4 : L ≤ 4)
    (hW : 1 / 2 ^ 298 ≤ W) (hW2 : W < 1 / 2) (hN : N = Model.roundAt fmt W)
    (hR : 0 < N → Fin64 R ∧ val R = Model.roundAt fmt (Real.log N / L)) :
    Rel (d64 wHalf * R) (Real.log W / L / 2) (2 ^ (-40 : ℤ)) := by
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have e0 : |N - W| ≤ 2 ^ (-53 : ℤ) * W := by
    have := Mathri.Complex.rn_rel (v := W) (by rw [abs_of_pos hW0]; exact le_trans (by norm_num) hW)
    rwa [← hN, abs_of_pos hW0] at this
  obtain ⟨hN0, hp⟩ := log_pert hW0 hW2.le (by norm_num) e0
  obtain ⟨fR, vR⟩ := hR hN0
  have lo : 1 / 2 ^ 320 ≤ |Real.log W| := by
    have h1 := le_abs_log1p (T := W - 1) (by linarith only [hW0])
    rw [show 1 + (W - 1) = W by ring, abs_of_neg (by linarith only [hW2] : W - 1 < 0)] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by linarith only [hW2])]
    norm_num; linarith only [hW2, hW0]
  have hi : |Real.log W| ≤ 2 ^ 320 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hW0
    have h2 : W⁻¹ ≤ 2 ^ 298 := by
      rw [inv_le_comm₀ hW0 (by positivity), ← one_div]; exact hW
    have h3 : Real.log W ≤ 0 := Real.log_nonpos hW0.le (by linarith only [hW2])
    rw [abs_of_nonpos h3]
    have : (2 : ℝ) ^ 298 ≤ 2 ^ 320 := by norm_num
    linarith only [h1, h2, this]
  refine half_rel fR vR (div_err hL (hp.trans ?_)) (.inr (div_bounds hL hL4 lo hi))
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- The branch from `1/2` up. -/
private theorem re_large {T T' L : ℝ} {R : Binary64} (hL : 1 / 2 ≤ L) (hL4 : L ≤ 4)
    (hT : -17 / 32 ≤ T) (hT2 : T ≤ 2 ^ 300) (hn : ∃ n : ℤ, T = n * 2 ^ (-298 : ℤ))
    (hT' : |T' - T| ≤ 1 / 2 ^ 51 * |T|)
    (hR : -1 < T' → Fin64 R ∧ val R = Model.roundAt fmt (Real.log (1 + T') / L)) :
    Rel (d64 wHalf * R) (Real.log (1 + T) / L / 2) (2 ^ (-40 : ℤ)) := by
  obtain ⟨h1, hp⟩ := log1p_pert hT (by positivity) (by norm_num) hT'
  obtain ⟨fR, vR⟩ := hR h1
  refine half_rel fR vR (div_err hL (hp.trans ?_)) ?_
  · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  obtain ⟨n, hn⟩ := hn
  by_cases hn0 : n = 0
  · left; rw [hn, hn0]; simp
  right
  have lT : 1 / 2 ^ 298 ≤ |T| := by
    rw [hn, abs_mul, abs_of_pos (F64.two_zpow_pos _)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have e : (2 : ℝ) ^ (-298 : ℤ) = 1 / 2 ^ 298 := by norm_num
    rw [e]; exact le_mul_of_one_le_left (by positivity) this
  have hT0 := abs_nonneg T
  refine div_bounds hL hL4 ?_ ?_
  · refine le_trans ?_ (le_abs_log1p (by linarith only [hT]))
    rw [le_div_iff₀ (by linarith only [hT0])]
    rcases le_total |T| 1 with h | h <;> norm_num at * <;> linarith only [lT, h]
  · have hp0 : 0 < 1 + T := by linarith only [hT]
    have a := Real.log_le_sub_one_of_pos hp0
    have b := Real.one_sub_inv_le_log_of_pos hp0
    have c : (1 + T)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hp0 (by norm_num)]; linarith only [hT]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith only [a, b, c, hT2]

/-- **The real part**, off the pole. -/
theorem reF_rel {one : Bool} {L : ℝ} {lg lp : Binary64 → Binary64} (hl : LogsOK L lg lp)
    (hL : 1 / 2 ≤ L) (hL4 : L ≤ 4) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y)
    (hX : Is32 (val X)) (hY : Is32 (val Y)) (hw : off one + val X ≠ 0 ∨ val Y ≠ 0) :
    Rel (reF one lg lp X Y)
      (Real.log ((off one + val X) ^ 2 + val Y ^ 2) / L / 2) (2 ^ (-40 : ℤ)) := by
  obtain ⟨fN, h1, h2⟩ := nF_spec one fX fY hX hY
  obtain ⟨fT, eT, ⟨n, hn⟩, bT⟩ := tF_spec one fX fY hX hY
  obtain ⟨fH, vH⟩ := wHalf_spec
  set W := (off one + val X) ^ 2 + val Y ^ 2 with hWd
  have hW0 : 0 < W := by
    rcases hw with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this
      linarith only [this, sq_nonneg (val Y), hWd]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this
      linarith only [this, sq_nonneg (off one + val X), hWd]
  have hlt : nF (uF one X) Y < d64 wHalf ↔ val (nF (uF one X) Y) < 1 / 2 := by
    rw [F64.lt_iff fN fH, vH]
  unfold reF
  by_cases h : val (nF (uF one X) Y) < 1 / 2
  · rw [ite_eq_left (decide_eq_true (hlt.2 h))]
    obtain ⟨eN, hW2⟩ := h1 h
    refine re_small hL hL4 ?_ hW2 eN (fun h0 => hl.lg_rn _ fN h0)
    have e : W = ((n + 2 ^ 298 : ℤ) : ℝ) * 2 ^ (-298 : ℤ) := by
      push_cast; rw [add_mul, ← hn]; norm_num
    have hp : (0 : ℝ) < 2 ^ (-298 : ℤ) := F64.two_zpow_pos _
    have : (0 : ℝ) < ((n + 2 ^ 298 : ℤ) : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hp.le
      rw [← e] at this; linarith only [this, hW0]
    have h1 : (1 : ℝ) ≤ ((n + 2 ^ 298 : ℤ) : ℝ) := by exact_mod_cast this
    rw [e, show (1 : ℝ) / 2 ^ 298 = 2 ^ (-298 : ℤ) by norm_num]
    exact le_mul_of_one_le_left hp.le h1
  · rw [ite_eq_right (by simpa using fun h' => h (hlt.1 h'))]
    have hW := h2 (not_lt.1 h)
    have := re_large (T := W - 1) (R := lp (tF one X Y)) hL hL4 (by linarith only [hW])
      ((le_abs_self _).trans bT) ⟨n, hn⟩ eT (fun h1 => hl.lp_rn _ fT h1)
    rwa [show 1 + (W - 1) = W by ring] at this

set_option maxRecDepth 10000 in
/-- At the pole `-∞`. -/
theorem reF_pole {one : Bool} {L : ℝ} {lg lp : Binary64 → Binary64} (hl : LogsOK L lg lp)
    {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hX : Is32 (val X)) (hY : Is32 (val Y))
    (h0 : off one + val X = 0) (h0' : val Y = 0) : rndF (reF one lg lp X Y) = F32.ninf32 := by
  obtain ⟨fN, h1, h2⟩ := nF_spec one fX fY hX hY
  obtain ⟨fH, vH⟩ := wHalf_spec
  have hW : (off one + val X) ^ 2 + val Y ^ 2 = 0 := by rw [h0, h0']; norm_num
  rw [hW] at h1 h2
  have h : val (nF (uF one X) Y) < 1 / 2 := by
    by_contra hc; have := h2 (not_lt.1 hc); norm_num at this
  have hv := (h1 h).1
  rw [F64.roundAt_of_onGrid F64.onGrid_zero] at hv
  unfold reF
  rw [ite_eq_left (decide_eq_true ((F64.lt_iff fN fH).2 (by rw [vH]; exact h))), hl.lg_zero _ fN hv]
  decide

end Mathri.Complex.Log
