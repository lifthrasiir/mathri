/-
The small arm of the binary32 `log2p1` programs (`Mathri.Log2p1.lpSmallM`) in any rounding mode:
for a finite `0 < |x| < 2^-13`, `X·(s1 + X·(s2 + X·(s3 + X·s4)))` is within `4·2^-52·|log2 (1 + x)|`
of `log2 (1 + x)` (`lpSmall_err`).

The series to degree 4 leaves `|x|^5/(1 - |x|)` (`log_one_add_taylor4`), less than `2^-52·|x|`; each
coefficient is within half an ulp of `±1/(i·log 2)`; the evaluation adds `2.9·2^-52·|x|` at most, and
`|log2 (1 + x)| ≥ 1.44·|x|`.
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F32.Main
import Mathri.Log2p1.Real
import Mathri.F64.Err
import Mathri.F64.Horner

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem lpW_s3 : Fin64 (f64w lpW.s3) ∧ |val (f64w lpW.s3) - 1 / Real.log 2 / 3| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := lpW.s3) (q := 8663094464742397 / 2 ^ 54) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := lam_mem
  have a : -(1 : ℚ) / 2 ^ 55 ≤ 8663094464742397 / 2 ^ 54 - lamHi / 3 := by
    norm_num [lamHi, Mathri.Real.ln2Lo]
  have b : (8663094464742397 / 2 ^ 54 : ℚ) - lamLo / 3 ≤ 1 / 2 ^ 55 := by
    norm_num [lamLo, Mathri.Real.ln2Hi]
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  rw [v, abs_le]
  constructor <;> linarith only [a', b', h1, h2]

theorem lpW_s4 : Fin64 (f64w lpW.s4) ∧ |val (f64w lpW.s4) + 1 / Real.log 2 / 4| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := lpW.s4) (q := -3248660424278399 / 2 ^ 53) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := lam_mem
  have a : -(1 : ℚ) / 2 ^ 55 ≤ -3248660424278399 / 2 ^ 53 + lamLo / 4 := by
    norm_num [lamLo, Mathri.Real.ln2Hi]
  have b : (-3248660424278399 / 2 ^ 53 : ℚ) + lamHi / 4 ≤ 1 / 2 ^ 55 := by
    norm_num [lamHi, Mathri.Real.ln2Lo]
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  rw [v, abs_le]
  constructor <;> linarith only [a', b', h1, h2]

/-- A product by `X` (`|X| ≤ ε`) of a value within `E0` of `A`, rounded. -/
private theorem mulX_step {U H X a A p ε e E0 B : ℝ} (hU : 0 ≤ U) (hX : |X| ≤ ε) (ha : |a - A| ≤ e)
    (he : e ≤ E0) (hA : |A| ≤ B) (hp : |p - X * a| ≤ U * |X * a| + H) :
    |p - X * A| ≤ ε * E0 + U * (ε * (B + E0)) + H := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hX
  have h := horner_mul hU hX ha hA hp
  have h1 : ε * e ≤ ε * E0 := mul_le_mul_of_nonneg_left he hε
  have h2 : U * (ε * (B + e)) ≤ U * (ε * (B + E0)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [he]) hε) hU
  linarith only [h, h1, h2]

/-- A sum `s + p`, rounded, with `p` within `e` of `X·A`. -/
private theorem add_step {U H s p a XA e B : ℝ} (hU : 0 ≤ U) (hp : |p - XA| ≤ e)
    (hQ : |s + XA| ≤ B) (ha : |a - (s + p)| ≤ U * |s + p| + H) :
    |a - (s + XA)| ≤ e + U * (B + e) + H := by
  have hz : |s + p - (s + XA)| ≤ e := by rw [show s + p - (s + XA) = p - XA by ring]; exact hp
  have h := Mathri.F64.err_rnd hU ha hz
  have h2 : U * (|s + XA| + e) ≤ U * (B + e) := mul_le_mul_of_nonneg_left (by linarith only [hQ]) hU
  linarith only [h, h2]

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem abs_ge_149 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨M, e, hX, -, he⟩ := F32.onGrid_val hx
  rw [hX, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have hM : M ≠ 0 := by rintro rfl; rw [hX] at h0; simp at h0
  have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by
    have : (1 : ℤ) ≤ |M| := Int.one_le_abs hM
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  nlinarith only [h1, h2, zpow_pos (by norm_num : (0 : ℝ) < 2) e]

/-- **The small arm**: within `4·2^-52·|log2 (1 + x)|` of `log2 (1 + x)`, in every mode. -/
theorem lpSmall_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hs : |F32.val x| < 1 / 2 ^ 13) :
    Fin64 (lpSmallM m lpW x) ∧
      |val (lpSmallM m lpW x) - log2p1R (F32.val x)| ≤ 4 / 2 ^ 52 * |log2p1R (F32.val x)| := by
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, e1⟩ := lpW_t1
  obtain ⟨f2, e2⟩ := lpW_t2
  obtain ⟨f3, e3⟩ := lpW_s3
  obtain ⟨f4, e4⟩ := lpW_s4
  obtain ⟨hl1, hl2⟩ := lam_bounds
  set lm := 1 / Real.log 2 with hlm
  set ε := |F32.val x| with hεd
  have hε0 : 0 < ε := abs_pos.2 h0
  have h149 := abs_ge_149 hx h0
  rw [← hεd] at h149
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  set U : ℝ := 1 / 2 ^ 52 with hUd
  have hU : (0 : ℝ) ≤ U := by positivity
  set H : ℝ := 2 * η with hHd
  have hH0 : 0 ≤ H := by positivity
  have hHε : H ≤ ε / 2 ^ 900 := by
    have : H ≤ 2 ^ (-149 : ℤ) / 2 ^ 900 := by
      rw [hHd]; show 2 * (2 : ℝ) ^ (-1075 : ℤ) ≤ _
      rw [show (2 : ℝ) ^ (-149 : ℤ) / 2 ^ 900 = 2 ^ (-1049 : ℤ) by norm_num,
        show (2 : ℝ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by gcongr)
  have hX : |val (extM m x)| ≤ ε := by rw [vX]
  -- the coefficient magnitudes
  have hs1 : |val (f64w lpW.t1)| ≤ 1.4428 := by
    obtain ⟨a, b⟩ := abs_le.1 e1; rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  have hs2 : |val (f64w lpW.t2)| ≤ 0.7214 := by
    obtain ⟨a, b⟩ := abs_le.1 e2; rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  have hs3 : |val (f64w lpW.s3)| ≤ 0.481 := by
    obtain ⟨a, b⟩ := abs_le.1 e3; rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  have hs4 : |val (f64w lpW.s4)| ≤ 0.3607 := by
    obtain ⟨a, b⟩ := abs_le.1 e4; rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  have hε1 : ε ≤ 1 / 2 ^ 13 := hs.le
  -- the evaluation
  have hX1 : |val (extM m x)| ≤ 1 := by linarith only [hX, hε1]
  have c4 : |val (f64w lpW.s4)| ≤ 1 := hs4.trans (by norm_num)
  have c3 : |val (f64w lpW.s3)| ≤ 1 := hs3.trans (by norm_num)
  have c2 : |val (f64w lpW.t2)| ≤ 1 := hs2.trans (by norm_num)
  have c1 : |val (f64w lpW.t1)| ≤ 2 := hs1.trans (by norm_num)
  obtain ⟨fp4, ep4, bp4⟩ := rm_mul m fX f4 hX1 c4 (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rm_add m f3 fp4 c3 bp4 (by norm_num)
  obtain ⟨fp3, ep3, bp3⟩ := rm_mul m fX fa3 hX1 ba3 (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rm_add m f2 fp3 c2 bp3 (by norm_num)
  obtain ⟨fp2, ep2, bp2⟩ := rm_mul m fX fa2 hX1 ba2 (by norm_num)
  obtain ⟨fa1, ea1, ba1⟩ := rm_add m f1 fp2 c1 bp2 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rm_mul m fX fa1 hX1 ba1 (by norm_num)
  rw [hu, ← hHd] at ep4 ea3 ep3 ea2 ep2 ea1 ey
  set X := val (extM m x) with hXd
  set s1 := val (f64w lpW.t1)
  set s2 := val (f64w lpW.t2)
  set s3 := val (f64w lpW.s3)
  set s4 := val (f64w lpW.s4)
  -- the exact polynomial in the coefficients
  have hXs4 : |X * s4| ≤ ε * 0.3607 := pm hX hs4
  have hQ3 : |s3 + X * s4| ≤ 0.4811 := by
    refine (abs_add_le _ _).trans ?_; nlinarith only [hs3, hXs4, hε1]
  have hXQ3 : |X * (s3 + X * s4)| ≤ ε * 0.4811 := pm hX hQ3
  have hQ2 : |s2 + X * (s3 + X * s4)| ≤ 0.7215 := by
    refine (abs_add_le _ _).trans ?_; nlinarith only [hs2, hXQ3, hε1]
  have hXQ2 : |X * (s2 + X * (s3 + X * s4))| ≤ ε * 0.7215 := pm hX hQ2
  have hQ1 : |s1 + X * (s2 + X * (s3 + X * s4))| ≤ 1.4429 := by
    refine (abs_add_le _ _).trans ?_; nlinarith only [hs1, hXQ2, hε1]
  have hXv : X = F32.val x := vX
  refine ⟨fy, ?_⟩
  unfold lpSmallM
  -- `p4 ≈ X·s4`
  have h4 : |val (mul64M m (extM m x) (f64w lpW.s4)) - X * s4| ≤ U * (ε * 0.3607) + H := by
    have := mul_le_mul_of_nonneg_left hXs4 hU; exact ep4.trans (by linarith only [this])
  have h4b : U * (ε * 0.3607) + H ≤ U / 2 ^ 13 := by nlinarith only [hε1, hHε, hU]
  have h3 := add_step hU h4 hQ3 ea3
  have h3b : U * (ε * 0.3607) + H + U * (0.4811 + (U * (ε * 0.3607) + H)) + H ≤ 0.4812 * U := by
    have : U * (U * (ε * 0.3607) + H) ≤ U * (U / 2 ^ 13) := mul_le_mul_of_nonneg_left h4b hU
    rw [hUd] at this ⊢; norm_num at this ⊢; linarith only [this, h4b, hε1, hHε]
  have hp3 := mulX_step hU hX h3 h3b hQ3 ep3
  have hp3b : ε * (0.4812 * U) + U * (ε * (0.4811 + 0.4812 * U)) + H ≤ U / 2 ^ 12 := by
    rw [hUd]; norm_num; nlinarith only [hε1, hHε, hε0]
  have h2 := add_step hU (hp3.trans hp3b) hQ2 ea2
  have h2b : U / 2 ^ 12 + U * (0.7215 + U / 2 ^ 12) + H ≤ 0.7218 * U := by
    rw [hUd]; norm_num
  have hp2 := mulX_step hU hX h2 h2b hQ2 ep2
  have hp2b : ε * (0.7218 * U) + U * (ε * (0.7215 + 0.7218 * U)) + H ≤ U / 2 ^ 11 := by
    rw [hUd]; norm_num; nlinarith only [hε1, hHε, hε0]
  have h1 := add_step hU (hp2.trans hp2b) hQ1 ea1
  have h1b : U / 2 ^ 11 + U * (1.4429 + U / 2 ^ 11) + H ≤ 1.4435 * U := by
    rw [hUd]; norm_num
  have hy := mulX_step hU hX h1 h1b hQ1 ey
  -- the coefficients and the series
  set P := X * (s1 + X * (s2 + X * (s3 + X * s4))) with hP
  have hPc : |P - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4)| ≤ ε * (1 / 2 ^ 53 + 1 / 2 ^ 66) := by
    have e : P - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4) =
        X * ((s1 - lm) + X * ((s2 + lm / 2) + X * ((s3 - lm / 3) + X * (s4 + lm / 4)))) := by
      rw [hP]; ring
    rw [e]
    have hc4 : |X * (s4 + lm / 4)| ≤ ε * (1 / 2 ^ 55) := pm hX e4
    have hc3 : |(s3 - lm / 3) + X * (s4 + lm / 4)| ≤ 1 / 2 ^ 54 :=
      (abs_add_le _ _).trans (by nlinarith only [e3, hc4, hε1])
    have hc3' : |X * ((s3 - lm / 3) + X * (s4 + lm / 4))| ≤ ε * (1 / 2 ^ 54) := pm hX hc3
    have hc2 : |(s2 + lm / 2) + X * ((s3 - lm / 3) + X * (s4 + lm / 4))| ≤ 1 / 2 ^ 53 :=
      (abs_add_le _ _).trans (by nlinarith only [e2, hc3', hε1])
    have hc2' := pm hX hc2
    have hc1 : |(s1 - lm) + X * ((s2 + lm / 2) + X * ((s3 - lm / 3) + X * (s4 + lm / 4)))| ≤
        1 / 2 ^ 53 + 1 / 2 ^ 66 :=
      (abs_add_le _ _).trans (by nlinarith only [e1, hc2', hε1])
    exact pm hX hc1
  have hεl : |X| < 1 := by linarith only [hX, hε1]
  have hT := log_one_add_taylor4 hεl
  have hT' : |log2p1R (F32.val x) - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4)| ≤
      ε * (1.4429 / 2 ^ 52) := by
    have e : log2p1R (F32.val x) - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4) =
        lm * (Real.log (1 + X) - (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4)) := by
      rw [log2p1R, ← hXv, Real.logb, hlm]; ring
    rw [e, abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < lm)]
    have h5 : |X| ^ 5 / (1 - |X|) ≤ ε * (1.00013 / 2 ^ 52) := by
      rw [div_le_iff₀ (by linarith only [hεl])]
      have hXe : |X| = ε := by rw [hXv]
      rw [hXe]
      have h4' : ε ^ 4 ≤ 1 / 2 ^ 52 := by
        calc ε ^ 4 ≤ (1 / 2 ^ 13) ^ 4 := pow_le_pow_left₀ hε0.le hε1 4
          _ = 1 / 2 ^ 52 := by norm_num
      have : ε ^ 5 = ε * ε ^ 4 := by ring
      rw [this]
      have h6 : ε * ε ^ 4 ≤ ε * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left h4' hε0.le
      nlinarith only [h6, hε1, hε0]
    have := mul_le_mul hl2 (hT.trans h5) (abs_nonneg _) (by norm_num)
    nlinarith only [this, hε0]
  -- `|log2 (1 + x)| ≥ 1.4424·ε`
  have hLb : 1.4424 * ε ≤ |log2p1R (F32.val x)| := by
    have hlo := abs_log_one_add_ge (x := F32.val x) (by
      have := neg_abs_le (F32.val x); linarith only [this, hε1, hεd])
    rw [← hεd] at hlo
    have e : log2p1R (F32.val x) = Real.log (1 + F32.val x) * lm := by
      rw [log2p1R, Real.logb, hlm]; ring
    rw [e, abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < lm)]
    have h2 : ε * (1 - 1 / 2 ^ 13) ≤ ε / (1 + ε) := by
      rw [le_div_iff₀ (by linarith only [hε0])]; nlinarith only [hε1, hε0]
    nlinarith only [hlo, h2, hl1, abs_nonneg (Real.log (1 + F32.val x)), hε0]
  -- the sum
  have e : val (mul64M m (extM m x) (add64M m (f64w lpW.t1) (mul64M m (extM m x)
      (add64M m (f64w lpW.t2) (mul64M m (extM m x) (add64M m (f64w lpW.s3)
        (mul64M m (extM m x) (f64w lpW.s4)))))))) - log2p1R (F32.val x) =
      (val (mul64M m (extM m x) (add64M m (f64w lpW.t1) (mul64M m (extM m x)
        (add64M m (f64w lpW.t2) (mul64M m (extM m x) (add64M m (f64w lpW.s3)
          (mul64M m (extM m x) (f64w lpW.s4)))))))) - P) +
      (P - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4)) -
      (log2p1R (F32.val x) - lm * (X - X ^ 2 / 2 + X ^ 3 / 3 - X ^ 4 / 4)) := by ring
  have hlp : lpW.s1 = lpW.t1 ∧ lpW.s2 = lpW.t2 := ⟨rfl, rfl⟩
  rw [hlp.1, hlp.2, e]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  have hyb : ε * (1.4435 * U) + U * (ε * (1.4429 + 1.4435 * U)) + H ≤ ε * (2.8866 / 2 ^ 52) := by
    rw [hUd]; norm_num; nlinarith only [hHε, hε0]
  rw [hUd] at hy hyb
  linarith only [hy, hyb, hPc, hT', hLb, hε0]

end Mathri.Log2p1
