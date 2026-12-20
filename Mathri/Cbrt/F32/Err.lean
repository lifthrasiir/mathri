/-
The error of `cbrtf`'s kernel in any rounding mode: `y = cbY m wd` is within `2^-49·|∛x|` of
`∛x`, with the sign of `x` (`ker_err`).

* `t_err`: `t = M·R[j] - 1` within `2^-51` of the real one, `|t| ≤ 300/65536`;
* `core_err`: `G·Q(t)` within `3·2^-51` of `∛(2^i·M)`, through cubes: `(G·Q)³ - 2^i·M` is
  `G³·(Q³ - M·r) + M·(G³·r - 2^i)`, both small by the tables and the polynomial;
* `ker_err`: the scale `±2^(q - 150)` and the last product.
-/
module

public import Mathri.Cbrt.F32.Poly
public import Mathri.Cbrt.F32.Dec
public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `|M·r - 1| ≤ τ` on the whole interval of `j`. -/
private theorem mr_near {r M : ℝ} {j : ℕ} (h : CbR r j) (h1 : 1 + (j : ℝ) / 128 ≤ M)
    (h2 : M ≤ 1 + ((j : ℝ) + 1) / 128) : |M * r - 1| ≤ 299 / 65536 := by
  have r0 : 0 < r := by linarith only [h.r1]
  obtain ⟨l1, l2⟩ := abs_le.1 h.rlo
  obtain ⟨u1, u2⟩ := abs_le.1 h.rhi
  have a1 : (1 + (j : ℝ) / 128) * r ≤ M * r := mul_le_mul_of_nonneg_right h1 r0.le
  have a2 : M * r ≤ (1 + ((j : ℝ) + 1) / 128) * r := mul_le_mul_of_nonneg_right h2 r0.le
  rw [abs_le]; constructor <;> linarith only [l1, u2, a1, a2]

/-- **`t = M·R[j] - 1`** in the mode `m`. -/
theorem t_err (m : Mode) {sg r : Binary64} (fs : Fin64 sg) (fr : Fin64 r) {j : ℕ}
    (hR : CbR (val r) j) (h1 : 1 + (j : ℝ) / 128 ≤ val sg) (h2 : val sg ≤ 1 + ((j : ℝ) + 1) / 128) :
    Fin64 (sub64M m (mul64M m sg r) (f64w wOne64)) ∧
    |val (sub64M m (mul64M m sg r) (f64w wOne64)) - (val sg * val r - 1)| ≤ 1 / 2 ^ 51 ∧
    |val (sub64M m (mul64M m sg r) (f64w wOne64))| ≤ 300 / 65536 := by
  have hn := mr_near hR h1 h2
  have hj : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M0 : 0 < val sg := by linarith only [h1, hj]
  have r0 : 0 < val r := by linarith only [hR.r1]
  have u0 : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h0 : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have es : |val sg - val sg| ≤ 0 := by rw [sub_self, abs_zero]
  have er : |val r - val r| ≤ 0 := by rw [sub_self, abs_zero]
  have hMr := (abs_le.1 hn).2
  obtain ⟨fp, ep⟩ := mulE m fs fr es er le_rfl le_rfl (by
    rw [abs_of_pos M0, abs_of_pos r0]; nlinarith only [hMr])
  simp only [add_zero, mul_zero, abs_of_pos M0, abs_of_pos r0, u0] at ep
  replace ep : |val (mul64M m sg r) - val sg * val r| ≤ 1005 / 1000 / 2 ^ 52 := by
    linarith only [ep, hMr, h0]
  obtain ⟨fo, vo⟩ := wOne64_spec
  set p := mul64M m sg r
  have hp1 : |val p - val (f64w wOne64)| ≤ 1 := by
    rw [vo]
    calc |val p - 1| ≤ |val p - val sg * val r| + |val sg * val r - 1| := abs_sub_le _ _ _
      _ ≤ 1 := by linarith only [ep, hn]
  obtain ⟨ft, et⟩ := subM_err m fp fo (hp1.trans (by norm_num))
  rw [vo, u0] at et
  refine ⟨ft, ?_, ?_⟩
  · have hp2 : |val p - 1| ≤ 1005 / 1000 / 2 ^ 52 + 299 / 65536 :=
      (abs_sub_le _ (val sg * val r) _).trans (by linarith only [ep, hn])
    have e3 : 1 / 2 ^ 52 * |val p - 1| ≤ 1 / 2 ^ 52 * (1005 / 1000 / 2 ^ 52 + 299 / 65536) :=
      mul_le_mul_of_nonneg_left hp2 (by norm_num)
    calc _ ≤ |val (sub64M m p (f64w wOne64)) - (val p - 1)| + |val p - 1 - (val sg * val r - 1)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by
          rw [show val p - 1 - (val sg * val r - 1) = val p - val sg * val r by ring]
          linarith only [et, e3, ep, h0]
  · have hp2 : |val p - 1| ≤ 1005 / 1000 / 2 ^ 52 + 299 / 65536 :=
      (abs_sub_le _ (val sg * val r) _).trans (by linarith only [ep, hn])
    have e3 : 1 / 2 ^ 52 * |val p - 1| ≤ 1 / 2 ^ 52 * (1005 / 1000 / 2 ^ 52 + 299 / 65536) :=
      mul_le_mul_of_nonneg_left hp2 (by norm_num)
    have := abs_sub_abs_le_abs_sub (val (sub64M m p (f64w wOne64))) (val p - 1)
    linarith only [this, et, e3, hp2, h0]

/-- The polynomial near `1`, within `2^-50` of its real value. -/
private theorem q_bounds {Q P : ℝ} (hQ : |Q - P| ≤ 1 / 2 ^ 50) (hP : |P - 1| ≤ 1 / 256) :
    99 / 100 ≤ Q ∧ Q ≤ 10041 / 10000 ∧ 99 / 100 ≤ P ∧ P ≤ 10041 / 10000 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hQ
  obtain ⟨b1, b2⟩ := abs_le.1 hP
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [a1, a2, b1, b2]

/-- `|Q³ - P³| ≤ 3.03·|Q - P|` near `1`. -/
private theorem cube_close {Q P : ℝ} (hQ : |Q - P| ≤ 1 / 2 ^ 50) (hP : |P - 1| ≤ 1 / 256) :
    |Q ^ 3 - P ^ 3| ≤ 303 / 100 / 2 ^ 50 := by
  obtain ⟨q1, q2, p1, p2⟩ := q_bounds hQ hP
  have q0 : 0 ≤ Q := by linarith only [q1]
  have p0 : 0 ≤ P := by linarith only [p1]
  have c : (0 : ℝ) ≤ 10041 / 10000 := by norm_num
  have hQQ := mul_le_mul q2 q2 q0 c
  have hQP := mul_le_mul q2 p2 p0 c
  have hPP := mul_le_mul p2 p2 p0 c
  have hS0 : 0 ≤ Q * Q + Q * P + P * P := by positivity
  have hS : Q * Q + Q * P + P * P ≤ 303 / 100 := by linarith only [hQQ, hQP, hPP]
  rw [show Q ^ 3 - P ^ 3 = (Q - P) * (Q * Q + Q * P + P * P) by ring, abs_mul, abs_of_nonneg hS0]
  calc |Q - P| * (Q * Q + Q * P + P * P) ≤ 1 / 2 ^ 50 * (303 / 100) :=
        mul_le_mul hQ hS hS0 (by norm_num)
    _ = 303 / 100 / 2 ^ 50 := by ring

/-- The cube of `G·Q` against `2^i·M`. -/
private theorem cube_rel {G Q M r c : ℝ} (hG0 : 0 ≤ G) (hM0 : 0 ≤ M) (hc : 0 ≤ c)
    (hMr : 1 - 299 / 65536 ≤ M * r) (hQ : |Q ^ 3 - M * r| ≤ 366 / 100 / 2 ^ 50)
    (gu : G ^ 3 * r ≤ c * (1 + 1 / 2 ^ 53) ^ 3) (gl : c * (1 - 1 / 2 ^ 53) ^ 3 ≤ G ^ 3 * r) :
    |(G * Q) ^ 3 - c * M| ≤ 41 / 10 / 2 ^ 50 * (c * M) := by
  have k1 : (1 + 1 / 2 ^ 53 : ℝ) ^ 3 ≤ 1 + 301 / 100 / 2 ^ 53 := by norm_num
  have k2 : 1 - 3 / 2 ^ 53 ≤ (1 - 1 / 2 ^ 53 : ℝ) ^ 3 := by norm_num
  have gu' : G ^ 3 * r ≤ c * (1 + 301 / 100 / 2 ^ 53) := gu.trans (mul_le_mul_of_nonneg_left k1 hc)
  have gl' : c * (1 - 3 / 2 ^ 53) ≤ G ^ 3 * r := (mul_le_mul_of_nonneg_left k2 hc).trans gl
  have hG3 : 0 ≤ G ^ 3 := by positivity
  -- `G³·(1 - τ) ≤ G³·M·r ≤ c·(1 + 3.01u)·M`
  have hX : G ^ 3 * (1 - 299 / 65536) ≤ c * M * (1 + 301 / 100 / 2 ^ 53) := by
    calc G ^ 3 * (1 - 299 / 65536) ≤ G ^ 3 * (M * r) := mul_le_mul_of_nonneg_left hMr hG3
      _ = (G ^ 3 * r) * M := by ring
      _ ≤ (c * (1 + 301 / 100 / 2 ^ 53)) * M := mul_le_mul_of_nonneg_right gu' hM0
      _ = c * M * (1 + 301 / 100 / 2 ^ 53) := by ring
  have e1 : (G * Q) ^ 3 - c * M = G ^ 3 * (Q ^ 3 - M * r) + M * (G ^ 3 * r - c) := by ring
  have h1 : |G ^ 3 * (Q ^ 3 - M * r)| ≤ G ^ 3 * (366 / 100 / 2 ^ 50) := by
    rw [abs_mul, abs_of_nonneg hG3]; exact mul_le_mul_of_nonneg_left hQ hG3
  have h2 : |M * (G ^ 3 * r - c)| ≤ M * (c * (301 / 100 / 2 ^ 53)) := by
    rw [abs_mul, abs_of_nonneg hM0]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [abs_le]; constructor <;> nlinarith only [gu', gl', hc]
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have hcM : 0 ≤ c * M := mul_nonneg hc hM0
  nlinarith only [h1, h2, hX, hcM]

/-- **`G·Q(t)` near `∛(2^i·M)`.** -/
theorem core_err (m : Mode) {sg r gb : Binary64} (fs : Fin64 sg) (fr : Fin64 r)
    {i j : ℕ} (hR : CbR (val r) j) (hG : CbG (val r) (val gb) i)
    (h1 : 1 + (j : ℝ) / 128 ≤ val sg) (h2 : val sg ≤ 1 + ((j : ℝ) + 1) / 128) :
    Fin64 (cbPolyM m (sub64M m (mul64M m sg r) (f64w wOne64))) ∧
    99 / 100 ≤ val (cbPolyM m (sub64M m (mul64M m sg r) (f64w wOne64))) ∧
    val (cbPolyM m (sub64M m (mul64M m sg r) (f64w wOne64))) ≤ 2 ∧
    |val gb * val (cbPolyM m (sub64M m (mul64M m sg r) (f64w wOne64))) - cbrt (2 ^ i * val sg)| ≤
      3 / 2 ^ 51 * cbrt (2 ^ i * val sg) := by
  obtain ⟨ft, et, tb⟩ := t_err m fs fr hR h1 h2
  set t := sub64M m (mul64M m sg r) (f64w wOne64)
  obtain ⟨fQ, eQ⟩ := polyM_err m ft tb
  obtain ⟨tb1, tb2⟩ := abs_le.1 tb
  have hc := Data.poly_cube tb1 tb2
  have hn := Data.poly_near tb1 tb2
  set Q := val (cbPolyM m t)
  obtain ⟨q1, q2, -, -⟩ := q_bounds eQ hn
  refine ⟨fQ, q1, by linarith only [q2], ?_⟩
  -- `Q³` near `M·r`
  have hMr := mr_near hR h1 h2
  have hQ3 : |Q ^ 3 - val sg * val r| ≤ 366 / 100 / 2 ^ 50 := by
    have e1 := cube_close eQ hn
    have e2 : |(1 + val t) - val sg * val r| ≤ 1 / 2 ^ 51 := by
      rw [show (1 + val t) - val sg * val r = val t - (val sg * val r - 1) by ring]; exact et
    calc |Q ^ 3 - val sg * val r| ≤ |Q ^ 3 - Data.poly (val t) ^ 3| +
          |Data.poly (val t) ^ 3 - (1 + val t)| + |(1 + val t) - val sg * val r| := by
          refine (abs_sub_le _ (Data.poly (val t) ^ 3) _).trans ?_
          have := abs_sub_le (Data.poly (val t) ^ 3) (1 + val t) (val sg * val r)
          linarith only [this]
      _ ≤ _ := by linarith only [e1, e2, hc]
  have hj : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M0 : 0 < val sg := by linarith only [h1, hj]
  have c0 : (0 : ℝ) < 2 ^ i := by positivity
  have hcube := cube_rel hG.g0.le M0.le c0.le (by linarith only [(abs_le.1 hMr).1]) hQ3 hG.gu hG.gl
  -- from cubes to values
  set A := val gb * Q
  set B := cbrt (2 ^ i * val sg)
  have hB3 : B ^ 3 = 2 ^ i * val sg := cbrt_pow3 _
  rw [← hB3] at hcube
  have hB0 : 0 < B := cbrt_pos (mul_pos c0 M0)
  have hA0 : 0 < A := mul_pos hG.g0 (by linarith only [q1])
  have hB3p : 0 < B ^ 3 := by positivity
  have hAB : 99 / 100 * B ≤ A := by
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hp := pow_lt_pow_left₀ hlt hA0.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [mul_pow] at hp
    have hl := (abs_le.1 hcube).1
    nlinarith only [hl, hB3p, hp]
  have hcpos : (0 : ℝ) < 297 / 100 * B ^ 2 := by positivity
  have hcle : 297 / 100 * B ^ 2 ≤ A ^ 2 + A * B + B ^ 2 := by
    have h1 := mul_le_mul hAB hAB (by positivity) hA0.le
    have h2 := mul_le_mul_of_nonneg_right hAB hB0.le
    nlinarith only [h1, h2]
  refine (abs_sub_le_of_cubes hcpos hcle).trans ?_
  rw [div_le_iff₀ hcpos]
  nlinarith only [hcube, hB3p, hB0]

end Mathri.Cbrt.F32
