/-
The argument of `asinhf_p2` on `2^-12 ≤ a ≤ 2^12`: `u = RN(a·Q + a)`, `Q = RN(a/RN(1 + S))`,
`S = RN(√RN(a² + 1))`, against `U = a + a²/(1 + √(1 + a²)) = a + √(1 + a²) - 1`, so that
`log(1 + U) = arsinh a`.

With `v = 2^-24 + 2^-50`, `S`, `1 + S`, `Q` are within `1.6v`, `2.7v`, `3.9v` (relatively), `u` within
`v·(U + 4q)`, `q = a²/(1 + √(1 + a²)) ≤ U²/(1 + 2U)`, and `log(1 + u)` within `1.9·2^-24·arsinh a`
of `arsinh a` (`asinh_budget`, through `Mathri.Asinh.log_step32` and `Mathri.Asinh.frac_le_log`).
-/
module

public import Mathri.Asinh.F32.P2.Fn
import Mathri.F32.EFT
public import Mathri.Asinh.F32.P2.Ops
import Mathri.Asinh.F32.P2.Arg

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The budget: `δ·(1 + 2δ)·U/(1 + U) ≤ 1.9·2^-24·log(1 + U)` for `δ = v·(1 + 4U/(1 + 2U))`. -/
theorem asinh_budget {U : ℝ} (hU : 0 < U) (hU2 : U ≤ 2 ^ 14) :
    vr * (1 + 4 * U / (1 + 2 * U)) * (1 + 2 * (vr * (1 + 4 * U / (1 + 2 * U)))) * (U / (1 + U)) ≤
      19 / 10 * (1 / 2 ^ 24) * Real.log (1 + U) := by
  have hρ0 : 0 ≤ 4 * U / (1 + 2 * U) := div_nonneg (by linarith only [hU]) (by linarith only [hU])
  have hρ : 4 * U / (1 + 2 * U) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hU])]; linarith only [hU]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have h2δ : 1 + 2 * (vr * (1 + 4 * U / (1 + 2 * U))) ≤ 1 + 1 / 2 ^ 20 := by
    have := mul_le_mul hvr (by linarith only [hρ] : 1 + 4 * U / (1 + 2 * U) ≤ 3)
      (by linarith only [hρ0]) (by norm_num)
    linarith only [this]
  have hG := frac_le_log hU.le
  have hL0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU])
  have e : (1 + 4 * U / (1 + 2 * U)) * ((2 + U) / (2 + 2 * U)) =
      (1 + 6 * U) * (2 + U) / ((1 + 2 * U) * (2 + 2 * U)) := by
    field_simp; ring
  have hpoly : (1 + 6 * U) * (2 + U) / ((1 + 2 * U) * (2 + 2 * U)) ≤
      19 / 10 / ((1 + 1 / 2 ^ 20) * (1 + 1 / 2 ^ 26)) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith only [hU]) (by linarith only [hU])) (by norm_num)]
    nlinarith only [sq_nonneg (U - 1 / 2), hU, hU2]
  have hvu : vr = 1 / 2 ^ 24 * (1 + 1 / 2 ^ 26) := by rw [vr_eq]; norm_num
  have hA : 0 ≤ vr * (1 + 4 * U / (1 + 2 * U)) := mul_nonneg hvr0 (by linarith only [hρ0])
  calc vr * (1 + 4 * U / (1 + 2 * U)) * (1 + 2 * (vr * (1 + 4 * U / (1 + 2 * U)))) * (U / (1 + U))
      ≤ vr * (1 + 4 * U / (1 + 2 * U)) * (1 + 1 / 2 ^ 20) *
          ((2 + U) / (2 + 2 * U) * Real.log (1 + U)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2δ hA) hG
          (div_nonneg hU.le (by linarith only [hU])) (mul_nonneg hA (by norm_num))
    _ = vr * (1 + 1 / 2 ^ 20) * ((1 + 6 * U) * (2 + U) / ((1 + 2 * U) * (2 + 2 * U))) *
          Real.log (1 + U) := by rw [← e]; ring
    _ ≤ vr * (1 + 1 / 2 ^ 20) * (19 / 10 / ((1 + 1 / 2 ^ 20) * (1 + 1 / 2 ^ 26))) *
          Real.log (1 + U) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hvr0 (by norm_num))) hL0
    _ = 19 / 10 * (1 / 2 ^ 24) * Real.log (1 + U) := by rw [hvu]; field_simp

set_option maxHeartbeats 1000000 in
/-- **The argument of `asinhf`** on `2^-12 ≤ a ≤ 2^12`. -/
theorem a2_asinh_arg {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a)
    (ha2 : val a ≤ 2 ^ 12) :
    Fin32 (a2AsU a) ∧ 1 / 2 ^ 13 ≤ val (a2AsU a) ∧ val (a2AsU a) ≤ 2 ^ 23 ∧
      |Real.log (1 + val (a2AsU a)) - Real.arsinh (val a)| ≤
        19 / 10 * (1 / 2 ^ 24) * Real.arsinh (val a) := by
  obtain ⟨fo, vo⟩ := one32
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  -- `t2 = RN(a² + 1)`
  have hAA : A * A ≤ 2 ^ 24 := by nlinarith only [ha2, hA0]
  have hAA0 : 0 ≤ A * A := mul_self_nonneg A
  have ft2 : Fin32 (ExecFloat.Binary.fma a a (d32 wOne32)) := fma_fin fa fa fo (by
    rw [vo, abs_of_nonneg (by linarith only [hAA0])]; linarith only [hAA, T])
  have et2 : |val (ExecFloat.Binary.fma a a (d32 wOne32)) - (A * A + 1)| ≤ 1 * vr * (A * A + 1) := by
    have h := rel32' (z := A * A + 1) (by linarith only [hAA0])
    rw [abs_of_pos (a := A * A + 1) (by linarith only [hAA0])] at h
    rw [fma_val ft2, vo, one_mul]; exact h
  set t2 := ExecFloat.Binary.fma a a (d32 wOne32)
  -- `S = RN(√t2)`
  have hS1 : 1 ≤ √(A * A + 1) := Real.one_le_sqrt.2 (by linarith only [hAA0])
  have hSS : √(A * A + 1) * √(A * A + 1) = A * A + 1 := Real.mul_self_sqrt (by linarith only [hAA0])
  set Ss := √(A * A + 1) with hSsd
  obtain ⟨ht2a, -⟩ := rel_bounds32 (by linarith only [hAA0]) hvr0 hvr (by norm_num) et2
  have ht20 : 0 ≤ val t2 := by linarith only [ht2a, hAA0]
  have es1 := sqrt_step32 (k' := 1 / 2 + 1 / 2 ^ 16) (by linarith only [hAA0]) hvr0 hvr
    (by norm_num) (by norm_num) (by norm_num) et2
  obtain ⟨hs1a, -⟩ := rel_bounds32 (by linarith only [hS1]) hvr0 hvr (by norm_num) es1
  have fS : Fin32 (ExecFloat.Binary.sqrt t2) := sqrt_fin ft2 ht20
  have eS : |val (ExecFloat.Binary.sqrt t2) - Ss| ≤ 16 / 10 * vr * Ss := by
    rw [sqrt_val ft2 ht20]
    refine rn_step32 (by linarith only [hS1]) hvr0 hvr (by norm_num) (by norm_num) es1 ?_
    exact rel32 (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hs1a, hS1])
  set S := ExecFloat.Binary.sqrt t2
  obtain ⟨hSa, hSb⟩ := rel_bounds32 (by linarith only [hS1]) hvr0 hvr (by norm_num) eS
  have hSs2 : Ss ≤ 2 ^ 13 := by
    rw [hSsd, Real.sqrt_le_left (by norm_num)]; linarith only [hAA]
  -- `D = RN(1 + S)`
  have fD : Fin32 (d32 wOne32 + S) := add_fin fo fS (by
    rw [vo, abs_of_nonneg (by linarith only [hSa, hS1])]; linarith only [hSb, hSs2, T])
  have eD : |val (d32 wOne32 + S) - (1 + Ss)| ≤ 27 / 10 * vr * (1 + Ss) := by
    rw [add_val fD, vo]
    refine rn_step32 (k := 16 / 10) (by linarith only [hS1]) hvr0 hvr (by norm_num) (by norm_num)
      ?_ (rel32 ?_)
    · rw [show 1 + val S - (1 + Ss) = val S - Ss by ring]
      have := mul_le_mul_of_nonneg_left (by linarith only : Ss ≤ 1 + Ss)
        (mul_nonneg (by norm_num) hvr0 : (0 : ℝ) ≤ 16 / 10 * vr)
      linarith only [eS, this]
    · rw [abs_of_nonneg (by linarith only [hSa, hS1])]; linarith only [hSa, hS1]
  set D := d32 wOne32 + S
  obtain ⟨hDa, hDb⟩ := rel_bounds32 (by linarith only [hS1]) hvr0 hvr (by norm_num) eD
  -- `Q = RN(a/D)`
  have hD0 : 0 < val D := by linarith only [hDa, hS1]
  have fQ : Fin32 (a / D) := div_fin32 fa (fD) hD0.ne' (by
    rw [abs_div, abs_of_pos hA0, abs_of_pos hD0, div_le_iff₀ hD0]
    have : A ≤ 2 ^ (127 : ℤ) * (1 / 2) := le_trans ha2 (by norm_num)
    have h2 : 2 ^ (127 : ℤ) * (1 / 2) ≤ 2 ^ (127 : ℤ) * val D :=
      mul_le_mul_of_nonneg_left (by linarith only [hDa, hS1]) (by positivity)
    linarith only [this, h2])
  have eQ0 := div_step32 (p := A) (P := A) (k1 := 0) (k2 := 27 / 10) (k' := 28 / 10) hA0.le
    (by linarith only [hS1] : (0 : ℝ) < 1 + Ss) hvr0 hvr le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp) eD
  have hQs0 : 0 < A / (1 + Ss) := div_pos hA0 (by linarith only [hS1])
  obtain ⟨hq0a, -⟩ := rel_bounds32 hQs0.le hvr0 hvr (by norm_num) eQ0
  have eQ : |val (a / D) - A / (1 + Ss)| ≤ 39 / 10 * vr * (A / (1 + Ss)) := by
    rw [div_val32 fD fQ]
    refine rn_step32 hQs0.le hvr0 hvr (by norm_num) (by norm_num) eQ0 (rel32 ?_)
    have h1 : A / (1 + Ss) ≥ 1 / 2 ^ 12 / (1 + 2 ^ 13) := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith only [hS1])]
      nlinarith only [ha1, hSs2, hA0]
    rw [abs_of_pos (by linarith only [hq0a, hQs0])]
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / (1 + 2 ^ 13) / 2 := by norm_num
    linarith only [hq0a, h1, this]
  set Q := a / D
  -- `uu = RN(a·Q + a)`
  set q := A * (A / (1 + Ss)) with hqd
  set U := A + q with hUd
  have hq0 : 0 ≤ q := mul_nonneg hA0.le hQs0.le
  have hqS : q = Ss - 1 := by
    rw [hqd, mul_div_assoc', div_eq_iff (by linarith only [hS1])]
    linear_combination (-1 : ℝ) * hSS
  have hAQ : |A * val Q + A - U| ≤ 39 / 10 * vr * q := by
    rw [hUd, show A * val Q + A - (A + q) = A * (val Q - A / (1 + Ss)) by rw [hqd]; ring,
      abs_mul, abs_of_pos hA0]
    have := mul_le_mul_of_nonneg_left eQ hA0.le
    rw [hqd]; linarith only [this]
  have hU2 : U ≤ 2 ^ 14 := by rw [hUd, hqS]; linarith only [ha2, hSs2]
  have hUA : A ≤ U := by rw [hUd]; linarith only [hq0]
  have hqv : |A * val Q + A| ≤ 2 ^ 15 := by
    have := abs_sub_abs_le_abs_sub (A * val Q + A) U
    have h2 : 39 / 10 * vr * q ≤ q := by
      have := mul_le_mul_of_nonneg_right
        (by linarith only [hvr] : 39 / 10 * vr ≤ 1) hq0
      linarith only [this]
    rw [abs_of_pos (by linarith only [hA0, hq0, hUd] : 0 < U)] at this
    linarith only [this, hAQ, h2, hU2, hUd, hq0, hUA, hA0]
  have fu : Fin32 (a2AsU a) := fma_fin fa (fQ) fa (by linarith only [hqv, T])
  have vu : val (a2AsU a) = Model.roundAt fmt (A * val Q + A) := by
    unfold a2AsU; rw [fma_val fu]
  have hAQ0 : 1 / 2 ^ 13 ≤ A * val Q + A := by
    obtain ⟨hQa, -⟩ := rel_bounds32 hQs0.le hvr0 hvr (by norm_num) eQ
    have : 0 ≤ A * val Q := mul_nonneg hA0.le (by linarith only [hQa, hQs0])
    linarith only [this, ha1]
  have eu : |val (a2AsU a) - U| ≤ vr * (U + 4 * q) := by
    have h1 : |val (a2AsU a) - (A * val Q + A)| ≤ vr * |A * val Q + A| := by
      rw [vu]; exact rel32 (by rw [abs_of_pos (by linarith only [hAQ0])]; linarith only [hAQ0])
    have h2 : |A * val Q + A| ≤ U + 39 / 10 * vr * q := by
      have := abs_sub_abs_le_abs_sub (A * val Q + A) U
      rw [abs_of_pos (by linarith only [hA0, hq0, hUd] : 0 < U)] at this
      linarith only [this, hAQ]
    have h3 := mul_le_mul_of_nonneg_left h2 hvr0
    have h4 : vr * (39 / 10 * vr * q) ≤ 1 / 10 * vr * q := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hvr] : 39 / 10 * vr ≤ 1 / 10)
        (mul_nonneg hvr0 hq0)
      linarith only [this]
    have := abs_sub_le (val (a2AsU a)) (A * val Q + A) U
    linarith only [this, h1, h3, h4, hAQ]
  -- `q ≤ U²/(1 + 2U)`
  have hU0 : 0 < U := by linarith only [hA0, hq0, hUd]
  have hqU : q ≤ U * (U / (1 + 2 * U)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith only [hU0])]
    have : U * U - q * (1 + 2 * U) = Ss - 1 := by
      rw [hUd, hqS]; linear_combination (-1 : ℝ) * hSS
    linarith only [this, hS1]
  have eu2 : |val (a2AsU a) - U| ≤ vr * (1 + 4 * U / (1 + 2 * U)) * U := by
    have := mul_le_mul_of_nonneg_left hqU (by linarith only [hvr0] : (0 : ℝ) ≤ 4 * vr)
    have e : vr * (1 + 4 * U / (1 + 2 * U)) * U = vr * U + 4 * vr * (U * (U / (1 + 2 * U))) := by
      field_simp
    linarith only [eu, this, e]
  -- `log`
  have hρ : 4 * U / (1 + 2 * U) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hU0])]; linarith only [hU0]
  have hρ0 : 0 ≤ 4 * U / (1 + 2 * U) := div_nonneg (by linarith only [hU0]) (by linarith only [hU0])
  have hδ : vr * (1 + 4 * U / (1 + 2 * U)) ≤ 1 / 4 := by
    have := mul_le_mul hvr (by linarith only [hρ] : 1 + 4 * U / (1 + 2 * U) ≤ 3)
      (by linarith only [hρ0]) (by norm_num)
    linarith only [this]
  have hlog := log_step32 hU0 (mul_nonneg hvr0 (by linarith only [hρ0])) hδ eu2
  have hB := asinh_budget hU0 hU2
  have hars : Real.arsinh A = Real.log (1 + U) := by
    rw [Real.arsinh, hUd, hqS, hSsd, show 1 + A ^ 2 = A * A + 1 by ring]; ring_nf
  rw [hars]
  obtain ⟨hua, hub⟩ := abs_le.1 eu2
  have hδU : vr * (1 + 4 * U / (1 + 2 * U)) * U ≤ 1 / 4 * U :=
    mul_le_mul_of_nonneg_right hδ hU0.le
  refine ⟨fu, ?_, ?_, hlog.trans hB⟩
  · have : 1 / 2 ^ 12 * (3 / 4) ≤ U * (3 / 4) := by linarith only [hUA, ha1]
    linarith only [hua, hδU, this]
  · linarith only [hub, hδU, hU2]

/-- **The large arm**: `log(2a)` within `2^-26` of `arsinh a ≥ 9` for `a ≥ 2^12`. -/
theorem a2_asinh_big_real {A : ℝ} (hA : 2 ^ 12 ≤ A) :
    |Real.log (2 * A) - Real.arsinh A| ≤ 1 / 32 * (1 / 2 ^ 24) * Real.arsinh A ∧
      0 ≤ Real.arsinh A := by
  have hA0 : 0 < A := by linarith only [hA]
  have h1 : 0 ≤ 1 + A ^ 2 := by positivity
  have hss := Real.sq_sqrt h1
  have hs : A ≤ √(1 + A ^ 2) := Real.le_sqrt_of_sq_le (by linarith only)
  set s := √(1 + A ^ 2)
  have hy : 0 < 2 * A := by linarith only [hA0]
  have hd : (s - A) * (s + A) = 1 := by nlinarith only [hss]
  -- `log y - log(2A) ≤ y/(2A) - 1 = (s - A)/(2A) ≤ 1/(4A²)`
  have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hs, hA0] : 0 < A + s) hy)
  rw [Real.log_div (by linarith only [hs, hA0]) hy.ne'] at hle
  have hge : Real.log (2 * A) ≤ Real.log (A + s) := Real.log_le_log hy (by linarith only [hs])
  have hsa : s - A ≤ 1 / (2 * A) := by
    rw [le_div_iff₀ hy]; nlinarith only [hd, hs, hA0]
  have e : (A + s) / (2 * A) - 1 = (s - A) / (2 * A) := by field_simp; ring
  have h2 : (s - A) / (2 * A) ≤ 1 / 2 ^ 26 := by
    rw [div_le_iff₀ hy]
    have : 1 / (2 * A) ≤ 1 / 2 ^ 13 := by
      rw [div_le_div_iff₀ hy (by norm_num)]; linarith only [hA]
    have h3 : 1 / 2 ^ 26 * (2 * A) ≥ 1 / 2 ^ 26 * 2 ^ 13 := by linarith only [hA]
    linarith only [hsa, this, h3]
  have hl2 := Real.log_two_gt_d9
  have hF : 9 ≤ Real.log (2 * A) := by
    have : Real.log (2 ^ 13) ≤ Real.log (2 * A) := Real.log_le_log (by norm_num) (by linarith only [hA])
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, hl2]
  have har : Real.arsinh A = Real.log (A + s) := rfl
  rw [har]
  refine ⟨?_, by linarith only [hF, hge]⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hge])]
  linarith only [hle, e, h2, hF, hge]

end Mathri.Asinh
