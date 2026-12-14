/-
The core of the binary32 `asinf_p0` and `acosf_p0` (`Mathri.Atan.sfCore`) in binary64:

* `sfPoly_err`: Estrin's scheme is within `0.57·2^-53` of `P(w)` on `[0, 1/4]`;
* `sf_t`: `t = fma(RN(u·w), P̃(w), u)` is within `2^-52·u` (and `2^-198`) of `u + u·w·P(w)`;
* `sfA_core`: below `1/2`, `u = a` and `w = RN(a²)`: `a + a·w·P(w)` within `(102/100)·2^-30·a` of
  `arcsin a`;
* `sfB_core`: from `1/2` up, `w` exact and `u = RN(√w)`: `u + u·w·P(w)` within
  `(102/100)·2^-30·√w` of `arcsin √w`, since `√w·w·P(w)` is the polynomial's `z³·P(z²)` at
  `z = √w`.
-/
module

public import Mathri.Atan.F32.P0.SqFn
public import Mathri.Atan.F32.P0.SqApprox
public import Mathri.F64.Err
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.P0.SqCore

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats Mathri.Sinh Mathri.Atan.F32.P0.SqData

set_option exponentiation.threshold 2000

/-- **The polynomial's evaluation**: within `0.57·2^-53` of `P(w)` on `[0, 1/4]`. -/
theorem sfPoly_err {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (sfPoly w) ∧ |val (sfPoly w) - hb sfP (val w)| ≤ 74708 / 2 ^ 70 := by
  have ew := sq_self (val w)
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bc0 : |val (d64 wC0)| ≤ 1398102 / 2 ^ 23 := by rw [c0_spec.2]; norm_num
  have bc1 : |val (d64 wC1)| ≤ 1258280 / 2 ^ 24 := by rw [c1_spec.2]; norm_num
  have bc2 : |val (d64 wC2)| ≤ 1498869 / 2 ^ 25 := by rw [c2_spec.2]; norm_num
  have bc3 : |val (d64 wC3)| ≤ 2011740 / 2 ^ 26 := by rw [c3_spec.2]; norm_num
  have bc4 : |val (d64 wC4)| ≤ 1708783 / 2 ^ 26 := by rw [c4_spec.2]; norm_num
  have bc5 : |val (d64 wC5)| ≤ 1320827 / 2 ^ 28 := by rw [c5_spec.2]; norm_num
  have bc6 : |val (d64 wC6)| ≤ 1263561 / 2 ^ 25 := by rw [c6_spec.2]; norm_num
  obtain ⟨f_w2, e_w2, b_w2⟩ := sq_mulB fw fw ew ew bw bw
    (M := 1048576 / 2 ^ 24) (E := 65537 / 2 ^ 73) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_w4, e_w4, b_w4⟩ := sq_mulB f_w2 f_w2 e_w2 e_w2 b_w2 b_w2
    (M := 1048576 / 2 ^ 28) (E := 98306 / 2 ^ 76) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_p01, e_p01, b_p01⟩ := sq_fmaB fw c1_spec.1 c0_spec.1 ew (sq_self _) (sq_self _)
    bw bc1 bc0 (M := 1555387 / 2 ^ 23) (E := 97212 / 2 ^ 72) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p23, e_p23, b_p23⟩ := sq_fmaB fw c3_spec.1 c2_spec.1 ew (sq_self _) (sq_self _)
    bw bc3 bc2 (M := 1750337 / 2 ^ 25) (E := 109397 / 2 ^ 74) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p45, e_p45, b_p45⟩ := sq_fmaB fw c5_spec.1 c4_spec.1 ew (sq_self _) (sq_self _)
    bw bc5 bc4 (M := 1791335 / 2 ^ 26) (E := 111959 / 2 ^ 75) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_q0, e_q0, b_q0⟩ := sq_fmaB f_w2 f_p23 f_p01 e_w2 e_p23 e_p01 b_w2 b_p23 b_p01
    (M := 1582737 / 2 ^ 23) (E := 99776 / 2 ^ 71) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_q1, e_q1, b_q1⟩ := sq_fmaB f_w2 c6_spec.1 f_p45 e_w2 (sq_self _) e_p45 b_w2 bc6 b_p45
    (M := 1949281 / 2 ^ 26) (E := 121831 / 2 ^ 74) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_P, e_P, -⟩ := sq_fmaB f_w4 f_q1 f_q0 e_w4 e_q1 e_q0 b_w4 b_q1 b_q0
    (M := 1583689 / 2 ^ 23) (E := 74708 / 2 ^ 70) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f_P, ?_⟩
  convert e_P using 3
  · rfl
  simp only [hb, sfP, sfT, c0_spec.2, c1_spec.2, c2_spec.2, c3_spec.2, c4_spec.2, c5_spec.2,
    c6_spec.2]
  push_cast
  ring

/-- **The step `t`**: `fma(RN(u·w), P̃(w), u)` within `2^-52·u + 2^-198` of `u + u·w·P(w)`. -/
theorem sf_t {u w : Binary64} (fu : Fin64 u) (fw : Fin64 w) (hu0 : 0 ≤ val u)
    (hu1 : val u ≤ 1 / 2) (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4) :
    Fin64 (ExecFloat.Binary.fma (u * w) (sfPoly w) u) ∧
      |val (ExecFloat.Binary.fma (u * w) (sfPoly w) u) -
        (val u + val u * val w * hb sfP (val w))| ≤ val u / 2 ^ 52 + 1 / 2 ^ 198 := by
  obtain ⟨fp, ep⟩ := sfPoly_err fw hw0 hw1
  have hP := sfP_le hw0 hw1
  set P := hb sfP (val w)
  have hp : |val (sfPoly w)| ≤ 1 / 5 := by
    have := abs_le_of_sub ep; linarith only [this, hP]
  have bu : |val u| ≤ 1 / 2 := by rw [abs_of_nonneg hu0]; exact hu1
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg hw0]; exact hw1
  obtain ⟨fm, em, bm⟩ := rn_mul fu fw bu bw (by norm_num)
  have em' := weaken_η em
  have huw0 : 0 ≤ val u * val w := mul_nonneg hu0 hw0
  have huw : val u * val w ≤ val u / 4 := by nlinarith only [hu0, hw1]
  rw [abs_of_nonneg huw0] at em'
  have bm' : |val (u * w)| ≤ 1 / 4 := by
    have := abs_le_of_sub em'; rw [abs_of_nonneg huw0] at this; nlinarith only [this, huw, hu1]
  obtain ⟨ft, et, -⟩ := rn_fma fm fp fu bm' hp bu (by norm_num)
  have et' := weaken_η et
  refine ⟨ft, ?_⟩
  set m := val (u * w)
  set p := val (sfPoly w)
  set t := val (ExecFloat.Binary.fma (u * w) (sfPoly w) u)
  -- `X = m·p + u` against `T = u + u·w·P`
  have hX : |m * p + val u - (val u + val u * val w * P)| ≤
      val u * (20 / 100 / 2 ^ 53) + 1 / 2 ^ 202 := by
    have e : m * p + val u - (val u + val u * val w * P) =
        (m - val u * val w) * p + val u * val w * (p - P) := by ring
    rw [e]
    have k1 : |(m - val u * val w) * p| ≤
        (1 / 9007199254740992 * (val u * val w) + 1 / 2 ^ 200) * (1 / 5) := by
      rw [abs_mul]; exact mul_le_mul em' hp (abs_nonneg _) (by positivity)
    have k2 : |val u * val w * (p - P)| ≤ val u * val w * (74708 / 2 ^ 70) := by
      rw [abs_mul, abs_of_nonneg huw0]; exact mul_le_mul_of_nonneg_left ep huw0
    have := abs_add_le ((m - val u * val w) * p) (val u * val w * (p - P))
    linarith only [this, k1, k2, huw, huw0, hu0]
  have hT : |val u + val u * val w * P| ≤ val u * (21 / 20) := by
    have k0 : |val u * val w * P| ≤ val u / 4 * (19 / 100) := by
      rw [abs_mul, abs_of_nonneg huw0]; exact mul_le_mul huw hP (abs_nonneg _) (by positivity)
    have k1 := abs_add_le (val u) (val u * val w * P)
    rw [abs_of_nonneg hu0] at k1; linarith only [k1, k0, hu0]
  have hXa : |m * p + val u| ≤ val u * (21 / 20) + val u * (20 / 100 / 2 ^ 53) + 1 / 2 ^ 202 := by
    have := abs_le_of_sub hX; linarith only [this, hT]
  have k3 : 1 / 9007199254740992 * |m * p + val u| ≤
      1 / 9007199254740992 * (val u * (21 / 20) + val u * (20 / 100 / 2 ^ 53) + 1 / 2 ^ 202) :=
    mul_le_mul_of_nonneg_left hXa (by norm_num)
  have := abs_sub_le t (m * p + val u) (val u + val u * val w * P)
  linarith only [this, et', hX, k3, hu0]

/-- `w ↦ w·P(w)` is `1/4`-Lipschitz on `[0, 1/4]`. -/
private theorem sf_lip {v v' : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) (h0' : 0 ≤ v') (h1' : v' ≤ 1 / 4) :
    |v * hb sfP v - v' * hb sfP v'| ≤ 1 / 4 * |v - v'| := by
  have h := hb_lip (0 :: sfP) (b := 1 / 4) h0 (by norm_num; exact h1) h0' (by norm_num; exact h1')
  simp only [hb, Rat.cast_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have : hbLip (0 :: sfP) (1 / 4) ≤ 1 / 4 := by
    simp only [hbLip, hbAbs, sfP, sfT]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- **Below `1/2`**: `a + a·w·P(w)` against `arcsin a`, `w = RN(a²)`. -/
theorem sfA_core {a W : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4)
    (hW : |W - a * a| ≤ 1 / 9007199254740992 * |a * a| + 1 / 2 ^ 200) :
    |a + a * W * hb sfP W - Real.arcsin a| ≤ 102 / 100 / 2 ^ 30 * a + 1 / 2 ^ 200 := by
  have hap := sf_approx ha0 ha1
  rw [sq] at hap
  have ha2 : a * a ≤ 1 / 4 := by nlinarith only [ha0, ha1]
  have ha20 : 0 ≤ a * a := mul_self_nonneg a
  have hL := sf_lip hW0 hW1 ha20 ha2
  have hWa : |W - a * a| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
    rw [abs_of_nonneg ha20] at hW; linarith only [hW, ha2]
  have hk : |a * (W * hb sfP W - a * a * hb sfP (a * a))| ≤
      a * (1 / 4 * (1 / 2 ^ 55 + 1 / 2 ^ 200)) := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (hL.trans (by linarith only [hWa])) ha0
  have e : a + a * W * hb sfP W - Real.arcsin a =
      -(Real.arcsin a - (a + a ^ 3 * hb sfP (a * a))) +
        a * (W * hb sfP W - a * a * hb sfP (a * a)) := by
    ring
  rw [e]
  have s := abs_add_le (-(Real.arcsin a - (a + a ^ 3 * hb sfP (a * a))))
    (a * (W * hb sfP W - a * a * hb sfP (a * a)))
  rw [abs_neg] at s
  linarith only [s, hap, hk, ha0]

/-- **From `1/2` up**: `zh + zh·W·P(W)` against `arcsin √W`, `zh = RN(√W)`. -/
theorem sfB_core {W zh : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4)
    (ezh : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200) :
    |zh + zh * W * hb sfP W - Real.arcsin √W| ≤ 102 / 100 / 2 ^ 30 * √W + 1 / 2 ^ 199 := by
  have hz0 := Real.sqrt_nonneg W
  have hz2 : √W ^ 2 = W := Real.sq_sqrt hW0
  have hz1 : √W ≤ 1 / 2 := by nlinarith only [hz0, hz2, hW1]
  have hap := sf_approx hz0 hz1
  have h3 : √W ^ 3 = √W * W := by
    have : √W ^ 3 = √W * √W ^ 2 := by ring
    rw [this, hz2]
  rw [hz2, h3] at hap
  have hP := sfP_le hW0 hW1
  have e : zh + zh * W * hb sfP W - Real.arcsin √W =
      -(Real.arcsin √W - (√W + √W * W * hb sfP W)) + (zh - √W) * (1 + W * hb sfP W) := by ring
  rw [e]
  have hWP : |1 + W * hb sfP W| ≤ 2 := by
    have k0 : |W * hb sfP W| ≤ 1 / 4 * (19 / 100) := by
      rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_mul hW1 hP (abs_nonneg _) (by norm_num)
    have k1 := abs_add_le 1 (W * hb sfP W)
    rw [abs_one] at k1; linarith only [k1, k0]
  have k : |(zh - √W) * (1 + W * hb sfP W)| ≤
      (1 / 9007199254740992 * √W + 1 / 2 ^ 200) * 2 := by
    rw [abs_mul]; exact mul_le_mul ezh hWP (abs_nonneg _) (by positivity)
  have s := abs_add_le (-(Real.arcsin √W - (√W + √W * W * hb sfP W)))
    ((zh - √W) * (1 + W * hb sfP W))
  rw [abs_neg] at s
  linarith only [s, hap, k, hz0]

end Mathri.Atan
