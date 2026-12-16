/-
The argument of `acoshf_p2`.

* `a2_acosh_small`: on `1 + 2^-24 ≤ x ≤ 2^12`, `S = RN(√RN(x² - 1))` is within `1.6v·s`
  (`s = √(x² - 1)`, `v = 2^-24 + 2^-50`), `vh = RN(x + S)` and `vl = S - (vh - x)` are exact
  (Fast2Sum, `Mathri.Asinh.f2s32`), and `log(x + S)` is within `1.7·2^-24·arcosh x` of
  `arcosh x`, since `s/(x + s) ≤ 1 - 1/(x + s) ≤ log(x + s)`. With the kernel, within `4·2^-24`.
* `a2_acosh_big_real`: on `x ≥ 2^12`, `log(2x)` is within `2^-24` of `arcosh x ≥ 8`.
-/
module

public import Mathri.Asinh.F32.P2.Fn
public import Mathri.Asinh.F32.P2.Ops
import Mathri.F32.EFT
import Mathri.Asinh.F32.P2.Arg
import Mathri.Asinh.F32.P2.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The small arm of `acoshf`**, with the kernel: within `4·2^-24·arcosh x`. -/
theorem a2_acosh_small {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {x : Binary32} (fx : Fin32 x)
    (hx1 : 1 + 1 / 2 ^ 24 ≤ val x) (hx2 : val x ≤ 2 ^ 12) :
    Fin32 (a2Ker P (x + a2AcS x) (a2AcS x - ((x + a2AcS x) - x)) 0#32) ∧
      |val (a2Ker P (x + a2AcS x) (a2AcS x - ((x + a2AcS x) - x)) 0#32) - Real.arcosh (val x)| ≤
        4 * (1 / 2 ^ 24) * Real.arcosh (val x) := by
  obtain ⟨fm, vm⟩ := F32.of_decodes (w := wMOne32) (q := -1) (by decide +kernel)
  push_cast at vm
  set X := val x with hXd
  have hX0 : 0 < X := by linarith only [hx1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  -- `t = RN(x² - 1)`
  have hXX : X * X ≤ 2 ^ 24 := by nlinarith only [hx2, hX0]
  have hXX1 : 1 / 2 ^ 23 ≤ X * X - 1 := by nlinarith only [hx1]
  have ft : Fin32 (ExecFloat.Binary.fma x x (d32 wMOne32)) := fma_fin fx fx fm (by
    rw [vm, show X * X + -1 = X * X - 1 by ring, abs_of_nonneg (by linarith only [hXX1])]
    linarith only [hXX, T])
  have et : |val (ExecFloat.Binary.fma x x (d32 wMOne32)) - (X * X - 1)| ≤
      1 * vr * (X * X - 1) := by
    have h := rel32' (z := X * X - 1) (by linarith only [hXX1])
    rw [abs_of_pos (a := X * X - 1) (by linarith only [hXX1])] at h
    rw [fma_val ft, vm, one_mul, show X * X + -1 = X * X - 1 by ring]; exact h
  set t := ExecFloat.Binary.fma x x (d32 wMOne32)
  obtain ⟨hta, htb⟩ := rel_bounds32 (by linarith only [hXX1]) hvr0 hvr (by norm_num) et
  have ht0 : 0 ≤ val t := by linarith only [hta, hXX1]
  have htX : val t ≤ X * X := by
    have := (abs_le.1 et).2
    have h2 : 1 * vr * (X * X - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (by linarith only [hXX] : X * X - 1 ≤ 2 ^ 24 - 1) hvr0
      rw [vr_eq] at this ⊢; linarith only [this]
    linarith only [this, h2]
  -- `S = RN(√t)`
  set Ss := √(X * X - 1) with hSsd
  have hSS : Ss * Ss = X * X - 1 := Real.mul_self_sqrt (by linarith only [hXX1])
  have hS12 : 1 / 2 ^ 12 ≤ Ss := by
    rw [hSsd]; exact Real.le_sqrt_of_sq_le (by linarith only [hXX1])
  have hSX : Ss ≤ X :=
    (Real.sqrt_le_sqrt (by linarith only : X * X - 1 ≤ X * X)).trans_eq (Real.sqrt_mul_self hX0.le)
  have es1 := sqrt_step32 (k' := 1 / 2 + 1 / 2 ^ 16) (by linarith only [hXX1]) hvr0 hvr
    (by norm_num) (by norm_num) (by norm_num) et
  obtain ⟨hs1a, -⟩ := rel_bounds32 (by linarith only [hS12]) hvr0 hvr (by norm_num) es1
  have fS : Fin32 (a2AcS x) := sqrt_fin ft ht0
  have vS : val (a2AcS x) = Model.roundAt fmt (√(val t)) := sqrt_val ft ht0
  have eS : |val (a2AcS x) - Ss| ≤ 16 / 10 * vr * Ss := by
    rw [vS]
    refine rn_step32 (by linarith only [hS12]) hvr0 hvr (by norm_num) (by norm_num) es1 ?_
    exact rel32 (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 2 := by norm_num
      linarith only [hs1a, hS12, this])
  obtain ⟨hSa, hSb⟩ := rel_bounds32 (by linarith only [hS12]) hvr0 hvr (by norm_num) eS
  have hS0 : 0 ≤ val (a2AcS x) := by linarith only [hSa, hS12]
  have hSx : val (a2AcS x) ≤ X := by
    rw [vS]
    calc Model.roundAt fmt (√(val t)) ≤ Model.roundAt fmt X :=
          Model.roundAt_mono fmt ((Real.sqrt_le_sqrt htX).trans_eq (Real.sqrt_mul_self hX0.le))
      _ = X := roundAt_of_onGrid (onGrid_val fx)
  -- `vh = RN(x + S)`, `vl = S - (vh - x)` exact
  have hXS : X + val (a2AcS x) ≤ 2 ^ 13 := by linarith only [hSx, hx2]
  have fv : Fin32 (x + a2AcS x) := add_fin fx fS (by
    rw [abs_of_nonneg (by linarith only [hS0, hX0])]; linarith only [hXS, T])
  have vv : val (x + a2AcS x) = Model.roundAt fmt (X + val (a2AcS x)) := add_val fv
  obtain ⟨-, -, fl, vl⟩ := f2s32 fx fS fv vv hS0 hSx (by
    have : (2 : ℝ) ^ 12 ≤ 2 ^ (100 : ℤ) := by norm_num
    linarith only [hx2, this])
  have h1 : 1 ≤ val (x + a2AcS x) := by rw [vv]; exact one_le_rn (by linarith only [hS0, hx1])
  have hX' : (val (x + a2AcS x) + val (a2AcS x - (x + a2AcS x - x))) * 2 ^ 0 =
      X + val (a2AcS x) := by rw [vl]; ring
  have k := a2Ker_spec hI (n := 0) (adj := 0#32) rfl (by norm_num) fv fl h1
    (by
      rw [vv]
      have : Model.roundAt fmt (X + val (a2AcS x)) ≤ Model.roundAt fmt (2 ^ 13) :=
        Model.roundAt_mono fmt hXS
      have h13 : Model.roundAt fmt ((2 : ℝ) ^ 13) = 2 ^ 13 := roundAt_of_onGrid (by
        rw [show (2 : ℝ) ^ 13 = ((2 ^ 12 : ℤ) : ℝ) * 2 ^ (1 : ℤ) by norm_num]
        exact onGrid_of_int _ _ (by norm_num) (by norm_num))
      rw [h13] at this
      linarith only [this, (by norm_num : (2 : ℝ) ^ 13 < 2 ^ (126 : ℤ))])
    (by
      rw [vl, show X + val (a2AcS x) - val (x + a2AcS x) =
        (X + val (a2AcS x)) - Model.roundAt fmt (X + val (a2AcS x)) by rw [vv], vv]
      exact rn_lo (by linarith only [hS0, hx1]))
    (by
      rw [hX']
      have : (1 : ℝ) / 2 ^ 13 ≤ 1 / 2 ^ 12 / 2 := by norm_num
      linarith only [hSa, hS12, hx1, this])
  rw [hX'] at k
  -- the argument
  set U := X + Ss - 1 with hUd
  have hU0 : 0 < U := by linarith only [hx1, hS12]
  have hSU : Ss ≤ U := by linarith only [hx1]
  set δ := 16 / 10 * vr * Ss / U with hδd
  have hδU : δ * U = 16 / 10 * vr * Ss := by rw [hδd]; field_simp
  have hδ : δ ≤ 16 / 10 * vr := by
    rw [hδd, div_le_iff₀ hU0]
    exact mul_le_mul_of_nonneg_left hSU (mul_nonneg (by norm_num) hvr0)
  have hδ0 : 0 ≤ δ := by
    rw [hδd]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hvr0) (by linarith only [hS12])) hU0.le
  have ew : |(X + val (a2AcS x) - 1) - U| ≤ δ * U := by
    rw [hδU, hUd, show X + val (a2AcS x) - 1 - (X + Ss - 1) = val (a2AcS x) - Ss by ring]
    exact eS
  have hlog := log_step32 hU0 hδ0 (by linarith only [hδ, hvr]) ew
  rw [show 1 + (X + val (a2AcS x) - 1) = X + val (a2AcS x) by ring,
    show 1 + U = X + Ss by rw [hUd]; ring] at hlog
  -- `s/(x + s) ≤ log(x + s)`
  have hXs0 : 0 < X + Ss := by linarith only [hX0, hS12]
  have hF : Ss / (X + Ss) ≤ Real.log (X + Ss) := by
    have := (Mathri.Real.log_bounds hXs0).1
    have e : 1 - 1 / (X + Ss) = (X + Ss - 1) / (X + Ss) := by field_simp
    have h2 : Ss / (X + Ss) ≤ (X + Ss - 1) / (X + Ss) :=
      div_le_div_of_nonneg_right (by linarith only [hx1]) hXs0.le
    linarith only [this, e, h2]
  have hFe : Real.arcosh X = Real.log (X + Ss) := by
    rw [Real.arcosh, sq]
  have hB : δ * (1 + 2 * δ) * (U / (X + Ss)) ≤ 17 / 10 * (1 / 2 ^ 24) * Real.log (X + Ss) := by
    have e : δ * (1 + 2 * δ) * (U / (X + Ss)) = 16 / 10 * vr * (1 + 2 * δ) * (Ss / (X + Ss)) := by
      rw [show 16 / 10 * vr * (1 + 2 * δ) * (Ss / (X + Ss)) =
        (16 / 10 * vr * Ss) * (1 + 2 * δ) / (X + Ss) by ring, ← hδU]; ring
    have h2 : 16 / 10 * vr * (1 + 2 * δ) ≤ 17 / 10 * (1 / 2 ^ 24) := by
      have h3 : 1 + 2 * δ ≤ 1 + 1 / 2 ^ 20 := by linarith only [hδ, hvr]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hvr0 : (0 : ℝ) ≤ 16 / 10 * vr)
      rw [vr_eq] at h4 ⊢; linarith only [h4]
    rw [e]
    exact mul_le_mul h2 hF (div_nonneg (by linarith only [hS12]) hXs0.le) (by norm_num)
  have hF0 : 0 ≤ Real.log (X + Ss) := Real.log_nonneg (by linarith only [hx1, hS12])
  rw [hFe]
  exact ⟨k.1, a2_combine hF0 k.2 (hlog.trans hB) (by norm_num)⟩

/-- **The large arm**: `log(2x)` within `2^-24` of `arcosh x ≥ 8` for `x ≥ 2^12`. -/
theorem a2_acosh_big_real {A : ℝ} (hA : 2 ^ 12 ≤ A) :
    |Real.log (2 * A) - Real.arcosh A| ≤ 1 / 8 * (1 / 2 ^ 24) * Real.arcosh A ∧
      0 ≤ Real.arcosh A := by
  have hA0 : 0 < A := by linarith only [hA]
  have h1 : 0 ≤ A ^ 2 - 1 := by nlinarith only [hA]
  have hss := Real.sq_sqrt h1
  have hs : √(A ^ 2 - 1) ≤ A :=
    (Real.sqrt_le_sqrt (by linarith only : A ^ 2 - 1 ≤ A ^ 2)).trans_eq (Real.sqrt_sq hA0.le)
  have hs0 := Real.sqrt_nonneg (A ^ 2 - 1)
  set s := √(A ^ 2 - 1)
  have hy : 0 < A + s := by linarith only [hA0, hs0]
  have hd : (A - s) * (A + s) = 1 := by nlinarith only [hss]
  have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hA0] : 0 < 2 * A) hy)
  rw [Real.log_div (by linarith only [hA0]) hy.ne'] at hle
  have hge : Real.log (A + s) ≤ Real.log (2 * A) := Real.log_le_log hy (by linarith only [hs])
  have e : 2 * A / (A + s) - 1 = (A - s) / (A + s) := by field_simp; ring
  have h2 : (A - s) / (A + s) ≤ 1 / 2 ^ 24 := by
    rw [div_le_iff₀ hy]
    have hAs : A - s ≤ 1 / A := by
      rw [le_div_iff₀ hA0]
      nlinarith only [hd, hs0, mul_nonneg (by linarith only [hs] : 0 ≤ A - s) hs0]
    have : 1 / A ≤ 1 / 2 ^ 12 := by
      rw [div_le_div_iff₀ hA0 (by norm_num)]; linarith only [hA]
    have h3 : 1 / 2 ^ 24 * (A + s) ≥ 1 / 2 ^ 24 * 2 ^ 12 := by linarith only [hA, hs0]
    linarith only [hAs, this, h3]
  have hl2 := Real.log_two_gt_d9
  have hF : 8 ≤ Real.log (A + s) := by
    have : Real.log (2 ^ 12) ≤ Real.log (A + s) := Real.log_le_log (by norm_num) (by linarith only [hA, hs0])
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, hl2]
  have har : Real.arcosh A = Real.log (A + s) := rfl
  rw [har]
  refine ⟨?_, by linarith only [hF]⟩
  rw [abs_of_nonneg (by linarith only [hge])]
  linarith only [hle, e, h2, hF]

end Mathri.Asinh
