/-
The argument `u = (a + a)/(1 - a)` of the binary32 `atanh` kernel in any rounding mode, as
`Mathri.Asinh.atanhArg_spec` has it in round-to-nearest: `log(1 + u)` within `3·2^-52` of
`2·atanh a`, relatively, for `2^-12 ≤ a < 1`. `a + a` is exact, and `1 - a` from `a = 1/2` on.
-/
module

public import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

local notation "vM" => (1 / 2 ^ 52 + 1 / 2 ^ 500 : ℝ)

/-- `d = 1 - a` within `vM` (exact from `a = 1/2` on), and `1 - a ≥ 2^-53`. -/
private theorem atanhM_d (m : Mode) {a : Binary64} (ha : Fin64 a) (ha0 : 0 ≤ val a) (ha1 : val a < 1) :
    Fin64 (ExecFloat.Binary.sub (f64w wOne) a m) ∧
      |val (ExecFloat.Binary.sub (f64w wOne) a m) - (1 - val a)| ≤ 1 * vM * (1 - val a) ∧
      1 / 2 ^ 53 ≤ 1 - val a := by
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨fd, vd⟩ := subM_spec m f1 ha (by
    rw [v1, abs_of_pos (by linarith only [ha1])]; linarith only [ha0, bigM, q300.2.1])
  refine ⟨fd, ?_⟩
  rw [vd, v1]
  rcases le_or_gt (1 / 2) (val a) with h2 | h2
  · rw [exactM m (sterbenz (by rw [← v1]; exact onGrid_val f1) (onGrid_val ha)
      (by linarith only [h2]) (by linarith only [ha1])), sub_self, abs_zero]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ha) (-1)
      (by rw [abs_of_nonneg ha0]; norm_num; linarith only [h2])
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 9007199254740992 by norm_num] at hn
    have hn1 : (n : ℝ) < 9007199254740992 := by linarith only [hn, ha1]
    have hn2 : n < (9007199254740992 : ℤ) := by exact_mod_cast hn1
    have hn3 : (n : ℝ) ≤ 9007199254740991 := by
      exact_mod_cast (show n ≤ (9007199254740991 : ℤ) by omega)
    exact ⟨mul_nonneg (by norm_num) (by linarith only [ha1]), by linarith only [hn, hn3]⟩
  · refine ⟨?_, by linarith only [h2]⟩
    have := rnM_rel' m (z := 1 - val a) (by linarith only [h2])
    rw [abs_of_pos (show (0 : ℝ) < 1 - val a by linarith only [h2])] at this
    linarith only [this]

/-- **The argument of `atanh` in any mode**, for `2^-12 ≤ a < 1`. -/
theorem atanhArgM_spec (m : Mode) {a : Binary64} (ha : Fin64 a)
    (ha0 : 1 / 2 ^ 12 ≤ val a) (ha1 : val a < 1) :
    Fin64 (ExecFloat.Binary.div (ExecFloat.Binary.add a a m)
      (ExecFloat.Binary.sub (f64w wOne) a m) m) ∧
    1 / 2 ^ 13 ≤ val (ExecFloat.Binary.div (ExecFloat.Binary.add a a m)
      (ExecFloat.Binary.sub (f64w wOne) a m) m) ∧
    val (ExecFloat.Binary.div (ExecFloat.Binary.add a a m)
      (ExecFloat.Binary.sub (f64w wOne) a m) m) ≤ 2 ^ 130 ∧
    |Real.log (1 + val (ExecFloat.Binary.div (ExecFloat.Binary.add a a m)
      (ExecFloat.Binary.sub (f64w wOne) a m) m)) - 2 * Real.artanh (val a)| ≤
        3 / 2 ^ 52 * (2 * Real.artanh (val a)) := by
  have hv0 := vM_nonneg
  have hv := vM_le
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fd, hd, hD0⟩ := atanhM_d m ha hA0 ha1
  obtain ⟨fn, vn⟩ := addE m ha ha (by
    rw [abs_of_nonneg (by linarith only [hA0])]; linarith only [ha1]) (by
    obtain ⟨mm, e, hx, hm, he⟩ := onGrid_val ha
    exact ⟨mm, e + 1, by rw [hx, zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩)
  generalize ExecFloat.Binary.sub (f64w wOne) a m = d at fd hd ⊢
  generalize ExecFloat.Binary.add a a m = n at fn vn ⊢
  set A := val a with hA
  set D := 1 - A with hDd
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD0
  have hn : |val n - 2 * A| ≤ 0 * vM * (2 * A) := by rw [vn]; ring_nf; simp
  have hq := div_step (k' := 101 / 100) (by linarith only [hA0]) hDp hv0 hv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hd
  have hQl : 1 / 2 ^ 11 ≤ 2 * A / D := by
    rw [le_div_iff₀ hDp]; nlinarith only [ha0, hD0, ha1, hDd]
  have hQu : 2 * A / D ≤ 2 ^ 54 := by
    rw [div_le_iff₀ hDp]; linarith only [hD0, ha1]
  obtain ⟨q1, q2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hq
  obtain ⟨d1, -⟩ := rel_bounds hDp.le hv0 hv (by norm_num) hd
  obtain ⟨fw, vw⟩ := divM_spec m fn fd (by linarith only [d1, hDp]) (by
    rw [abs_of_nonneg (by linarith only [q1, hQl])]; linarith only [q2, hQu, bigM, q300.2.1])
  have hw : |val (ExecFloat.Binary.div n d m) - 2 * A / D| ≤ 202 / 100 * vM * (2 * A / D) := by
    rw [vw]
    exact rn_step (by linarith only [hQl]) hv0 hv (by norm_num) (by norm_num) hq
      (rnM_rel' m (by linarith only [q1, hQl]))
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hw
  refine ⟨fw, by linarith only [w1, hQl], by linarith only [w2, hQu], ?_⟩
  have hl := log_step (by linarith only [hQl]) (by positivity) (by norm_num) hw
  have hid : 1 + 2 * A / D = (1 + A) / (1 - A) := by
    rw [hDd]; field_simp; ring
  have hat : 2 * Real.artanh A = Real.log ((1 + A) / (1 - A)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [hA0], by linarith only [ha1]⟩]; ring
  rw [hid] at hl
  rw [hat]
  have hL : 0 ≤ Real.log ((1 + A) / (1 - A)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith only [ha1])]; linarith only [hA0])
  have hk : 202 / 100 * vM * (1 + 2 * (202 / 100 * vM)) ≤ 3 / 2 ^ 52 := by norm_num
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

end Mathri.Asinh
