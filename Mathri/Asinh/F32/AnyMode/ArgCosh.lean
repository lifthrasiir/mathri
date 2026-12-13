/-
The argument `u = t + √(t·(t + 2))`, `t = x - 1`, of the binary32 `acosh` kernel in any rounding
mode, as `Mathri.Asinh.acoshArg_spec` has it in round-to-nearest: `log(1 + u)` within `5·2^-52`
of `acosh x`, relatively, for a binary32 `x > 1` (so `x ≥ 1 + 2^-23` and `u ≥ 2^-13`); `u = 0` at
`x = 1`, exactly.
-/
module

public import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

local notation "vM" => (1 / 2 ^ 52 + 1 / 2 ^ 500 : ℝ)

/-- `t = x - 1` within `vM` (exact up to `x = 2`). -/
private theorem acoshM_t (m : Mode) {x : Binary64} (hx : Fin64 x) (hx1 : 1 < val x)
    (hx2 : val x < 2 ^ 128) :
    Fin64 (ExecFloat.Binary.sub x (f64w wOne) m) ∧
      |val (ExecFloat.Binary.sub x (f64w wOne) m) - (val x - 1)| ≤ 1 * vM * (val x - 1) := by
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨ft, vt⟩ := subM_spec m hx f1 (by
    rw [v1, abs_of_pos (by linarith only [hx1])]; linarith only [hx2, bigM, q300.2.1])
  refine ⟨ft, ?_⟩
  rw [vt, v1]
  rcases le_or_gt (val x) 2 with h2 | h2
  · rw [exactM m (sterbenz (onGrid_val hx) (by rw [← v1]; exact onGrid_val f1)
      (by linarith only [h2]) (by linarith only [hx1])), sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (by linarith only [hx1])
  · have := rnM_rel' m (z := val x - 1) (by linarith only [h2])
    rw [abs_of_pos (show (0 : ℝ) < val x - 1 by linarith only [h2])] at this
    linarith only [this]

/-- `m = t·(t + 2)` within `4.03·vM`. -/
private theorem acoshM_m (m : Mode) {t : Binary64} {T : ℝ} (ft : Fin64 t) (ht : |val t - T| ≤ 1 * vM * T)
    (hT0 : 1 / 2 ^ 52 ≤ T) (hT1 : T < 2 ^ 128) :
    Fin64 (ExecFloat.Binary.mul t (ExecFloat.Binary.add t (f64w wTwo) m) m) ∧
      |val (ExecFloat.Binary.mul t (ExecFloat.Binary.add t (f64w wTwo) m) m) - T * (T + 2)| ≤
        403 / 100 * vM * (T * (T + 2)) := by
  obtain ⟨f2, v2⟩ := wTwo_spec
  have hv0 := vM_nonneg
  have hv := vM_le
  have hT : 0 ≤ T := le_trans (by norm_num) hT0
  obtain ⟨t1, t2⟩ := rel_bounds hT hv0 hv (by norm_num) ht
  obtain ⟨fc, vc⟩ := addM_spec m ft f2 (by
    rw [v2, abs_of_nonneg (by linarith only [t1, hT])]; linarith only [t2, hT1, bigM, q300.2.2])
  have hc : |val (ExecFloat.Binary.add t (f64w wTwo) m) - (T + 2)| ≤ 201 / 100 * vM * (T + 2) := by
    rw [vc, v2]
    refine rn_step (k := 1) (by linarith only [hT]) hv0 hv (by norm_num)
      (by norm_num) ?_ (rnM_rel' m (by linarith only [t1, hT]))
    have e : 1 * vM * T ≤ 1 * vM * (T + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    rw [show val t + 2 - (T + 2) = val t - T by ring]
    linarith only [ht, e]
  obtain ⟨c1, c2⟩ := rel_bounds (by linarith only [hT]) hv0 hv (by norm_num) hc
  have hm := mul_step (k' := 302 / 100) hT (by linarith only [hT]) hv0 hv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht hc
  have hTT : T * (T + 2) ≤ 2 ^ 128 * (2 ^ 128 + 2) :=
    mul_le_mul hT1.le (by linarith only [hT1]) (by linarith only [hT]) (by norm_num)
  have hTl : 2 * T ≤ T * (T + 2) := by nlinarith only [hT]
  obtain ⟨m1, m2⟩ := rel_bounds (by linarith only [hTl, hT]) hv0 hv (by norm_num) hm
  obtain ⟨fm, vm⟩ := mulM_spec m ft fc (by
    rw [abs_of_nonneg (by linarith only [m1, hTl, hT])]
    linarith only [m2, hTT, bigM])
  refine ⟨fm, ?_⟩
  rw [vm]
  exact rn_step (by linarith only [hTl, hT]) hv0 hv (by norm_num) (by norm_num) hm
    (rnM_rel' m (by linarith only [m1, hTl, hT0]))

/-- **The argument of `acosh` in any mode**, for `x ≥ 1 + 2^-23`. -/
theorem acoshArgM_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hx1 : 1 + 1 / 2 ^ 23 ≤ val x) (hx2 : val x < 2 ^ 128) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.add
        (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m) ∧
    1 / 2 ^ 13 ≤ val (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m)
      (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m)
        (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m) ∧
    val (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m)
      (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m)
        (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m) ≤
      2 ^ 130 ∧
    |Real.log (1 + val (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m)
      (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m)
        (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m)) -
      Real.arcosh (val x)| ≤ 5 / 2 ^ 52 * Real.arcosh (val x) := by
  have hv0 := vM_nonneg
  have hv := vM_le
  obtain ⟨ft, ht⟩ := acoshM_t m hx (by linarith only [hx1]) hx2
  have hT0 : 1 / 2 ^ 23 ≤ val x - 1 := by linarith only [hx1]
  obtain ⟨fm, hm⟩ := acoshM_m m ft ht (le_trans (by norm_num) hT0) (by linarith only [hx2])
  generalize ExecFloat.Binary.sub x (f64w wOne) m = t at ft ht fm hm ⊢
  generalize ExecFloat.Binary.mul t (ExecFloat.Binary.add t (f64w wTwo) m) m = mm at fm hm ⊢
  set T := val x - 1 with hT
  have hT' : 0 ≤ T := le_trans (by norm_num) hT0
  have hM : 0 ≤ T * (T + 2) := mul_nonneg hT' (by linarith only [hT'])
  set S := √(T * (T + 2)) with hS
  have TS : T ≤ S := (Real.le_sqrt hT' hM).2 (by nlinarith only [hT'])
  have ST : S ≤ T + 1 := (Real.sqrt_le_left (by linarith only [hT'])).2 (by nlinarith only)
  have S11 : 1 / 2 ^ 11 ≤ S := (Real.le_sqrt (by norm_num) hM).2 (by nlinarith only [hT0])
  obtain ⟨m1, -⟩ := rel_bounds hM hv0 hv (by norm_num) hm
  have hm0 : 0 ≤ val mm := by linarith only [m1, hM]
  have hq := sqrt_step (k' := 202 / 100) hM hv0 hv (by norm_num) (by norm_num) (by norm_num) hm
  rw [← hS] at hq
  obtain ⟨q1, -⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hq
  obtain ⟨fr, vr⟩ := sqrtM_spec m fm hm0
  have hr : |val (ExecFloat.Binary.sqrt mm m) - S| ≤ 303 / 100 * vM * S := by
    rw [vr]
    exact rn_step (by linarith only [TS, hT']) hv0 hv (by norm_num) (by norm_num) hq
      (rnM_rel' m (by linarith only [q1, TS, hT0]))
  obtain ⟨r1, r2⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hr
  obtain ⟨t1, t2⟩ := rel_bounds hT' hv0 hv (by norm_num) ht
  obtain ⟨fw, vw⟩ := addM_spec m ft fr (by
    rw [abs_of_nonneg (by linarith only [t1, r1, TS, hT'])]
    linarith only [t2, r2, ST, hx2, bigM, q300.2.2, hT'])
  have hw : |val (ExecFloat.Binary.add t (ExecFloat.Binary.sqrt mm m) m) - (T + S)| ≤
      404 / 100 * vM * (T + S) := by
    rw [vw]
    refine rn_step (k := 303 / 100) (by linarith only [TS, hT']) hv0 hv (by norm_num)
      (by norm_num) ?_ (rnM_rel' m (by linarith only [t1, r1, TS, hT0]))
    have e1 := abs_add_le (val t - T) (val (ExecFloat.Binary.sqrt mm m) - S)
    rw [show val t - T + (val (ExecFloat.Binary.sqrt mm m) - S)
      = val t + val (ExecFloat.Binary.sqrt mm m) - (T + S) by ring] at e1
    linarith only [e1, ht, hr, mul_nonneg hv0 hT']
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [TS, hT']) hv0 hv (by norm_num) hw
  refine ⟨fw, by linarith only [w1, S11, hT'], by linarith only [w2, ST, hx2, hT'], ?_⟩
  have hl := log_step (by linarith only [TS, hT0]) (by positivity) (by norm_num) hw
  have hid : 1 + (T + S) = val x + √(val x ^ 2 - 1) := by
    rw [hS, show T * (T + 2) = val x ^ 2 - 1 by rw [hT]; ring, hT]; ring
  rw [hid] at hl
  have hL : 0 ≤ Real.log (val x + √(val x ^ 2 - 1)) :=
    Real.log_nonneg (by linarith only [hx1, Real.sqrt_nonneg (val x ^ 2 - 1)])
  have hk : 404 / 100 * vM * (1 + 2 * (404 / 100 * vM)) ≤ 5 / 2 ^ 52 := by norm_num
  show |Real.log (1 + val (ExecFloat.Binary.add t (ExecFloat.Binary.sqrt mm m) m)) -
    Real.log (val x + √(val x ^ 2 - 1))| ≤ 5 / 2 ^ 52 * Real.log (val x + √(val x ^ 2 - 1))
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

/-- At `x = 1`, `u = 0` in any mode. -/
theorem acoshArgM_one (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : val x = 1) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.add
        (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m) ∧
    val (ExecFloat.Binary.add (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.mul (ExecFloat.Binary.sub x (f64w wOne) m) (ExecFloat.Binary.add
        (ExecFloat.Binary.sub x (f64w wOne) m) (f64w wTwo) m) m) m) m) = 0 := by
  obtain ⟨f1, v1⟩ := wOne_spec
  obtain ⟨f2, v2⟩ := wTwo_spec
  have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have b : ∀ {t : ℝ}, t = 0 ∨ t = 2 → |t| ≤ 2 ^ (1023 : ℤ) := by
    rintro t (h | h) <;> rw [h] <;> norm_num
  obtain ⟨ft, vt⟩ := subM_spec m hx f1 (b (by rw [h1, v1]; norm_num))
  rw [h1, v1, sub_self, g0] at vt
  obtain ⟨fc, vc⟩ := addM_spec m ft f2 (b (by rw [vt, v2]; norm_num))
  rw [vt, v2, zero_add, exactM m (by simpa using roundAt_int 2 (by norm_num))] at vc
  obtain ⟨fm, vm⟩ := mulM_spec m ft fc (b (by rw [vt, vc]; norm_num))
  rw [vt, zero_mul, g0] at vm
  obtain ⟨fr, vr⟩ := sqrtM_spec m fm (by rw [vm])
  rw [vm, Real.sqrt_zero, g0] at vr
  obtain ⟨fw, vw⟩ := addM_spec m ft fr (b (by rw [vt, vr]; norm_num))
  rw [vt, vr, add_zero, g0] at vw
  exact ⟨fw, vw⟩

end Mathri.Asinh
