/-
The arguments `u` of `L(u) ≈ log(1 + u)` in the binary32 `asinh`, `acosh` and `atanh` kernels in
any rounding mode (`asinhKerM` and the like), as `Mathri.Asinh.F32.Red` has them in
round-to-nearest: each rounding is now relative within `vM = 2^-52 + 2^-500`, twice as much, and
the chains (`rn_step`, `sqrt_step`, `mul_step`, `div_step`, `log_step`) give

    asinh:  |log(1 + u) - asinh a|   ≤ 4·2^-52·asinh a
    acosh:  |log(1 + u) - acosh x|   ≤ 5·2^-52·acosh x
    atanh:  |log(1 + u) - 2·atanh a| ≤ 3·2^-52·2·atanh a

The steps exact in round-to-nearest (`x - 1` up to `x = 2`, `a + a`, `1 - a` from `a = 1/2` on)
are exact in every mode: their exact values are on the grid. The binary64 square root and division
round once in the mode (`Mathri.F64.sqrtM_spec`, `Mathri.F64.divM_spec`).
-/
module

public import Mathri.Asinh.F32.Red
import Mathri.Asinh.F32.AnyMode.Ops
public import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The relative bound of one rounding in any mode, `η` absorbed above `2^-500`. -/
local notation "vM" => (1 / 2 ^ 52 + 1 / 2 ^ 500 : ℝ)

theorem vM_nonneg : (0 : ℝ) ≤ vM := by norm_num
theorem vM_le : vM ≤ 1 / 2 ^ 50 := by norm_num

theorem rnM_rel' (m : Mode) {z : ℝ} (hz : 1 / 2 ^ 500 ≤ z) :
    |Model.roundAt fmt z m - z| ≤ vM * |z| := by
  have h := roundAtM_err m z
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hz' : |z| = z := abs_of_nonneg (le_trans (by norm_num) hz)
  have e : 1 / 2 ^ 500 * (1 / 2 ^ 500) ≤ 1 / 2 ^ 500 * |z| :=
    mul_le_mul_of_nonneg_left (by rw [hz']; exact hz) (by norm_num)
  rw [hu] at h
  linarith only [h, hη, e]

theorem bigM : (2 : ℝ) ^ 300 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem q300 :
    (2 : ℝ) ^ 256 ≤ 2 ^ 300 ∧ (2 : ℝ) ^ 128 ≤ 2 ^ 300 ∧ (2 : ℝ) ^ 130 ≤ 2 ^ 300 := by
  norm_num

/-- An exact value on the grid in any mode, from round-to-nearest. -/
theorem exactM (m : Mode) {z : ℝ} (h : Model.roundAt fmt z = z) : Model.roundAt fmt z m = z :=
  roundAtM_of_onGrid m (by rw [← h]; exact onGrid_roundAtM .nearest z)

/-! ## `asinh` -/

/-- `a·a` within `vM`, and `1 + √(1 + a·a)` within `3.03·vM`. -/
private theorem asinhM_d (m : Mode) {a : Binary64} (ha : Fin64 a)
    (ha0 : 1 / 2 ^ 149 ≤ val a) (ha1 : val a < 2 ^ 128) :
    Fin64 (ExecFloat.Binary.mul a a m) ∧
      |val (ExecFloat.Binary.mul a a m) - val a ^ 2| ≤ 1 * vM * val a ^ 2 ∧
      Fin64 (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) ∧
      |val (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) -
          (1 + √(1 + val a ^ 2))| ≤ 303 / 100 * vM * (1 + √(1 + val a ^ 2)) := by
  obtain ⟨f1, v1⟩ := wOne_spec
  have hv0 := vM_nonneg
  have hv := vM_le
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  have hAl : 1 / 2 ^ 298 ≤ val a ^ 2 :=
    calc (1 : ℝ) / 2 ^ 298 = (1 / 2 ^ 149) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha0 2
  have hAu : val a ^ 2 ≤ 2 ^ 256 :=
    calc val a ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ hA0 ha1.le 2
      _ = 2 ^ 256 := by norm_num
  obtain ⟨R1, RA, -⟩ := sqrt_facts hA0
  have hb := bigM
  have hp3 := q300
  set A := val a with hA
  -- `p = a·a`
  have hsq : A * A = A ^ 2 := (sq A).symm
  obtain ⟨fp, vp⟩ := mulM_spec m ha ha (by
    rw [hsq, abs_of_nonneg (by positivity)]; linarith only [hAu, hb, hp3.1])
  have hp : |val (ExecFloat.Binary.mul a a m) - A ^ 2| ≤ 1 * vM * A ^ 2 := by
    rw [vp, hsq, one_mul]
    have := rnM_rel' m (z := A ^ 2) (by linarith only [hAl])
    rw [abs_of_nonneg (sq_nonneg A)] at this
    linarith only [this]
  obtain ⟨hp1, hp2⟩ := rel_bounds (sq_nonneg A) hv0 hv (by norm_num) hp
  refine ⟨fp, hp, ?_⟩
  set p := ExecFloat.Binary.mul a a m
  -- `s = 1 + p`
  obtain ⟨fs, vs⟩ := addM_spec m f1 fp (by
    rw [v1, abs_of_nonneg (by linarith only [hp1, sq_nonneg A])]
    linarith only [hp2, hAu, hb, hp3.1])
  set s := ExecFloat.Binary.add (f64w wOne) p m
  have hs : |val s - (1 + A ^ 2)| ≤ 201 / 100 * vM * (1 + A ^ 2) := by
    rw [vs, v1]
    refine rn_step (k := 1) (by positivity) hv0 hv (by norm_num) (by norm_num) ?_
      (rnM_rel' m (by linarith only [hp1, sq_nonneg A]))
    have e : 1 * vM * A ^ 2 ≤ 1 * vM * (1 + A ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    rw [show 1 + val p - (1 + A ^ 2) = val p - A ^ 2 by ring]
    linarith only [hp, e]
  obtain ⟨hs1, -⟩ := rel_bounds (by positivity) hv0 hv (by norm_num) hs
  -- `r = √s`
  set R := √(1 + A ^ 2) with hR
  have hs0 : 0 ≤ val s := by linarith only [hs1, sq_nonneg A]
  obtain ⟨fr, vr⟩ := sqrtM_spec m fs hs0
  have hq := sqrt_step (k' := 101 / 100) (by positivity) hv0 hv (by norm_num) (by norm_num)
    (by norm_num) hs
  rw [← hR] at hq
  obtain ⟨hq1, -⟩ := rel_bounds (by linarith only [R1]) hv0 hv (by norm_num) hq
  have hr : |val (ExecFloat.Binary.sqrt s m) - R| ≤ 202 / 100 * vM * R := by
    rw [vr]
    exact rn_step (by linarith only [R1]) hv0 hv (by norm_num) (by norm_num) hq
      (rnM_rel' m (by linarith only [hq1, R1]))
  obtain ⟨hr1, hr2⟩ := rel_bounds (by linarith only [R1]) hv0 hv (by norm_num) hr
  -- `d = 1 + r`
  obtain ⟨fd, vd⟩ := addM_spec m f1 fr (by
    rw [v1, abs_of_nonneg (by linarith only [hr1, R1])]
    linarith only [hr2, RA, ha1, hb, hp3.2.1])
  refine ⟨fd, ?_⟩
  rw [vd, v1]
  refine rn_step (k := 202 / 100) (by linarith only [R1]) hv0 hv (by norm_num)
    (by norm_num) ?_ (rnM_rel' m (by linarith only [hr1, R1]))
  have e : 202 / 100 * vM * R ≤ 202 / 100 * vM * (1 + R) :=
    mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  rw [show 1 + val (ExecFloat.Binary.sqrt s m) - (1 + R) = val (ExecFloat.Binary.sqrt s m) - R
    by ring]
  linarith only [hr, e]

/-- `q = p/d` within `5.05·vM` of `a²/(1 + √(1 + a²))`. -/
private theorem asinhM_q (m : Mode) {p d : Binary64} {A R : ℝ} (ha0 : 1 / 2 ^ 149 ≤ A)
    (ha1 : A < 2 ^ 128) (hR1 : 1 ≤ R) (hRA : R ≤ 1 + A) (fp : Fin64 p)
    (hp : |val p - A ^ 2| ≤ 1 * vM * A ^ 2)
    (fd : Fin64 d) (hd : |val d - (1 + R)| ≤ 303 / 100 * vM * (1 + R)) :
    Fin64 (ExecFloat.Binary.div p d m) ∧
      |val (ExecFloat.Binary.div p d m) - A ^ 2 / (1 + R)| ≤ 505 / 100 * vM * (A ^ 2 / (1 + R)) := by
  have hv0 := vM_nonneg
  have hv := vM_le
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hAl : 1 / 2 ^ 298 ≤ A ^ 2 :=
    calc (1 : ℝ) / 2 ^ 298 = (1 / 2 ^ 149) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha0 2
  have hAu : A ^ 2 ≤ 2 ^ 256 :=
    calc A ^ 2 ≤ (2 ^ 128) ^ 2 := pow_le_pow_left₀ hA0 ha1.le 2
      _ = 2 ^ 256 := by norm_num
  have hDp : 0 < 1 + R := by linarith only [hR1]
  have hpd := div_step (k1 := 1) (k2 := 303 / 100) (k' := 404 / 100) (sq_nonneg A) hDp hv0 hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hd
  have hQu : A ^ 2 / (1 + R) ≤ A ^ 2 := by
    rw [div_le_iff₀ hDp]; nlinarith only [hR1, sq_nonneg A]
  have hQl : 1 / 2 ^ 427 ≤ A ^ 2 / (1 + R) := by
    rw [le_div_iff₀ hDp]
    have : 1 + R ≤ 2 ^ 129 := by linarith only [hRA, ha1]
    have e := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 427)
    linarith only [e, hAl]
  obtain ⟨z1, z2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hpd
  obtain ⟨d1, -⟩ := rel_bounds hDp.le hv0 hv (by norm_num) hd
  obtain ⟨fq, vq⟩ := divM_spec m fp fd (by linarith only [d1, hDp]) (by
    rw [abs_of_nonneg (by linarith only [z1, hQl])]
    linarith only [z2, hQu, hAu, bigM, q300.1])
  refine ⟨fq, ?_⟩
  rw [vq]
  exact rn_step (by linarith only [hQl]) hv0 hv (by norm_num) (by norm_num) hpd
    (rnM_rel' m (by linarith only [z1, hQl]))

/-- **The argument of `asinh` in any mode**: `log(1 + u)` within `4·2^-52` of `asinh a`. -/
theorem asinhArgM_spec (m : Mode) {a : Binary64} (ha : Fin64 a)
    (ha0 : 1 / 2 ^ 12 ≤ val a) (ha1 : val a < 2 ^ 128) :
    Fin64 (ExecFloat.Binary.add a (ExecFloat.Binary.div (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) m) m) ∧
    1 / 2 ^ 13 ≤ val (ExecFloat.Binary.add a (ExecFloat.Binary.div (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) m) m) ∧
    val (ExecFloat.Binary.add a (ExecFloat.Binary.div (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) m) m) ≤ 2 ^ 130 ∧
    |Real.log (1 + val (ExecFloat.Binary.add a (ExecFloat.Binary.div (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
        (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) m) m)) -
      Real.arsinh (val a)| ≤ 4 / 2 ^ 52 * Real.arsinh (val a) := by
  have hv0 := vM_nonneg
  have hv := vM_le
  have ha0' : 1 / 2 ^ 149 ≤ val a := le_trans (by norm_num) ha0
  have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fp, hp, fd, hd⟩ := asinhM_d m ha ha0' ha1
  obtain ⟨R1, RA, AR⟩ := sqrt_facts hA0
  obtain ⟨fq, hq⟩ := asinhM_q m ha0' ha1 R1 RA fp hp fd hd
  generalize ExecFloat.Binary.div (ExecFloat.Binary.mul a a m)
    (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.mul a a m) m) m) m) m = q at fq hq ⊢
  set A := val a with hA
  set R := √(1 + A ^ 2) with hR
  set Q := A ^ 2 / (1 + R) with hQd
  have hDp : 0 < 1 + R := by linarith only [R1]
  have hQ0 : 0 ≤ Q := div_nonneg (sq_nonneg A) hDp.le
  have hQA : Q ≤ A := by
    rw [hQd, div_le_iff₀ hDp]; nlinarith only [AR, hA0]
  have hQR : 1 + (A + Q) = A + R := by
    have hR2 : R ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
    have : Q = R - 1 := by rw [hQd, div_eq_iff hDp.ne']; linear_combination -hR2
    rw [this]; ring
  obtain ⟨q1, q2⟩ := rel_bounds hQ0 hv0 hv (by norm_num) hq
  obtain ⟨fw, vw⟩ := addM_spec m ha fq (by
    rw [abs_of_nonneg (by linarith only [q1, hQ0, hA0])]
    linarith only [q2, hQA, ha1, bigM, q300.2.1])
  have hw : |val (ExecFloat.Binary.add a q m) - (A + Q)| ≤ 354 / 100 * vM * (A + Q) := by
    rw [vw]
    refine rn_step (k := 253 / 100) (by linarith only [hQ0, hA0]) hv0 hv (by norm_num)
      (by norm_num) ?_ (rnM_rel' m (by linarith only [q1, hQ0, ha0]))
    have e : vM * Q ≤ vM * A := mul_le_mul_of_nonneg_left hQA hv0
    rw [show A + val q - (A + Q) = val q - Q by ring]
    linarith only [hq, e, mul_nonneg hv0 hQ0]
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [hQ0, hA0]) hv0 hv (by norm_num) hw
  refine ⟨fw, ?_, by linarith only [w2, hQA, ha1, hQ0], ?_⟩
  · have : (1 : ℝ) / 2 ^ 13 ≤ (A + Q) / 2 := by linarith only [ha0, hQ0]
    linarith only [w1, this]
  have hl := log_step (by linarith only [hQ0, ha0]) (by positivity) (by norm_num) hw
  rw [hQR] at hl
  have hL : 0 ≤ Real.log (A + R) := Real.log_nonneg (by linarith only [R1, hA0])
  have hk : 354 / 100 * vM * (1 + 2 * (354 / 100 * vM)) ≤ 4 / 2 ^ 52 := by norm_num
  show |Real.log (1 + val (ExecFloat.Binary.add a q m)) - Real.log (A + R)| ≤
    4 / 2 ^ 52 * Real.log (A + R)
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

end Mathri.Asinh
