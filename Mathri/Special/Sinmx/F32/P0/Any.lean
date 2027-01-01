/-
`mathri_sinmxf_p0_any` (`anyFn`): `sinmxf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_sinmxf_p0` runs outside round-to-nearest, in binary64 in the caller's
mode, then rounded to 24 bits on its word and converted (`snapIR`), or to nearest on its words below
`2^-27`, where the result can be subnormal: below `2` the polynomial `x³·U(x²)` of the program of the
name; from `2` to `2^24` the sine of every mode (`Mathri.Special.F32.sinK`) minus `x`, which does not
cancel; from `2^24` on `-x`.
-/
module

public import Mathri.Special.Sinmx.Promise
public import Mathri.Special.Sinmx.F32.P0.Gen
public import Mathri.Registry.Base
public import Mathri.Special.F32.SinAny
public import Mathri.Special.F32.AnyRel
public import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.Special.Sinmx.Real
import Mathri.Special.Sinmx.F32.Ker
import Mathri.F32.Class
import Mathri.F64.Snap
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.Special.F32.AnyLarge

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinmx.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Special.Sinmx Mathri.Special.Sinmx.Data
open Mathri.Special.F32 (SinAny snapIR snapIR_evalM)

variable (S : SinAny)

/-- `x³·U(x²)`, `x` at variable 0. -/
def polyIR : Exp [.f64, .u32, .f32] .f64 :=
  .note (.rem "sin x - x = x^3 U(x^2).") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "u" (.add64 (.mul64 (.add64 (.mul64 (.add64 (.mul64 (.add64 (.mul64 (.add64
      (.mul64 (.f64 wU5) (v# 0)) (.f64 wU4)) (v# 0)) (.f64 wU3)) (v# 0)) (.f64 wU2)) (v# 0))
      (.f64 wU1)) (v# 0)) (.f64 wU0))
  (.mul64 (.mul64 (v# 2) (v# 1)) (v# 0)))

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "sin x - x in binary64 in the current mode.") <|
  .let_ "a" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x40000000#32))
    (.let_ "X" (.ext (v# 1)) (.let_ "r" polyIR
      (.ite (.ult (v# 2) (.word 0x32000000#32)) (F32.rndWIR (v# 0)) (snapIR (v# 0)))))
    (.ite (.ult (v# 0) (.word 0x4b800000#32))
      (.note (.rem "From |x| = 2 on sin x - x does not cancel.") <|
        .let_ "r" (.sub64 (S.call (v# 1)) (.ext (v# 1))) (snapIR (v# 0)))
      (.note (.rem "-x from 2^24 on, where |sin x| is at most an ulp, and for infinities and NaN.")
        (.neg (v# 1)))))

def anyFn : Fn1 := ⟨"mathri_sinmxf_p0_any", anyIR S⟩

/-- One step of Horner's rule. -/
noncomputable def stepM (m : Mode) (p z : Binary64) (w : ℕ) : Binary64 :=
  add64M m (mul64M m p z) (ExecFloat.Binary.ofNatBits w)

/-- `U(z)` in the mode `m`. -/
noncomputable def uM (m : Mode) (z : Binary64) : Binary64 :=
  stepM m (stepM m (stepM m (stepM m (stepM m (ExecFloat.Binary.ofNatBits wU5) z wU4) z wU3)
    z wU2) z wU1) z wU0

/-- `x³·U(x²)` in the mode `m`. -/
noncomputable def polyM (m : Mode) (X : Binary64) : Binary64 :=
  mul64M m (mul64M m X (mul64M m X X)) (uM m (mul64M m X X))

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  if ax.toNat < (0x40000000#32).toNat then
    if ax.toNat < (0x32000000#32).toNat then F32.rndWF (polyM m (extM m x))
    else rndM m (Prim.snapdS (polyM m (extM m x)))
  else if ax.toNat < (0x4b800000#32).toNat then
    rndM m (Prim.snapdS (sub64M m (S.K m x) (extM m x)))
  else -x

theorem anyFn_runM (m : Mode) (x : Binary32) : (anyFn S).runM m x = anyF S m x := by
  unfold anyFn Fn1.runM anyIR anyF polyM uM stepM F32.wordOf
  simp only [polyIR, Exp.evalM, Env.get, F32.rndWIR_evalM, snapIR_evalM, S.evalM, decide_eq_true_eq]
  rfl

/-! ## The polynomial -/

/-- A value within `e` of `V`. -/
private structure Near (v : Binary64) (V e : ℝ) : Prop where
  fin : Fin64 v
  err : |val v - V| ≤ e

private theorem big : (2 : ℝ) ^ 10 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 10 ≤ 2 ^ (10 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem rounding {r z : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ 10) :
    |r - z| ≤ 1 / 2 ^ 48 := by
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 60 = 2 * 2 ^ (-61 : ℤ) by norm_num]
    linarith only [this]
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  rw [u2] at h
  have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have c : (1 : ℝ) / 2 ^ 52 * 10 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 48 := by norm_num
  linarith only [h, hη, this, c]

private theorem near_word {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Near (ExecFloat.Binary.ofNatBits w) (q : ℝ) 0 := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [show val (ExecFloat.Binary.ofNatBits w : Binary64) = _ from v, sub_self,
    abs_zero]⟩

private theorem step (m : Mode) {p z : Binary64} {P Z c e : ℝ} {w : ℕ}
    (hp : Near p P e) (hz : Near z Z (1 / 2 ^ 48))
    (hc : Near (ExecFloat.Binary.ofNatBits w) c 0) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 30)
    (bP : |P| ≤ 1 / 2) (bZ : |Z| ≤ 4) (bc : |c| ≤ 1 / 4) :
    Near (stepM m p z w) (P * Z + c) (5 * e + 1 / 2 ^ 46) ∧
      |P * Z + c| ≤ |P| * 4 + |c| := by
  have bpv : |val p| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val p) P
    have c' : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 := by norm_num
    linarith only [this, hp.err, e1, bP, c']
  have bzv : |val z| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val z) Z
    have c' : (1 : ℝ) / 2 ^ 48 ≤ 1 := by norm_num
    linarith only [this, hz.err, bZ, c']
  have cv : val (ExecFloat.Binary.ofNatBits w : Binary64) = c :=
    sub_eq_zero.1 (abs_nonpos_iff.1 hc.err)
  have bm : |val p * val z| ≤ 5 := by
    rw [abs_mul]
    exact (mul_le_mul bpv bzv (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h5 : (5 : ℝ) ≤ 2 ^ 10 := by norm_num
  obtain ⟨f1, m1⟩ := mulM_err m hp.fin hz.fin (bm.trans (h5.trans big))
  have r1 := rounding m1 (bm.trans (by norm_num))
  change Fin64 (mul64M m p z) at f1
  change |val (mul64M m p z) - val p * val z| ≤ _ at r1
  have bm' : |val (mul64M m p z)| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m p z)) (val p * val z)
    have c' : (1 : ℝ) / 2 ^ 48 ≤ 1 := by norm_num
    linarith only [this, r1, bm, c']
  have bs : |val (mul64M m p z) + val (ExecFloat.Binary.ofNatBits w : Binary64)| ≤ 7 := by
    rw [cv]
    have := abs_add_le (val (mul64M m p z)) c
    linarith only [this, bm', bc]
  have h7 : (7 : ℝ) ≤ 2 ^ 10 := by norm_num
  obtain ⟨f2, m2⟩ := addM_err m f1 hc.fin (bs.trans (h7.trans big))
  have r2 := rounding m2 (bs.trans (by norm_num))
  rw [cv] at r2
  have prod : |val p * val z - P * Z| ≤ 5 * e + 1 / 2 ^ 48 := by
    rw [show val p * val z - P * Z = (val p - P) * val z + P * (val z - Z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul hp.err bzv (abs_nonneg _) e0
    have t2 := mul_le_mul (bP.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) hz.err (abs_nonneg _)
      zero_le_one
    linarith only [t1, t2]
  refine ⟨⟨f2, ?_⟩, ?_⟩
  · have g1 := abs_sub_le (val (stepM m p z w)) (val (mul64M m p z) + c) (P * Z + c)
    rw [add_sub_add_right_eq_sub] at g1
    have g2 := abs_sub_le (val (mul64M m p z)) (val p * val z) (P * Z)
    change |val (stepM m p z w) - (val (mul64M m p z) + c)| ≤ _ at r2
    have k : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 48 + 1 / 2 ^ 48 ≤ 1 / 2 ^ 46 := by norm_num
    linarith only [g1, g2, r1, r2, prod, k]
  · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bZ (abs_nonneg _)

/-- `U(z)` within `2^-35` of `polyU`. -/
private theorem u_near (m : Mode) {z : Binary64} {Z : ℝ} (hz : Near z Z (1 / 2 ^ 48))
    (bZ : |Z| ≤ 4) : Near (uM m z) (polyU Z) (1 / 2 ^ 34) := by
  have c0 := near_word qU0_ok
  have c1 := near_word qU1_ok
  have c2 := near_word qU2_ok
  have c3 := near_word qU3_ok
  have c4 := near_word qU4_ok
  have c5 := near_word qU5_ok
  have b0 : |(qU0 : ℝ)| ≤ 17 / 100 := by unfold qU0; norm_num [abs_le]
  have b1 : |(qU1 : ℝ)| ≤ 1 / 100 := by unfold qU1; norm_num [abs_le]
  have b2 : |(qU2 : ℝ)| ≤ 1 / 4000 := by unfold qU2; norm_num [abs_le]
  have b3 : |(qU3 : ℝ)| ≤ 1 / 300000 := by unfold qU3; norm_num [abs_le]
  have b4 : |(qU4 : ℝ)| ≤ 1 / 30000000 := by unfold qU4; norm_num [abs_le]
  have b5 : |(qU5 : ℝ)| ≤ 1 / 1000000000 := by unfold qU5; norm_num [abs_le]
  obtain ⟨s1, a1⟩ := step m c5 hz c4 le_rfl (by positivity)
    (b5.trans (by norm_num)) bZ (b4.trans (by norm_num))
  have a1' : |(qU5 : ℝ) * Z + qU4| ≤ 1 / 1000000 := by linarith only [a1, b5, b4]
  obtain ⟨s2, a2⟩ := step m s1 hz c3 (by positivity) (by norm_num)
    (a1'.trans (by norm_num)) bZ (b3.trans (by norm_num))
  have a2' : |((qU5 : ℝ) * Z + qU4) * Z + qU3| ≤ 1 / 100000 := by linarith only [a2, a1', b3]
  obtain ⟨s3, a3⟩ := step m s2 hz c2 (by positivity) (by norm_num)
    (a2'.trans (by norm_num)) bZ (b2.trans (by norm_num))
  have a3' : |(((qU5 : ℝ) * Z + qU4) * Z + qU3) * Z + qU2| ≤ 1 / 1000 := by
    linarith only [a3, a2', b2]
  obtain ⟨s4, a4⟩ := step m s3 hz c1 (by positivity) (by norm_num)
    (a3'.trans (by norm_num)) bZ (b1.trans (by norm_num))
  have a4' : |((((qU5 : ℝ) * Z + qU4) * Z + qU3) * Z + qU2) * Z + qU1| ≤ 2 / 100 := by
    linarith only [a4, a3', b1]
  obtain ⟨s5, -⟩ := step m s4 hz c0 (by positivity) (by norm_num)
    (a4'.trans (by norm_num)) bZ (b0.trans (by norm_num))
  have e : (((((qU5 : ℝ) * Z + qU4) * Z + qU3) * Z + qU2) * Z + qU1) * Z + qU0 = polyU Z := by
    unfold polyU; ring
  rw [e] at s5
  exact ⟨s5.fin, s5.err.trans (by norm_num)⟩

/-- **Below `2`.** -/
private theorem poly_spec (m : Mode) {y : Binary64} {X : ℝ} (hy : Rel y X 0)
    (lo : 1 / 2 ^ 149 ≤ |X|) (hi : |X| ≤ 2) :
    Rel (polyM m y) (sinmxR X) (1 / 2 ^ 26) ∧ |sinmxR X| ≤ 2 ^ 126 := by
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) lo
  have c500 : ∀ w : ℝ, 1 / 2 ^ 480 ≤ |w| → |w| ≤ 2 ^ 20 → Mid w := fun w a b =>
    ⟨le_trans (by norm_num) a, b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have XX : |X * X| = |X| * |X| := abs_mul X X
  have Z4 : |X * X| ≤ 4 := by
    rw [XX]; exact (mul_le_mul hi hi X0.le zero_le_two).trans (by norm_num)
  have Zlo : 1 / 2 ^ 298 ≤ |X * X| := by
    rw [XX]
    exact le_trans (by norm_num) (mul_le_mul lo lo (by positivity) X0.le)
  have z := Rel.mul m (e := 1 / 2 ^ 50) hy hy le_rfl (by positivity) (by positivity)
    (c500 _ (le_trans (by norm_num) Zlo) (Z4.trans (by norm_num))) (by norm_num)
  have zn : Near (mul64M m y y) (X * X) (1 / 2 ^ 48) :=
    ⟨z.fin, z.err.trans ((mul_le_mul_of_nonneg_left Z4 (by positivity)).trans (by norm_num))⟩
  have un := u_near m zn Z4
  have C : |X * (X * X)| = |X| * (X * X) := by rw [abs_mul, abs_of_nonneg (mul_self_nonneg X)]
  have Clo : 1 / 2 ^ 447 ≤ |X * (X * X)| := by
    rw [abs_mul]
    exact le_trans (by norm_num) (mul_le_mul lo Zlo (by positivity) X0.le)
  have Chi : |X * (X * X)| ≤ 8 := by
    rw [abs_mul]; exact (mul_le_mul hi Z4 (abs_nonneg _) zero_le_two).trans (by norm_num)
  have C0 : 0 < |X * (X * X)| := lt_of_lt_of_le (by positivity) Clo
  have cube := Rel.mul m (e := 1 / 2 ^ 48) hy z le_rfl (by positivity) (by norm_num)
    (c500 _ (le_trans (by norm_num) Clo) (Chi.trans (by norm_num))) (by norm_num)
  have hp := Mathri.Special.Sinmx.F32.polyU_sin (r := X) (hi.trans (by norm_num))
  have hc := Mathri.Special.Sinmx.F32.sinmx_cube (r := X) (hi.trans (by norm_num))
  rw [← C] at hp hc
  set C3 := X * (X * X)
  set F := sinmxR X
  set P := polyU (X * X)
  have Fr : |C3 * P - F| ≤ 1 / 2 ^ 27 * |F| := by
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 27)
    have k := mul_le_mul_of_nonneg_right
      (show (101 : ℝ) / 100 / 2 ^ 31 ≤ 1 / 2 ^ 27 * (79 / 1000) by norm_num) C0.le
    linarith only [hp, this, k]
  have F2 := abs_sub_abs_le_abs_sub (C3 * P) F
  have F3 := abs_sub_abs_le_abs_sub F (C3 * P)
  rw [abs_sub_comm F] at F3
  have F4 : |F| / 2 ≤ |C3 * P| := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 27 ≤ 1 / 2 by norm_num) (abs_nonneg F)
    linarith only [F3, Fr, this]
  have F5 : |C3 * P| ≤ 2 * |F| := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 27 ≤ 1 by norm_num) (abs_nonneg F)
    linarith only [F2, Fr, this]
  have Plo : 7 / 100 ≤ |P| := by
    have h1 : 7 / 100 * |C3| ≤ |C3 * P| := by
      have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have := mul_le_mul_of_nonneg_right (show (7 : ℝ) / 100 ≤ 79 / 1000 / 1 - 1 / 2 ^ 20 by
        norm_num) C0.le
      have k := mul_le_mul_of_nonneg_right
        (show (101 : ℝ) / 100 / 2 ^ 31 ≤ 1 / 2 ^ 20 by norm_num) C0.le
      have t := abs_sub_abs_le_abs_sub F (C3 * P)
      rw [abs_sub_comm F] at t
      linarith only [t, hp, hc, k, this]
    rw [abs_mul C3 P, mul_comm (7 / 100 : ℝ)] at h1
    exact le_of_mul_le_mul_left h1 C0
  have Phi : |P| ≤ 1 := by
    have h1 := Mathri.Special.Sinmx.Data.polyU_tay (z := X * X) (mul_self_nonneg X)
      ((le_abs_self _).trans (Z4.trans (by norm_num)))
    have Z4' : X * X ≤ 4 := (le_abs_self _).trans Z4
    have Z0 := mul_self_nonneg X
    have b : |P| ≤ 1 := by
      have k : ∀ i : ℕ, 0 ≤ (X * X) ^ i ∧ (X * X) ^ i ≤ 4 ^ i := fun i =>
        ⟨pow_nonneg Z0 i, pow_le_pow_left₀ Z0 Z4' i⟩
      have a1 := k 1
      have a2 := k 2
      have a3 := k 3
      have a4 := k 4
      have a5 := k 5
      norm_num only at a1 a2 a3 a4 a5
      show |polyU (X * X)| ≤ 1
      unfold polyU qU0 qU1 qU2 qU3 qU4 qU5
      push_cast
      rw [abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]
    exact b
  have ur : Rel (uM m (mul64M m y y)) P (1 / 2 ^ 30) := by
    refine ⟨un.fin, un.err.trans ?_⟩
    have := mul_le_mul_of_nonneg_left Plo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 30)
    exact le_trans (by norm_num) this
  have CP : |C3 * P| ≤ 8 := by
    rw [abs_mul]; exact (mul_le_mul Chi Phi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have CPl : 1 / 2 ^ 480 ≤ |C3 * P| := by
    rw [abs_mul]
    exact le_trans (by norm_num) (mul_le_mul Clo Plo (by positivity) C0.le)
  have r := Rel.mul m (e := 1 / 2 ^ 29) cube ur (by positivity) (by norm_num) (by norm_num)
    (c500 _ CPl (CP.trans (by norm_num))) (by norm_num)
  refine ⟨⟨r.fin, ?_⟩, ?_⟩
  · have g := abs_sub_le (val (polyM m y)) (C3 * P) F
    have re : |val (polyM m y) - C3 * P| ≤ 1 / 2 ^ 29 * |C3 * P| := r.err
    have k := mul_le_mul_of_nonneg_left F5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 29)
    have e : (1 : ℝ) / 2 ^ 26 * |F| = 1 / 2 ^ 29 * (2 * |F|) + 1 / 2 ^ 27 * |F| +
        1 / 2 ^ 28 * |F| := by ring
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 28 by positivity) (abs_nonneg F)
    linarith only [g, re, k, Fr, e, this]
  · exact le_trans (show |F| ≤ 16 by linarith only [F4, CP]) (le_trans (by norm_num :
      (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- The size of the function from `2^-27` to `2`. -/
private theorem small_ge {X : ℝ} (lo : 1 / 2 ^ 27 ≤ |X|) (hi : |X| ≤ 2) : 1 / 2 ^ 90 ≤ |sinmxR X| := by
  have hc := Mathri.Special.Sinmx.F32.sinmx_cube (r := X) (hi.trans (by norm_num))
  have h2 := mul_le_mul lo lo (by positivity) (abs_nonneg X)
  have h3 := mul_le_mul lo h2 (by positivity) (abs_nonneg X)
  rw [abs_mul_abs_self] at h3
  have : (1 : ℝ) / 2 ^ 90 ≤ 79 / 1000 * (1 / 2 ^ 27 * (1 / 2 ^ 27 * (1 / 2 ^ 27))) := by norm_num
  linarith only [this, h3, hc]

private theorem small_le {X : ℝ} (hi : |X| ≤ 2) : |sinmxR X| ≤ 2 ^ 40 := by
  have := abs_sub (Real.sin X) X
  have h1 := Real.abs_sin_le_one X
  unfold sinmxR
  norm_num
  linarith only [this, h1, hi]

/-- **From `2` to `2^24`.** -/
private theorem far_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (lo : 2 ≤ |F32.val x|)
    (hi : |F32.val x| ≤ 2 ^ 24) :
    Rel (sub64M m (S.K m x) (extM m x)) (sinmxR (F32.val x)) (1 / 2 ^ 26) ∧
      1 ≤ |sinmxR (F32.val x)| ∧ |sinmxR (F32.val x)| ≤ 2 ^ 40 := by
  obtain ⟨sf, se⟩ := S.spec m hx (le_trans (by norm_num) lo)
  obtain ⟨yf, yv⟩ := extM_spec m hx
  set X := F32.val x with hX
  set s := Real.sin X with hS
  have S1 : |s| ≤ 1 := Real.abs_sin_le_one X
  have F1 : 1 ≤ |sinmxR X| := by
    have := Mathri.Special.Sinmx.sinmx_ge X
    linarith only [this, lo]
  have Fhi : |sinmxR X| ≤ 2 ^ 25 := by
    have := abs_sub s X
    have e : (1 : ℝ) + 2 ^ 24 ≤ 2 ^ 25 := by norm_num
    unfold sinmxR
    rw [← hS]; linarith only [this, S1, hi, e]
  set F := sinmxR X with hF
  have d : |val (S.K m x) - val (extM m x) - F| ≤ 1 / 2 ^ 28 := by
    rw [yv, hF]; unfold sinmxR
    rw [← hS, show val (S.K m x) - X - (s - X) = val (S.K m x) - s by ring]
    exact se.trans (mul_le_of_le_one_right (by positivity) S1)
  have bd : |val (S.K m x) - val (extM m x)| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (val (S.K m x) - val (extM m x)) F
    have c : (1 : ℝ) / 2 ^ 28 ≤ 1 := by norm_num
    linarith only [this, d, c, F1]
  have big : (2 : ℝ) ^ 26 ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ (26 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, v⟩ := subM_err m sf yf (bd.trans (le_trans (by
    have e : (2 : ℝ) * 2 ^ 25 = 2 ^ 26 := by norm_num
    linarith only [Fhi, e]) big))
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 60 = 2 * 2 ^ (-61 : ℤ) by norm_num]
    linarith only [this]
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  rw [u2] at v
  refine ⟨⟨f, ?_⟩, F1, Fhi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have g := abs_sub_le (val (sub64M m (S.K m x) (extM m x)))
    (val (S.K m x) - val (extM m x)) F
  change |val (sub64M m (S.K m x) (extM m x)) - _| ≤ _ at v
  have k := mul_le_mul_of_nonneg_left bd (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have k2 := mul_le_mul_of_nonneg_left F1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 27)
  have c : (1 : ℝ) / 2 ^ 52 * (2 * |F|) ≤ 1 / 2 ^ 28 * |F| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have c2 : (1 : ℝ) / 2 ^ 28 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 27 * 1 := by norm_num
  have e : (1 : ℝ) / 2 ^ 26 * |F| = 1 / 2 ^ 28 * |F| + 1 / 2 ^ 27 * |F| +
      1 / 2 ^ 28 * |F| := by ring
  have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 28 by positivity) (abs_nonneg F)
  linarith only [g, v, k, k2, c, c2, d, hη, e, this]

private theorem isNaN_neg (z : Binary32) :
    ExecFloat.Binary.isNaN (-z) = ExecFloat.Binary.isNaN z := by
  unfold ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_neg, FloatLib.Floats.Formats.BinaryInterchange.Model.isNaN_neg]

/-- Below `2` and from `2^24` on no sine is computed. -/
private theorem anyF_plain (m : Mode) {x : Binary32} (h : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x40000000#32).toNat ∨
    ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat) : anyF S m x = anyF .plain m x := by
  unfold anyF
  rcases h with h | h
  · simp only [h, ite_true]
  · simp only [h, ite_false]

/-- **`sinmxf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 ((anyFn S).runM m) 0 := by
  rw [show (anyFn S).runM m = anyF S m from funext (anyFn_runM S m)]
  have ax : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat
  have c1 : (0x40000000#32).toNat = 0x40000000 := rfl
  have c2 : (0x4b800000#32).toNat = 0x4b800000 := rfl
  have c3 : (0x32000000#32).toNat = 0x32000000 := rfl
  have two : F32.wordAbs32 0x40000000 = 2 := by unfold F32.wordAbs32; norm_num
  have w24 : F32.wordAbs32 0x4b800000 = 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  refine ⟨fun x hx => ?_, by rw [anyF_plain S m (by decide)]; cases m <;> decide +kernel, by rw [anyF_plain S m (by decide)]; cases m <;> decide +kernel,
    by rw [anyF_plain S m (by decide)]; cases m <;> decide +kernel, by rw [anyF_plain S m (by decide)]; cases m <;> decide +kernel, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    have c24 := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
    have c22 := F32.word_cmp32 hx (c := 0x40000000) (by norm_num)
    rw [w24] at c24
    rw [two] at c22
    by_cases h0 : F32.val x = 0
    · have w0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
      have := F32.bits32_lt x
      have z0 : sinmxR 0 = 0 := by unfold sinmxR; rw [Real.sin_zero, sub_zero]
      have key : ∀ w : ℕ, w = 0 ∨ w = 0x80000000 →
          F32.Fin32 (anyF S m (ExecFloat.Binary.ofNatBits w)) ∧
            F32.val (anyF S m (ExecFloat.Binary.ofNatBits w)) = 0 := by
        have zz : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 :=
          F32.zero_of_magword (by decide)
        have nz : F32.Fin32 Mathri.Rsqrt.nzero32 ∧ F32.val Mathri.Rsqrt.nzero32 = 0 :=
          F32.zero_of_magword (by decide)
        rintro w (rfl | rfl)
        · rw [anyF_plain S m (by decide), show anyF .plain m (ExecFloat.Binary.ofNatBits 0) = Mathri.Rsqrt.nzero32 by
            cases m <;> decide +kernel]
          exact nz
        · rw [anyF_plain S m (by decide), show anyF .plain m (ExecFloat.Binary.ofNatBits 0x80000000) = F32.zero32 by
            cases m <;> decide +kernel]
          exact zz
      have e : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
        (ExecFloat.Binary.ofNatBits_toNatBits x).symm
      obtain ⟨f, v⟩ := key (ExecFloat.Binary.toNatBits x) (by omega)
      rw [← e] at f v
      refine ⟨f, ?_⟩
      rw [v, h0, z0, sub_zero, abs_zero]
      have := F32.ulp_ge 0; rw [abs_zero, mul_zero] at this; exact this
    unfold anyF
    simp only [ax, c1, c2, c3]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40000000
    · rw [ite_eq_left h1]
      obtain ⟨yf, yv⟩ := extM_spec m hx
      obtain ⟨r, b⟩ := poly_spec m (.exact yf yv) (abs_lo hx h0) (c22.1 h1).le
      split_ifs with h3
      · exact r.faithful (by norm_num) b
      have c0 := F32.word_cmp32 hx (c := 0x32000000) (by norm_num)
      rw [show F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 by unfold F32.wordAbs32; norm_num] at c0
      have a0 : 1 / 2 ^ 27 ≤ |F32.val x| := by
        rcases (not_lt.1 h3).lt_or_eq with h | h
        · exact (c0.2.2 h).le
        · exact (c0.2.1 h.symm).ge
      exact snap_faithful m r.fin (small_ge a0 (c22.1 h1).le) (small_le (c22.1 h1).le) r.err
    rw [ite_eq_right h1]
    have lo : 2 ≤ |F32.val x| := by
      rcases (not_lt.1 h1).lt_or_eq with h | h
      · exact (c22.2.2 h).le
      · exact (c22.2.1 h.symm).ge
    split_ifs with h2
    · obtain ⟨r, a, b⟩ := far_spec S m hx lo (c24.1 h2).le
      exact snap_faithful m r.fin (le_trans (by norm_num) a) b r.err
    · have a4 : (2 : ℝ) ^ 24 ≤ |F32.val x| := by
        rcases (not_lt.1 h2).lt_or_eq with h | h
        · exact (c24.2.2 h).le
        · exact (c24.2.1 h.symm).ge
      refine ⟨F32.neg_fin hx, ?_⟩
      rw [F32.val_neg hx, show -F32.val x - sinmxR (F32.val x) = -Real.sin (F32.val x) by
        unfold sinmxR; ring, abs_neg]
      have h23 := F32.ulp_ge_pow (v := sinmxR (F32.val x)) (E := 23) (by
        have := Mathri.Special.Sinmx.sinmx_ge (F32.val x)
        norm_num at a4 ⊢; linarith only [this, a4])
      norm_num at h23
      exact (Real.abs_sin_le_one _).trans h23
  · have h := F32.nan_ax hx
    rw [ax, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    unfold anyF
    simp only [ax, c1, c2,
      ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40000000 by omega),
      ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 by omega), isNaN_neg]
    exact hx

/-! ## The registrations -/

open Mathri.Registry

/-- `anyFn` as a `p0` program, `thm` the name of this. -/
def cert (thm : String) : Certified32 :=
  ⟨anyFn S, 0, thm, (funext (anyFn S).runM_nearest : (anyFn S).runM .nearest = (anyFn S).run) ▸ anyFn_spec S .nearest⟩

/-- With FMA. -/
def certified : Certified32 := cert .fma "Mathri.Special.Sinmx.F32.P0.Any.certified"

/-- Without. -/
def noFma : Certified32 := cert .plain "Mathri.Special.Sinmx.F32.P0.Any.noFma"

/-- `cert` keeps its promise in every mode. -/
def any (thm thm' : String) : AnyMode32 where
  F := Sinmx.sinmxf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Sinmx.ofSinmxf (cert S thm)
  anyMode := anyFn_spec S
  theorem_ := thm'

theorem certified_any (m : Mode) : Spec32 (certified.fn.runM m) 0 := anyFn_spec .fma m

theorem noFma_any (m : Mode) : Spec32 (noFma.fn.runM m) 0 := anyFn_spec .plain m

/-- `mathri_sinmxf_p0_any` in every mode, with FMA. -/
def alt : AnyMode32 := any .fma certified.theorem_ "Mathri.Special.Sinmx.F32.P0.Any.certified_any"

/-- The same without FMA. -/
def altNf : AnyMode32 := any .plain noFma.theorem_ "Mathri.Special.Sinmx.F32.P0.Any.noFma_any"

/-- `mathri_sinmxf_p0`, `alt` outside round-to-nearest. -/
def altP0 : AltMode32 :=
  alt.alt (Sinmx.ofSinmxf Gen.p0) rfl "Mathri.Special.Sinmx.F32.P0.Any.altP0"

/-- The same without FMA. -/
def altP0NoFma : AltMode32 :=
  altNf.alt (Sinmx.ofSinmxf Gen.p0NoFma) rfl "Mathri.Special.Sinmx.F32.P0.Any.altP0NoFma"

end Mathri.Special.Sinmx.F32.P0.Any
