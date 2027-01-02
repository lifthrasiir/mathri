/-
`s = √((x - 1)(x + 1))` in the caller's rounding mode for a finite binary32 `|x| > 1`, within `2^-49` of
`√(x² - 1)`, and the models and programs of the kernels of `mathri_asecf_in` that start from it
(`Mathri.Special.Asec.F32.IN.AnyKer`).
-/
module

public import Mathri.Special.Asec.Spec
public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.Atan.F64.AnyMode.NoFma.Fn
import Mathri.F64.ModeSqrt
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Special.Asec.F32.IN.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Asec FloatLib.Floats
open _root_.Real
open Mathri.Atan (amHL anfHL amHLCall anfHLCall amHLCall_evalM anfHLCall_evalM)

set_option exponentiation.threshold 2000

def wOne64 : ℕ := 0x3ff0000000000000

/-! ## The kernel -/

/-- `√((x - 1)(x + 1))`. -/
noncomputable def sF (m : IR.Mode) (x : Binary32) : Binary64 :=
  let a := F64.extM m x
  ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub a (f64w wOne64) m)
    (ExecFloat.Binary.add a (f64w wOne64) m) m) m

/-- The model, with `hl` the arctangent. -/
noncomputable def kerF (hl : IR.Mode → Binary64 → Binary64 × Binary64) (m : IR.Mode) (x : Binary32) :
    Binary64 :=
  let r := hl m (sF m x)
  let v := ExecFloat.Binary.add r.1 r.2 m
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat then v
  else ExecFloat.Binary.sub (f64w Mathri.Atan.wPIh) v m

/-- `√((x - 1)(x + 1))` in front of a body, in the context `[ux, x]`. -/
def sIR (body : Exp [.f64, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .note (.rem "asec x = arctan s, or pi - arctan s for x < 0, with s = sqrt((x - 1)(x + 1)).") <|
  .let_ "s" (.let_ "a" (.ext (v# 1))
    (.sqrt64 (.mul64 (.sub64 (v# 0) (.f64 wOne64)) (.add64 (v# 0) (.f64 wOne64))))) body

/-- The end of the kernel, in the context `[l, h, s, ux, x]`. -/
def finIR : Exp [.f64, .f64, .f64, .u32, .f32] .f64 :=
  .let_ "v" (.add64 (v# 1) (v# 0))
    (.ite (.ult (.bits (v# 5)) (.word 0x80000000#32)) (v# 0) (.sub64 (.f64 Mathri.Atan.wPIh) (v# 0)))

def fmaKIR : Exp [.u32, .f32] .f64 := sIR (amHLCall (v# 0) finIR)

def nofmaKIR : Exp [.u32, .f32] .f64 := sIR (anfHLCall (v# 0) finIR)

theorem fmaKIR_evalM (m : IR.Mode) (ux : BitVec 32) (x : Binary32) :
    fmaKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF amHL m x := by
  simp only [fmaKIR, sIR, finIR, Exp.evalM, Env.get, amHLCall_evalM, decide_eq_true_eq]
  exact Eq.refl _

theorem nofmaKIR_evalM (m : IR.Mode) (ux : BitVec 32) (x : Binary32) :
    nofmaKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF anfHL m x := by
  simp only [nofmaKIR, sIR, finIR, Exp.evalM, Env.get, anfHLCall_evalM, decide_eq_true_eq]
  exact Eq.refl _

/-! ## The error -/

theorem rnd {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 900 ≤ |z|) :
    |y - z| ≤ 1 / 2 ^ 51 * |z| := by
  have h1 : 2 * η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := by unfold η; norm_num
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [hu] at h
  have n := abs_nonneg z
  generalize η = H at *
  linarith only [h, h2, n]

theorem big {v : ℝ} (h : |v| ≤ 2 ^ 300) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 300 = 2 ^ (300 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- One operation on positive numbers: within `2^-51` of its exact value. -/
private theorem op {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (z0 : 0 < z) (hz : 1 / 2 ^ 900 ≤ z) :
    z * (1 - 1 / 2 ^ 51) ≤ y ∧ y ≤ z * (1 + 1 / 2 ^ 51) := by
  have := rnd h (by rwa [abs_of_pos z0])
  rw [abs_of_pos z0, abs_le] at this
  constructor <;> linarith only [this.1, this.2]

/-- `√((x - 1)(x + 1))` for a finite `|x| > 1`. -/
theorem s_spec (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 + 1 / 2 ^ 23 ≤ |F32.val x|) :
    ∃ S : ℝ, S = √(F32.val x ^ 2 - 1) ∧ 1 / 2 ^ 12 ≤ S ∧ S ≤ 2 ^ 128 ∧ Fin64 (sF m x) ∧
      |val (sF m x) - S| ≤ 1 / 2 ^ 49 * S := by
  obtain ⟨zf, zv⟩ := F64.extM_spec m hx
  set X := F32.val x with hX
  have hM : |X| ≤ 2 ^ 128 := by
    have := F32.abs_val_le_max hx
    rw [F32.maxR, F32.posMax_eq] at this
    exact this.trans (by norm_num)
  have one : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
    obtain ⟨o1, o2⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact ⟨o1, o2.trans (by push_cast; norm_num)⟩
  have X2 : 1 + 1 / 2 ^ 22 ≤ X ^ 2 := by
    rw [← sq_abs]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1 2)
    norm_num
  set T := X ^ 2 - 1 with hT
  have T1 : 1 / 2 ^ 22 ≤ T := by rw [hT]; linarith only [X2]
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) T1
  -- the two factors, of the sign of `X`
  obtain ⟨s, s1, hs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |X| = s * X := by
    rcases le_total 0 X with h | h
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩
  set a := F64.extM m x with ha
  have z1 : |val a - val (f64w wOne64)| ≤ 2 ^ 300 := by
    rw [zv, one.2]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    exact (add_le_add hM le_rfl).trans (by norm_num)
  have z2 : |val a + val (f64w wOne64)| ≤ 2 ^ 300 := by
    rw [zv, one.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    exact (add_le_add hM le_rfl).trans (by norm_num)
  obtain ⟨pf, pe⟩ := subM_err (m := m) zf one.1 (big z1)
  obtain ⟨qf, qe⟩ := addM_err (m := m) zf one.1 (big z2)
  rw [zv, one.2] at pe qe
  set p := ExecFloat.Binary.sub a (f64w wOne64) m
  set q := ExecFloat.Binary.add a (f64w wOne64) m
  have l1 : 1 / 2 ^ 900 ≤ |X - 1| := by
    have := abs_sub_abs_le_abs_sub X 1
    rw [abs_one] at this
    have n : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 23 := by norm_num
    linarith only [this, h1, n]
  have l2 : 1 / 2 ^ 900 ≤ |X + 1| := by
    have := abs_sub_abs_le_abs_sub X (-1)
    rw [abs_neg, abs_one, sub_neg_eq_add] at this
    have n : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 23 := by norm_num
    linarith only [this, h1, n]
  have pr := rnd pe l1
  have qr := rnd qe l2
  have pq : |val p * val q - T| ≤ 5 / 2 ^ 52 * T := by
    have e : val p * val q - T = (val p - (X - 1)) * val q + (X - 1) * (val q - (X + 1)) := by
      rw [hT]; ring
    have hqb : |val q| ≤ (1 + 1 / 2 ^ 51) * |X + 1| := by
      have := abs_sub_abs_le_abs_sub (val q) (X + 1)
      linarith only [this, qr]
    have eT : |X - 1| * |X + 1| = T := by
      rw [← abs_mul, show (X - 1) * (X + 1) = T by rw [hT]; ring, abs_of_pos T0]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul pr hqb (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_left qr (abs_nonneg (X - 1))
    have e1 : 1 / 2 ^ 51 * |X - 1| * ((1 + 1 / 2 ^ 51) * |X + 1|) =
        (1 / 2 ^ 51 * (1 + 1 / 2 ^ 51)) * T := by rw [← eT]; ring
    have e2 : |X - 1| * (1 / 2 ^ 51 * |X + 1|) = 1 / 2 ^ 51 * T := by rw [← eT]; ring
    refine (add_le_add (m1.trans_eq e1) (m2.trans_eq e2)).trans ?_
    rw [← add_mul, show 5 / 2 ^ 52 * T = (5 / 2 ^ 52) * T from rfl]
    exact mul_le_mul_of_nonneg_right (by norm_num) T0.le
  obtain ⟨pq1, pq2⟩ := abs_le.1 pq
  have P0 : 0 < val p * val q := by linarith only [pq1, T0]
  have PU : val p * val q ≤ 2 ^ 257 := by
    have : T ≤ 2 ^ 256 := by
      have := pow_le_pow_left₀ (abs_nonneg X) hM 2
      rw [sq_abs, ← pow_mul] at this
      norm_num only at this
      rw [hT]; linarith only [this]
    have e : (2 : ℝ) ^ 257 = 2 * 2 ^ 256 := by norm_num
    linarith only [pq2, this, e, T0]
  obtain ⟨mf, me⟩ := mulM_err (m := m) pf qf (big (by
    rw [abs_of_pos P0]; exact PU.trans (by norm_num)))
  have PL : 1 / 2 ^ 23 ≤ val p * val q := by
    have : (1 : ℝ) / 2 ^ 23 * 2 = 1 / 2 ^ 22 := by norm_num
    linarith only [pq1, T1, this]
  obtain ⟨r1, r2⟩ := op me P0 (le_trans (by norm_num) PL)
  set w := ExecFloat.Binary.mul p q m
  have wn : |val w - T| ≤ 1 / 2 ^ 49 * T := by
    rw [abs_le]; constructor <;> linarith only [r1, r2, pq1, pq2, T0]
  obtain ⟨w1, w2⟩ := abs_le.1 wn
  have W0 : 0 < val w := by linarith only [w1, T0]
  obtain ⟨rf, re⟩ := sqrtM_err m mf W0.le
  set S := √T with hS
  have S0 : 0 < S := Real.sqrt_pos.2 T0
  have SS : S ^ 2 = T := Real.sq_sqrt T0.le
  have SL : 1 / 2 ^ 12 ≤ S := by
    rw [hS]; refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) T1)
  have SU : S ≤ 2 ^ 128 := by
    rw [hS, Real.sqrt_le_left (by positivity), hT, ← pow_mul, ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg X) hM 2
    rw [← pow_mul] at this
    linarith only [this]
  have near : |√(val w) - S| ≤ 1 / 2 ^ 49 * S := by
    have r0 := Real.sqrt_nonneg (val w)
    have e : (√(val w) - S) * (√(val w) + S) = val w - T := by
      have := Real.sq_sqrt W0.le
      rw [← SS]; linear_combination this
    have h := congrArg abs e
    rw [abs_mul, abs_of_pos (by linarith only [r0, S0] : 0 < √(val w) + S)] at h
    have h2 : |√(val w) - S| * S ≤ 1 / 2 ^ 49 * S * S := by
      have := mul_le_mul_of_nonneg_left (by linarith only [r0] : S ≤ √(val w) + S) (abs_nonneg (√(val w) - S))
      rw [h] at this
      refine this.trans (wn.trans_eq ?_)
      rw [← SS]; ring
    exact le_of_mul_le_mul_right h2 S0
  obtain ⟨n1, n2⟩ := abs_le.1 near
  have R0 : 0 < √(val w) := Real.sqrt_pos.2 W0
  have RL : 1 / 2 ^ 900 ≤ |√(val w)| := by
    rw [abs_of_pos R0]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 13 := by norm_num
    have e : (1 : ℝ) / 2 ^ 13 = 1 / 2 ^ 12 / 2 := by norm_num
    linarith only [this, e, n1, SL, S0]
  have rr := rnd re RL
  rw [abs_of_pos R0] at rr
  refine ⟨S, rfl, SL, SU, rf, ?_⟩
  change |val (ExecFloat.Binary.sqrt w m) - S| ≤ 1 / 2 ^ 49 * S
  obtain ⟨o1, o2⟩ := abs_le.1 rr
  have near' : |√(val w) - S| ≤ 5 / 2 ^ 52 * S := by
    have r0 := Real.sqrt_nonneg (val w)
    have e : (√(val w) - S) * (√(val w) + S) = val w - T := by
      have := Real.sq_sqrt W0.le
      rw [← SS]; linear_combination this
    have h := congrArg abs e
    rw [abs_mul, abs_of_pos (by linarith only [r0, S0] : 0 < √(val w) + S)] at h
    have h2 : |√(val w) - S| * ((2 - 1 / 2 ^ 49) * S) ≤ 1 / 2 ^ 49 * S * S := by
      have := mul_le_mul_of_nonneg_left
        (by linarith only [n1] : (2 - 1 / 2 ^ 49) * S ≤ √(val w) + S) (abs_nonneg (√(val w) - S))
      rw [h] at this
      refine this.trans (wn.trans_eq ?_)
      rw [← SS]; ring
    have h3 : |√(val w) - S| * (2 - 1 / 2 ^ 49) ≤ 1 / 2 ^ 49 * S := by
      refine le_of_mul_le_mul_right ?_ S0
      rw [mul_assoc]; exact h2
    have h4 := mul_le_mul_of_nonneg_left
      (by norm_num : (8 : ℝ) / 5 ≤ 2 - 1 / 2 ^ 49) (abs_nonneg (√(val w) - S))
    have e' : (1 : ℝ) / 2 ^ 49 * S = 8 / 5 * (5 / 2 ^ 52 * S) := by ring
    linarith only [h3, h4, e']
  have t := abs_sub_le (val (ExecFloat.Binary.sqrt w m)) (√(val w)) S
  have r3 : √(val w) ≤ 5 / 4 * S := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1 / 4) S0.le
    linarith only [n2, this]
  have n' := mul_le_mul_of_nonneg_right
    (by norm_num : (5 : ℝ) / 4 / 2 ^ 51 + 5 / 2 ^ 52 ≤ 1 / 2 ^ 49) S0.le
  linarith only [t, rr, near', r3, n']

end Mathri.Special.Asec.F32.IN.AnyMode
