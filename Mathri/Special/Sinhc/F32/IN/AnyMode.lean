/-
`mathri_sinhcf_in` of the caller's rounding mode (`Mathri.TryIn`), with FMA (`sinhcfTryIn`) and without any
(`sinhcfTryInNoFma`): in every mode its ends are right or NaN, and then the program of round-to-nearest
(`Mathri.Special.Sinhc.F32.IN.Gen`) takes the argument. With `a = x` and `E ≈ e^a` the ends are cut from the
word of

    sinh x/x = (E² - 1)/((a + a)·E)        2^-6 ≤ |x| < 93

and below, down to `2^-12`, from that of `1 + x²/6 + x⁴/120` (`Mathri.F32.cutFn`). Without FMA `E` is
`Mathri.Exp.expE` of `x`; with FMA it is, for `|x| < 88`, the kernel of `mathri_expf_cr` on `a = |x|`
(`Mathri.Exp.Tab.kF`), and `expE` above. Below `2^-12` and from the overflow threshold on the ends are
constant words. The kernels are within `2^-41`, with no axiom: one input in `2^15` runs the program of
round-to-nearest for the test, as do `±∞`, NaN and the `x` from 93 up to the overflow threshold.
-/
module

public import Mathri.Special.F32.CutTry
public import Mathri.Special.Sinhc.Promise
public import Mathri.Special.Sinhc.F32.IN.Fn
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Exp.F32.CR.TabSpec
import Mathri.Special.Sinhc.F32.Fn
import Mathri.Special.Sinhc.Real
import Mathri.Special.F32.WideCR
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F32.Class
import Mathri.F32.EndsX
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Sinhc.F32.IN

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutTryIR cutF cutFn endsW endsWIR)
open Mathri.Exp (expE expEIR)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-! ## The kernels -/

def wOne64 : ℕ := 0x3ff0000000000000
def wNeg1 : ℕ := 0xbff0000000000000

/-- `1/6` and `1/120`. -/
def wC2 : ℕ := 0x3fc5555555555555
def wC4 : ℕ := 0x3f81111111111111

/-- `(E² - 1)/((a + a)·E)` from `n = E² - 1`. -/
noncomputable def quotF (m : IR.Mode) (n E a : Binary64) : Binary64 :=
  ExecFloat.Binary.div n (ExecFloat.Binary.mul (ExecFloat.Binary.add a a m) E m) m

/-- The kernel of `expE`. -/
noncomputable def expK (m : IR.Mode) (x : Binary32) : Binary64 :=
  quotF m (ExecFloat.Binary.sub (ExecFloat.Binary.mul (expE T512 m (extM m x)) (expE T512 m (extM m x)) m)
    (f64w wOne64) m) (expE T512 m (extM m x)) (extM m x)

/-- The kernel of `expf` at `|x|`, with FMA. -/
noncomputable def tabK (m : IR.Mode) (x : Binary32) : Binary64 :=
  quotF m (ExecFloat.Binary.fma (Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x))
      (Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x)) (f64w wNeg1) m)
    (Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs x))

/-- `1 + z·(c₂ + z·c₄)`, `z = x²`. -/
noncomputable def polyK (m : IR.Mode) (x : Binary32) : Binary64 :=
  let z := ExecFloat.Binary.mul (extM m x) (extM m x) m
  ExecFloat.Binary.add (f64w wOne64)
    (ExecFloat.Binary.mul z (ExecFloat.Binary.add (f64w wC2) (ExecFloat.Binary.mul z (f64w wC4) m) m) m) m

/-- `polyK` with FMA. -/
noncomputable def polyKF (m : IR.Mode) (x : Binary32) : Binary64 :=
  let z := ExecFloat.Binary.mul (extM m x) (extM m x) m
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (f64w wC4) (f64w wC2) m) (f64w wOne64) m

def expKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "sinh x/x = (E^2 - 1)/(2xE) with E about e^x.") <|
    .let_ "a" (.ext (v# 1))
    (.let_ "E" (expEIR T512)
    (.div64 (.sub64 (.mul64 (v# 0) (v# 0)) (.f64 wOne64)) (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))))

def tabKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "sinh a/a = (E^2 - 1)/(2aE) with a = |x| and E about e^a, the kernel of expf.") <|
    .let_ "E" Mathri.Sinh.Tab.expIR
    (.let_ "a" (.ext (.abs (v# 2)))
    (.div64 (.fma64 (v# 1) (v# 1) (.f64 wNeg1)) (.mul64 (.add64 (v# 0) (v# 0)) (v# 1))))

def polyKIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Small |x|: 1 + z*(1/6 + z/120), z = x^2.") <|
    .let_ "a" (.ext (v# 1))
    (.let_ "z" (.mul64 (v# 0) (v# 0))
    (.add64 (.f64 wOne64) (.mul64 (v# 0) (.add64 (.f64 wC2) (.mul64 (v# 0) (.f64 wC4))))))

def polyKFIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Small |x|: 1 + z*(1/6 + z/120), z = x^2.") <|
    .let_ "a" (.ext (v# 1))
    (.let_ "z" (.mul64 (v# 0) (v# 0))
    (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wC4) (.f64 wC2)) (.f64 wOne64)))

section
variable (m : IR.Mode) (ux : BitVec 32) (x : Binary32)

theorem expKIR_evalM : expKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    expK m x := by
  simp only [expKIR, Exp.evalM, Env.get, Mathri.Exp.expEIR_evalM]
  rfl

theorem tabKIR_evalM : tabKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    tabK m x := by
  have e : Mathri.Sinh.Tab.expIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x) :=
    Mathri.Exp.Tab.kIR_evalM m ux (ExecFloat.Binary.abs x)
  simp only [tabKIR, Exp.evalM, Env.get, e]
  rfl

theorem polyKIR_evalM : polyKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    polyK m x := (rfl)

theorem polyKFIR_evalM : polyKFIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
    polyKF m x := (rfl)

end

/-! ## The constant words -/

/-- Below `2^-12` and from the overflow threshold to `∞` the ends are words; elsewhere NaN. The context is
`[ux, x]`. -/
def restIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32)) tinyIR
  (.ite (.ult (.isub (v# 0) (.word 0x42bbeaee#32)) (.word 0x3cc41512#32))
    (endsWIR 0x7f7fffff#32 0x7f800000#32) nanEndsIR))

/-- Its model. -/
def restF (x : Binary32) : Binary32 × Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    ((tinyF (F32.wordOf x)).1, (tinyF (F32.wordOf x)).2.1)
  else if ((F32.wordOf x &&& 0x7fffffff#32) - 0x42bbeaee#32).toNat < (0x3cc41512#32).toNat then
    (ExecFloat.Binary.ofNatBits (0x7f7fffff#32).toNat, ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat)
  else nanEnds

theorem restIR_evalM (m : IR.Mode) (x : Binary32) :
    restIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((restF x).1, (restF x).2, ()) := by
  have e : F32.wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  unfold restIR restF tinyIR tinyF endsWIR endsW
  rw [e]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, nanEndsIR, nanEnds]
  split_ifs <;> rfl

theorem restF_spec (x : Binary32) : NaNOr (fun _ => True) sinhcR x (restF x) := by
  have hw := F32.bits32_lt x
  have ax : (F32.wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  unfold restF
  split_ifs with h1 h2
  · rw [ax, show (0x39800000#32).toNat = 0x39800000 from rfl] at h1
    have hx : F32.Fin32 x := F32.fin_of_magword (h1.trans (by norm_num))
    have hv := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h1
    rw [show F32.wordAbs32 0x39800000 = 1 / 4096 by unfold F32.wordAbs32; norm_num] at hv
    exact Or.inr ⟨hx, trivial, tiny_enclX hx hv⟩
  · rw [BitVec.toNat_sub, ax, show (0x42bbeaee#32).toNat = 0x42bbeaee from rfl,
      show (0x3cc41512#32).toNat = 0x3cc41512 from rfl] at h2
    have a : 0x42bbeaee ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
    have hx : F32.Fin32 x := F32.fin_of_magword b
    exact Or.inr ⟨hx, trivial, F32.enclX_big (big_ge hx (not_lt.2 a))⟩
  · exact F32.nanOr_nan _ _ _

/-! ## The programs -/

def polyR : Range := ⟨0x39800000, 0x3c800000, 0⟩
def tabR : Range := ⟨0x3c800000, 0x42b00000, 0⟩
def bigR : Range := ⟨0x42b00000, 0x42ba0000, 0⟩
def mainR : Range := ⟨0x3c800000, 0x42ba0000, 0⟩

/-- The kernels' errors, in last places of a binary64 number. -/
def wT : BitVec 32 := 8192#32

/-- With FMA. -/
def fmaFn : Fn1I :=
  cutFn tabR wT tabKIR (cutTryIR polyR wT polyKFIR (cutTryIR bigR wT expKIR restIR)) "mathri_sinhcf_in"

/-- Without FMA. -/
def noFmaFn : Fn1I := cutFn mainR wT expKIR (cutTryIR polyR wT polyKIR restIR) "mathri_sinhcf_in"

/-! ## Errors -/

private theorem one_val : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, e.trans (by push_cast; norm_num)⟩

private theorem neg1_val : Fin64 (f64w wNeg1) ∧ val (f64w wNeg1) = -1 := by
  obtain ⟨f, e⟩ := of_decodes (w := wNeg1) (q := -1) (by decide +kernel)
  exact ⟨f, e.trans (by push_cast; norm_num)⟩

private theorem c2_val : Fin64 (f64w wC2) ∧ val (f64w wC2) = 6004799503160661 / 36028797018963968 := by
  obtain ⟨f, e⟩ := of_decodes (w := wC2) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  exact ⟨f, e.trans (by push_cast; norm_num)⟩

private theorem c4_val : Fin64 (f64w wC4) ∧ val (f64w wC4) = 4803839602528529 / 576460752303423488 := by
  obtain ⟨f, e⟩ := of_decodes (w := wC4) (q := 4803839602528529 / 576460752303423488) (by decide +kernel)
  exact ⟨f, e.trans (by push_cast; norm_num)⟩

/-! ### Real facts -/

/-- `e^y` for `|y| ≤ 93`. -/
private theorem exp_bounds {y : ℝ} (h : |y| ≤ 93) : 1 / 2 ^ 140 ≤ Real.exp y ∧ Real.exp y ≤ 2 ^ 140 := by
  have e93 : Real.exp 93 ≤ 2 ^ 140 := by
    rw [show (93 : ℝ) = (93 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 93).trans (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 h
  refine ⟨?_, (Real.exp_le_exp.2 b).trans e93⟩
  have := (Real.exp_le_exp.2 (show -y ≤ 93 by linarith only [a])).trans e93
  rw [Real.exp_neg] at this
  have := inv_anti₀ (inv_pos.2 (Real.exp_pos y)) this
  rwa [inv_inv, ← one_div] at this

/-- `e^2y - 1` does not cancel for `|y| ≥ 2^-6`. -/
private theorem sq_gap {y : ℝ} (h : 1 / 64 ≤ |y|) : Real.exp y ^ 2 ≤ 33 * |Real.exp y ^ 2 - 1| := by
  have e : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [sq, ← Real.exp_add, two_mul]
  rw [e]
  have p := Real.exp_pos (2 * y)
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have k := Real.add_one_le_exp (2 * y)
    rw [abs_of_nonneg (by linarith only [k, h0])]
    linarith only [k, h]
  · rw [abs_of_neg h0] at h
    have k := Real.add_one_le_exp (-(2 * y))
    rw [Real.exp_neg] at k
    have k2 := mul_le_mul_of_nonneg_left k p.le
    rw [mul_inv_cancel₀ p.ne'] at k2
    have k3 : Real.exp (2 * y) * (1 / 32) ≤ Real.exp (2 * y) * (-(2 * y)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h]) p.le
    rw [abs_of_neg (by linarith only [k2, k3, p])]
    linarith only [k2, k3]

/-- `sinhc` is at most `2^127` up to 93. -/
private theorem sinhc_le {v : ℝ} (h : |v| ≤ 93) : sinhcR v ≤ 2 ^ 127 := by
  rw [← sinhcR_abs]
  set a := |v| with ha
  by_cases a0 : a = 0
  · rw [a0, sinhcR, ite_eq_left rfl]; exact one_le_pow₀ (by norm_num)
  have ap : 0 < a := lt_of_le_of_ne (abs_nonneg _) (Ne.symm a0)
  rw [sinhcR_of_ne a0, div_le_iff₀ ap, Real.sinh_eq]
  have en := Real.exp_pos (-a)
  have e1 := Real.exp_one_lt_d9.le
  have pw : ∀ n : ℕ, Real.exp n ≤ 2.7182818286 ^ n := fun n => by
    rw [show (n : ℝ) = n * 1 by rw [mul_one], Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e1 n
  rcases le_or_gt a 88 with h88 | h88
  · -- `sinh a ≤ a·e^a`
    have k : Real.exp a - Real.exp (-a) ≤ 2 * a * Real.exp a := by
      have k0 := Real.add_one_le_exp (-(2 * a))
      have k1 := mul_le_mul_of_nonneg_left k0 (Real.exp_pos a).le
      rw [← Real.exp_add, show a + -(2 * a) = -a by ring] at k1
      linarith only [k1]
    have b : Real.exp a ≤ 2 ^ 127 :=
      (Real.exp_le_exp.2 h88).trans ((pw 88).trans (by norm_num))
    have := mul_le_mul_of_nonneg_right b ap.le
    linarith only [k, this]
  · have b : Real.exp a ≤ 2 ^ 127 * 176 :=
      (Real.exp_le_exp.2 h).trans ((pw 93).trans (by norm_num))
    have := mul_le_mul_of_nonneg_left h88.le (by positivity : (0 : ℝ) ≤ 2 ^ 127)
    have P : (0 : ℝ) < 2 ^ 127 := by positivity
    generalize (2 : ℝ) ^ 127 = Q at *
    linarith only [b, this, en]

/-- The series of `sinhc`, to `x^4`. -/
private theorem sinhc_series {x : ℝ} (x0 : x ≠ 0) (h : |x| ≤ 1 / 64) :
    |sinhcR x - (1 + x ^ 2 / 6 + x ^ 4 / 120)| ≤ 1 / 2 ^ 46 := by
  have b1 := Real.exp_bound (x := x) (h.trans (by norm_num)) (n := 7) (by norm_num)
  have b2 := Real.exp_bound (x := -x) (by rw [abs_neg]; exact h.trans (by norm_num)) (n := 7) (by norm_num)
  rw [abs_neg] at b2
  have ed : ∑ i ∈ Finset.range 7, x ^ i / (i.factorial : ℝ) -
      ∑ i ∈ Finset.range 7, (-x) ^ i / (i.factorial : ℝ) = 2 * (x + x ^ 3 / 6 + x ^ 5 / 120) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  set S1 := ∑ i ∈ Finset.range 7, x ^ i / (i.factorial : ℝ)
  set S2 := ∑ i ∈ Finset.range 7, (-x) ^ i / (i.factorial : ℝ)
  have hc : ((Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ 1 / 4000 := by
    simp [Nat.factorial]; norm_num
  have ax := abs_nonneg x
  have c1 := b1.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg ax 7))
  have c2 := b2.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg ax 7))
  have hs : |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 * (1 / 4000) := by
    have e : Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120) =
        ((Real.exp x - S1) - (Real.exp (-x) - S2)) / 2 := by
      rw [Real.sinh_eq]; linarith only [ed]
    rw [e, abs_div, abs_two]
    have := abs_sub (Real.exp x - S1) (Real.exp (-x) - S2)
    linarith only [this, c1, c2]
  have e : sinhcR x - (1 + x ^ 2 / 6 + x ^ 4 / 120) =
      (Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)) / x := by
    rw [sinhcR_of_ne x0]; field_simp
  rw [e, abs_div, div_le_iff₀ (abs_pos.2 x0)]
  have p6 : |x| ^ 6 ≤ (1 / 64) ^ 6 := pow_le_pow_left₀ ax h 6
  have k : |x| ^ 7 * (1 / 4000) ≤ 1 / 2 ^ 46 * |x| := by
    rw [pow_succ, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right p6 (by norm_num)).trans (by norm_num)) ax
  exact hs.trans k

/-- `y` is within `t` of `X`, relatively. -/
def Near (y : Binary64) (X t : ℝ) : Prop := Fin64 y ∧ |val y - X| ≤ t * |X|

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 900) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- One rounding of `z`, within `a` of `X`, in any mode. -/
private theorem rnd {y z X a b : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : |z - X| ≤ a * |X|)
    (X0 : 1 / 2 ^ 600 ≤ |X|) (a1 : a ≤ 1 / 2 ^ 30) (hb : a + 1 / 2 ^ 50 ≤ b) : |y - X| ≤ b * |X| := by
  have n := abs_nonneg X
  have hz' : |z| ≤ (1 + 1 / 2 ^ 30) * |X| := by
    have := abs_sub_abs_le_abs_sub z X
    have := mul_le_mul_of_nonneg_right a1 n
    linarith only [‹|z| - |X| ≤ |z - X|›, this, hz]
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 60 * |X| := by
    have : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 600) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left X0 (by norm_num))
  rw [hu] at h
  have t := abs_sub_le y z X
  have := mul_le_mul_of_nonneg_right hb n
  generalize η = H at *
  linarith only [h, hz, hz', hη, t, this, n]

/-- A value near `X` is of its size. -/
private theorem size {y X t : ℝ} (h : |y - X| ≤ t * |X|) (t1 : t ≤ 1 / 2) :
    |X| / 2 ≤ |y| ∧ |y| ≤ 2 * |X| := by
  have n := abs_nonneg X
  have := mul_le_mul_of_nonneg_right t1 n
  have a := abs_sub_abs_le_abs_sub X y
  have b := abs_sub_abs_le_abs_sub y X
  rw [abs_sub_comm] at a
  constructor <;> linarith only [a, b, h, this, n]

private theorem addRel (m : IR.Mode) {a : Binary64} {Y : ℝ} (fa : Fin64 a) (ha : val a = Y)
    (y0 : 1 / 64 ≤ |Y|) (y1 : |Y| ≤ 93) : Near (ExecFloat.Binary.add a a m) (Y + Y) (1 / 2 ^ 49) := by
  have h2 : |Y + Y| = 2 * |Y| := by rw [← two_mul, abs_mul, abs_two]
  have hz : |val a + val a| ≤ 2 ^ 900 := by
    rw [ha, h2]; exact le_trans (by linarith only [y1] : 2 * |Y| ≤ 186) (by norm_num)
  obtain ⟨f, e⟩ := addM_err (m := m) fa fa (big hz)
  rw [ha] at e
  refine ⟨f, rnd (a := 0) e (by rw [sub_self, abs_zero, zero_mul]) ?_ (by norm_num) (by norm_num)⟩
  rw [h2]; exact le_trans (by norm_num) (by linarith only [y0] : 1 / 32 ≤ 2 * |Y|)

/-- **The quotient** from `E ≈ e^Y` and `n ≈ e^2Y - 1`. -/
private theorem quot (m : IR.Mode) {n E a : Binary64} {Y : ℝ} (fa : Fin64 a) (ha : val a = Y)
    (y0 : 1 / 64 ≤ |Y|) (y1 : |Y| ≤ 93) (hE : Near E (Real.exp Y) (9 / 2 ^ 52))
    (hn : Near n (Real.exp Y ^ 2 - 1) (640 / 2 ^ 52)) :
    Near (quotF m n E a) (sinhcR Y) (1 / 2 ^ 41) := by
  have Y0 : Y ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) y0)
  set G := Real.exp Y with hG
  have G0 : 0 < G := Real.exp_pos _
  obtain ⟨Gl, Gu⟩ := exp_bounds y1
  rw [← hG] at Gl Gu
  have ev : sinhcR Y = (G ^ 2 - 1) / ((Y + Y) * G) := by
    rw [sinhcR_of_ne Y0, Real.sinh_eq, Real.exp_neg, ← hG]
    field_simp
    ring
  obtain ⟨sf, se⟩ := addRel m fa ha y0 y1
  set s := ExecFloat.Binary.add a a m with hs
  obtain ⟨Ef, Ee⟩ := hE
  have yy : |Y + Y| = 2 * |Y| := by rw [← two_mul, abs_mul, abs_two]
  set D := (Y + Y) * G with hD
  have Da : |D| = 2 * |Y| * G := by rw [hD, abs_mul, yy, abs_of_pos G0]
  have Dl : 1 / 2 ^ 500 ≤ |D| := by
    rw [Da]
    refine le_trans (show (1 : ℝ) / 2 ^ 500 ≤ 2 * (1 / 64) * (1 / 2 ^ 140) by norm_num) ?_
    exact mul_le_mul (by linarith only [y0]) Gl (by positivity) (by positivity)
  have Du : |D| ≤ 2 ^ 149 := by
    rw [Da]
    refine le_trans ?_ (show 2 * 93 * (2 : ℝ) ^ 140 ≤ 2 ^ 149 by norm_num)
    exact mul_le_mul (by linarith only [y1]) Gu G0.le (by norm_num)
  have pe : |val s * val E - D| ≤ (1 / 2 ^ 49 + 9 / 2 ^ 52 + 1 / 2 ^ 60) * |D| := by
    have e : val s * val E - D = (val s - (Y + Y)) * val E + (Y + Y) * (val E - G) := by rw [hD]; ring
    have Eu : |val E| ≤ (1 + 9 / 2 ^ 52) * G := by
      have := abs_sub_abs_le_abs_sub (val E) G
      rw [abs_of_pos G0] at this Ee
      linarith only [this, Ee]
    have k1 := mul_le_mul se Eu (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul_of_nonneg_left Ee (abs_nonneg (Y + Y))
    rw [abs_of_pos G0, yy] at k2
    rw [yy] at k1
    rw [e, Da]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, yy]
    have p : 0 ≤ |Y| * G := mul_nonneg (abs_nonneg _) G0.le
    have c : (1 : ℝ) / 2 ^ 49 * (1 + 9 / 2 ^ 52) + 9 / 2 ^ 52 ≤ 1 / 2 ^ 49 + 9 / 2 ^ 52 + 1 / 2 ^ 60 := by
      norm_num
    have := mul_le_mul_of_nonneg_right c (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
    linarith only [k1, k2, this]
  have pb := (size pe (by norm_num)).2
  obtain ⟨df, de⟩ := mulM_err (m := m) sf Ef (a := s) (b := E) (big (by
    rw [abs_mul] at pb ⊢
    exact pb.trans ((mul_le_mul_of_nonneg_left Du (by norm_num)).trans (by norm_num))))
  set d := ExecFloat.Binary.mul s E m with hd
  have dr : |val d - D| ≤ 22 / 2 ^ 52 * |D| :=
    rnd de pe (le_trans (by norm_num) Dl) (by norm_num) (by norm_num)
  obtain ⟨nf, ne⟩ := hn
  set N := G ^ 2 - 1 with hN
  have hq : sinhcR Y = N / D := ev
  have v1 := one_le_sinhcR Y
  have v2 : sinhcR Y ≤ 2 ^ 127 := sinhc_le y1
  have D0 : D ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) Dl)
  have qe : |val n / val d - N / D| ≤ (1300 / 2 ^ 52) * |N / D| := by
    have dl := (size dr (by norm_num)).1
    have d0 : val d ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by linarith only [abs_pos.2 D0]) dl)
    have e : val n / val d - N / D = (val n - N) / val d - N / D * ((val d - D) / val d) := by
      field_simp
      ring
    have dl' : |D| * (1 - 22 / 2 ^ 52) ≤ |val d| := by
      have := abs_sub_abs_le_abs_sub D (val d)
      rw [abs_sub_comm] at this
      linarith only [this, dr]
    have Np : |N| = |N / D| * |D| := by rw [abs_div, div_mul_cancel₀ _ (abs_pos.2 D0).ne']
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul, abs_div (val d - D), ← mul_div_assoc, ← add_div,
      div_le_iff₀ (abs_pos.2 d0)]
    have k1 : |val n - N| ≤ 640 / 2 ^ 52 * (|N / D| * |D|) := by rwa [← Np]
    have k2 := mul_le_mul_of_nonneg_left dr (abs_nonneg (N / D))
    have p : 0 ≤ |N / D| * |D| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have k3 := mul_le_mul_of_nonneg_left dl' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1300 / 2 ^ 52)
      (abs_nonneg (N / D)))
    have c : (640 : ℝ) / 2 ^ 52 + 22 / 2 ^ 52 ≤ 1300 / 2 ^ 52 * (1 - 22 / 2 ^ 52) := by norm_num
    have := mul_le_mul_of_nonneg_right c p
    linarith only [k1, k2, k3, this]
  have d0 : val d ≠ 0 :=
    abs_pos.1 (lt_of_lt_of_le (by linarith only [abs_pos.2 D0]) (size dr (by norm_num)).1)
  have qa : |N / D| = sinhcR Y := by rw [← hq, abs_of_pos (by linarith only [v1])]
  have qb := (size qe (by norm_num)).2
  rw [qa] at qb
  obtain ⟨f, e⟩ := divM_err m nf df d0 (big (qb.trans
    ((mul_le_mul_of_nonneg_left v2 (by norm_num)).trans (by norm_num))))
  refine ⟨f, ?_⟩
  rw [hq]
  refine rnd e qe ?_ (by norm_num) (by norm_num)
  rw [qa]; exact le_trans (by norm_num) v1

/-- `n`, `E²` rounded and less one. -/
private theorem num {s E2 G : ℝ} (hc : G ^ 2 ≤ 33 * |G ^ 2 - 1|)
    (h : |E2 - G ^ 2| ≤ 19 / 2 ^ 52 * G ^ 2) (hs : s = E2 - 1) :
    |s - (G ^ 2 - 1)| ≤ 627 / 2 ^ 52 * |G ^ 2 - 1| := by
  rw [hs, show E2 - 1 - (G ^ 2 - 1) = E2 - G ^ 2 by ring]
  have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 19 / 2 ^ 52)
  linarith only [h, this]

private theorem sq_rel {e G t : ℝ} (G0 : 0 < G) (h : |e - G| ≤ t * G) (t0 : 0 ≤ t) :
    |e * e - G ^ 2| ≤ (2 * t + t ^ 2) * G ^ 2 := by
  rw [show e * e - G ^ 2 = (e - G) * (e - G + 2 * G) by ring, abs_mul]
  have h2 : |e - G + 2 * G| ≤ (t + 2) * G := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by linarith only [G0] : (0 : ℝ) < 2 * G)]
    linarith only [h]
  refine (mul_le_mul h h2 (abs_nonneg _) (mul_nonneg t0 G0.le)).trans (le_of_eq (by ring))

theorem expK_rel (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 64 ≤ |F32.val x|)
    (h1 : |F32.val x| < 93) : Near (expK m x) (sinhcR (F32.val x)) (1 / 2 ^ 41) := by
  obtain ⟨af, av⟩ := extM_spec m hx
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec Mathri.Exp2.F64.AnyMode.Data.tab512OK m af
    (by rw [av]; exact h1.trans (by norm_num))
  rw [av] at Ee
  set Y := F32.val x with hY
  set G := Real.exp Y with hG
  have G0 : 0 < G := Real.exp_pos _
  obtain ⟨Gl, Gu⟩ := exp_bounds h1.le
  rw [← hG] at Gl Gu
  have Ee' : |val (expE T512 m (extM m x)) - G| ≤ 5 / 2 ^ 54 * G := Ee
  set E := expE T512 m (extM m x) with hE
  have Er : Near E G (9 / 2 ^ 52) :=
    ⟨Ef, by rw [abs_of_pos G0]; exact Ee'.trans (mul_le_mul_of_nonneg_right (by norm_num) G0.le)⟩
  have s1 := sq_rel G0 Ee' (by norm_num)
  have Eb : |val E| ≤ 2 ^ 141 := by
    have := (size (y := val E) (X := G) (t := 9 / 2 ^ 52) Er.2 (by norm_num)).2
    rw [abs_of_pos G0] at this
    exact this.trans ((mul_le_mul_of_nonneg_left Gu (by norm_num)).trans (by norm_num))
  have pb : |val E * val E| ≤ 2 ^ 282 := by
    rw [abs_mul]; exact (mul_le_mul Eb Eb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨pf, pe⟩ := mulM_err (m := m) Ef Ef (big (pb.trans (by norm_num)))
  have G2 : 1 / 2 ^ 280 ≤ G ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) Gl 2)
  have p2 : |val (ExecFloat.Binary.mul E E m) - G ^ 2| ≤ 19 / 2 ^ 52 * |G ^ 2| := by
    refine rnd (a := 2 * (5 / 2 ^ 54) + (5 / 2 ^ 54) ^ 2) pe ?_ ?_ (by norm_num) (by norm_num)
    · rw [abs_of_nonneg (sq_nonneg G)]; exact s1
    · rw [abs_of_nonneg (sq_nonneg G)]; exact le_trans (by norm_num) G2
  rw [abs_of_nonneg (sq_nonneg G)] at p2
  set P := ExecFloat.Binary.mul E E m with hP
  obtain ⟨f1, v1'⟩ := one_val
  have Pb : |val P| ≤ 2 ^ 283 := by
    have := (size (y := val P) (X := G ^ 2) (t := 19 / 2 ^ 52)
      (by rw [abs_of_nonneg (sq_nonneg G)]; exact p2) (by norm_num)).2
    rw [abs_of_nonneg (sq_nonneg G)] at this
    refine this.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G0.le Gu 2) (by norm_num)).trans ?_)
    norm_num
  obtain ⟨nf, ne⟩ := subM_err (m := m) pf f1 (a := P) (big (by
    refine (abs_sub _ _).trans ?_
    rw [v1', abs_one]
    have : (2 : ℝ) ^ 283 + 1 ≤ 2 ^ 900 := by norm_num
    linarith only [Pb, this]))
  rw [v1'] at ne
  have hc : G ^ 2 ≤ 33 * |G ^ 2 - 1| := sq_gap h0
  have nr := num (s := val P - 1) hc p2 rfl
  have Nl : 1 / 2 ^ 600 ≤ |G ^ 2 - 1| := le_trans (by norm_num) (by
    have := G2.trans hc
    linarith only [this] : 1 / 2 ^ 280 / 33 ≤ |G ^ 2 - 1|)
  exact quot m af av h0 h1.le Er ⟨nf, rnd ne nr Nl (by norm_num) (by norm_num)⟩

theorem tabK_rel (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 64 ≤ |F32.val x|)
    (h1 : |F32.val x| < 88) : Near (tabK m x) (sinhcR (F32.val x)) (1 / 2 ^ 41) := by
  have hax := F32.abs_fin hx
  have hav := F32.val_abs hx
  obtain ⟨af, av⟩ := extM_spec m hax
  rw [hav] at av
  obtain ⟨Ef, Ee⟩ := Mathri.Exp.Tab.kF_err m hax (by rw [hav, abs_abs]; linarith only [h1])
  rw [hav, abs_abs] at Ee
  rw [← sinhcR_abs]
  set Y := |F32.val x| with hY
  have ya : |Y| = Y := abs_of_nonneg (abs_nonneg _)
  set G := Real.exp Y with hG
  have G0 : 0 < G := Real.exp_pos _
  obtain ⟨Gl, Gu⟩ := exp_bounds (y := Y) (by rw [ya]; linarith only [h1])
  rw [← hG] at Gl Gu
  set E := Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs x) with hE
  have Ee' : |val E - G| ≤ 9 / 2 ^ 52 * G :=
    Ee.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [h1]) (by positivity)) G0.le)
  have Er : Near E G (9 / 2 ^ 52) := ⟨Ef, by rw [abs_of_pos G0]; exact Ee'⟩
  have s1 : |val E * val E - G ^ 2| ≤ 19 / 2 ^ 52 * G ^ 2 :=
    (sq_rel G0 Ee' (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg G))
  have Eb : |val E| ≤ 2 ^ 141 := by
    have := (size (y := val E) (X := G) (t := 9 / 2 ^ 52) Er.2 (by norm_num)).2
    rw [abs_of_pos G0] at this
    exact this.trans ((mul_le_mul_of_nonneg_left Gu (by norm_num)).trans (by norm_num))
  have pb : |val E * val E| ≤ 2 ^ 282 := by
    rw [abs_mul]; exact (mul_le_mul Eb Eb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f1, v1'⟩ := neg1_val
  have zb : |val E * val E + val (f64w wNeg1)| ≤ 2 ^ 900 := by
    refine (abs_add_le _ _).trans ?_
    rw [v1', abs_neg, abs_one]
    have : (2 : ℝ) ^ 282 + 1 ≤ 2 ^ 900 := by norm_num
    linarith only [pb, this]
  obtain ⟨nf, nv⟩ := fmaM_val m Ef Ef f1 (big zb)
  have ne := roundAtM_err m (val E * val E + val (f64w wNeg1))
  rw [← nv, v1'] at ne
  have y0 : 1 / 64 ≤ |Y| := by rw [ya]; exact h0
  have hc : G ^ 2 ≤ 33 * |G ^ 2 - 1| := sq_gap y0
  have nr := num (s := val E * val E + -1) hc s1 (by ring)
  have G2 : 1 / 2 ^ 280 ≤ G ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) Gl 2)
  have Nl : 1 / 2 ^ 600 ≤ |G ^ 2 - 1| := le_trans (by norm_num) (by
    have := G2.trans hc
    linarith only [this] : 1 / 2 ^ 280 / 33 ≤ |G ^ 2 - 1|)
  exact quot m af av y0 (by rw [ya]; linarith only [h1]) Er ⟨nf, rnd ne nr Nl (by norm_num) (by norm_num)⟩

/-! ### The polynomial -/

/-- `x²` and the inner polynomial. -/
private theorem poly_parts (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| < 1 / 64) :
    Fin64 (ExecFloat.Binary.mul (extM m x) (extM m x) m) ∧
      |val (ExecFloat.Binary.mul (extM m x) (extM m x) m) - F32.val x ^ 2| ≤ 1 / 2 ^ 60 ∧
      |val (ExecFloat.Binary.mul (extM m x) (extM m x) m)| ≤ 1 / 2 ^ 11 := by
  obtain ⟨af, av⟩ := extM_spec m hx
  set X := F32.val x
  have X2 : |X * X| ≤ 1 / 2 ^ 12 := by
    rw [abs_mul]; exact (mul_le_mul h1.le h1.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨zf, ze⟩ := mulM_err (m := m) af af (big (by
    rw [av]; exact X2.trans (by norm_num)))
  rw [av] at ze
  have e : |val (ExecFloat.Binary.mul (extM m x) (extM m x) m) - X ^ 2| ≤ 1 / 2 ^ 60 := by
    rw [sq]
    refine ze.trans ?_
    have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    rw [hu]
    have hη : 2 * η ≤ 1 / 2 ^ 70 := by unfold η; norm_num
    have := mul_le_mul_of_nonneg_left X2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 12) + 1 / 2 ^ 70 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [this, hη, n]
  refine ⟨zf, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul (extM m x) (extM m x) m)) (X ^ 2)
  rw [abs_of_nonneg (sq_nonneg X), sq X] at this
  rw [sq X] at e
  have x2 : X * X ≤ 1 / 2 ^ 12 := (le_abs_self _).trans X2
  have n : (1 : ℝ) / 2 ^ 12 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 11 := by norm_num
  linarith only [this, e, x2, n]

/-- `1 + z·q` rounded, for `z ≈ x²` and `q ≈ 1/6 + x²/120`, against `sinhc x`. -/
private theorem poly_near {y z q X : ℝ} (X0 : X ≠ 0) (h1 : |X| < 1 / 64) (hz : |z - X ^ 2| ≤ 1 / 2 ^ 60)
    (hz1 : |z| ≤ 1 / 2 ^ 11) (hq : |q - (1 / 6 + X ^ 2 / 120)| ≤ 1 / 2 ^ 45)
    (hy : |y - (1 + z * q)| ≤ 1 / 2 ^ 48) : |y - sinhcR X| ≤ 1 / 2 ^ 41 * |sinhcR X| := by
  have s := sinhc_series X0 h1.le
  have X2 : X ^ 2 ≤ 1 / 2 ^ 12 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1.le 2).trans (by norm_num)
  have c : |1 / 6 + X ^ 2 / 120| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [X2]
  have e : z * q - (X ^ 2 / 6 + X ^ 4 / 120) =
      z * (q - (1 / 6 + X ^ 2 / 120)) + (z - X ^ 2) * (1 / 6 + X ^ 2 / 120) := by ring
  have k1 : |z * (q - (1 / 6 + X ^ 2 / 120))| ≤ 1 / 2 ^ 11 * (1 / 2 ^ 45) := by
    rw [abs_mul]; exact mul_le_mul hz1 hq (abs_nonneg _) (by norm_num)
  have k2 : |(z - X ^ 2) * (1 / 6 + X ^ 2 / 120)| ≤ 1 / 2 ^ 60 * 1 := by
    rw [abs_mul]; exact mul_le_mul hz c (abs_nonneg _) (by norm_num)
  have k := (abs_add_le _ _).trans (add_le_add k1 k2)
  rw [← e] at k
  have v1 := one_le_sinhcR X
  rw [abs_of_pos (by linarith only [v1] : 0 < sinhcR X)]
  have t1 := abs_sub_le y (1 + z * q) (1 + X ^ 2 / 6 + X ^ 4 / 120)
  rw [show 1 + z * q - (1 + X ^ 2 / 6 + X ^ 4 / 120) = z * q - (X ^ 2 / 6 + X ^ 4 / 120) by ring] at t1
  have t2 := abs_sub_le y (1 + X ^ 2 / 6 + X ^ 4 / 120) (sinhcR X)
  rw [abs_sub_comm (1 + X ^ 2 / 6 + X ^ 4 / 120)] at t2
  have n : (1 : ℝ) / 2 ^ 48 + (1 / 2 ^ 11 * (1 / 2 ^ 45) + 1 / 2 ^ 60 * 1) + 1 / 2 ^ 46 ≤ 1 / 2 ^ 41 := by
    norm_num
  have := mul_le_mul_of_nonneg_left v1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 41)
  linarith only [t1, t2, hy, k, s, n, this]

/-- A rounding in any mode of a value up to 2. -/
private theorem small_rnd {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ 2) :
    |y - z| ≤ 1 / 2 ^ 50 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [hu] at h
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by unfold η; norm_num
  have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have n : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 50 := by norm_num
  generalize η = H at *
  linarith only [h, hη, this, n]

theorem polyK_rel (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 4096 ≤ |F32.val x|)
    (h1 : |F32.val x| < 1 / 64) : Near (polyK m x) (sinhcR (F32.val x)) (1 / 2 ^ 41) := by
  obtain ⟨zf, ze, zb⟩ := poly_parts m hx h1
  unfold polyK
  dsimp only
  set z := ExecFloat.Binary.mul (extM m x) (extM m x) m
  obtain ⟨c4f, c4v⟩ := c4_val
  obtain ⟨c2f, c2v⟩ := c2_val
  obtain ⟨onef, onev⟩ := one_val
  have zc : |val z * val (f64w wC4)| ≤ 1 / 2 ^ 17 := by
    rw [abs_mul, c4v, abs_of_pos (show (0 : ℝ) < 4803839602528529 / 576460752303423488 by norm_num)]
    exact (mul_le_mul_of_nonneg_right zb (by norm_num)).trans (by norm_num)
  obtain ⟨tf, te⟩ := mulM_err (m := m) zf c4f (big (zc.trans (by norm_num)))
  have te' := small_rnd te (zc.trans (by norm_num))
  set t := ExecFloat.Binary.mul z (f64w wC4) m
  have tb : |val t| ≤ 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val t) (val z * val (f64w wC4))
    have n : (1 : ℝ) / 2 ^ 17 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 16 := by norm_num
    linarith only [this, te', zc, n]
  have qb0 : |val (f64w wC2) + val t| ≤ 1 / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [c2v, abs_of_pos (by norm_num)]
    have n : (6004799503160661 : ℝ) / 36028797018963968 + 1 / 2 ^ 16 ≤ 1 / 4 := by norm_num
    linarith only [tb, n]
  obtain ⟨qf, qe⟩ := addM_err (m := m) c2f tf (big (qb0.trans (by norm_num)))
  have qe' := small_rnd qe (qb0.trans (by norm_num))
  set q := ExecFloat.Binary.add (f64w wC2) t m
  have qq : |val q - (1 / 6 + F32.val x ^ 2 / 120)| ≤ 1 / 2 ^ 45 := by
    have e : val q - (1 / 6 + F32.val x ^ 2 / 120) = (val q - (val (f64w wC2) + val t)) +
        (val t - val z * val (f64w wC4)) + (val (f64w wC2) - 1 / 6) +
        (val z * (val (f64w wC4) - 1 / 120) + (val z - F32.val x ^ 2) / 120) := by ring
    have k1 : |val (f64w wC2) - 1 / 6| ≤ 1 / 2 ^ 55 := by rw [c2v, abs_le]; norm_num
    have k2 : |val z * (val (f64w wC4) - 1 / 120)| ≤ 1 / 2 ^ 11 * (1 / 2 ^ 55) := by
      rw [abs_mul]
      exact mul_le_mul zb (by rw [c4v, abs_le]; norm_num) (abs_nonneg _) (by norm_num)
    have k3 : |(val z - F32.val x ^ 2) / 120| ≤ 1 / 2 ^ 60 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans ze
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add qe' te')) k1)) ((abs_add_le _ _).trans (add_le_add k2 k3))).trans (by norm_num)
  have qb : |val q| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (val q) (val (f64w wC2) + val t)
    have n : (1 : ℝ) / 4 + 1 / 2 ^ 50 ≤ 1 / 2 := by norm_num
    linarith only [this, qe', qb0, n]
  have zq : |val z * val q| ≤ 1 / 2 ^ 12 := by
    rw [abs_mul]; exact (mul_le_mul zb qb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨rf, re⟩ := mulM_err (m := m) zf qf (big (zq.trans (by norm_num)))
  set r := ExecFloat.Binary.mul z q m
  have re' : |val r - val z * val q| ≤ 1 / 2 ^ 60 := by
    refine re.trans ?_
    have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    rw [hu]
    have hη : 2 * η ≤ 1 / 2 ^ 70 := by unfold η; norm_num
    have := mul_le_mul_of_nonneg_left zq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 12) + 1 / 2 ^ 70 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [this, hη, n]
  have sb : |val (f64w wOne64) + val r| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    have := abs_sub_abs_le_abs_sub (val r) (val z * val q)
    have n : (1 : ℝ) / 2 ^ 12 + 1 / 2 ^ 60 ≤ 1 := by norm_num
    rw [onev, abs_one]
    linarith only [this, re', zq, n]
  obtain ⟨pf, pe⟩ := addM_err (m := m) onef rf (big (sb.trans (by norm_num)))
  have pe' := small_rnd pe sb
  set p := ExecFloat.Binary.add (f64w wOne64) r m
  refine ⟨pf, poly_near (abs_pos.1 (lt_of_lt_of_le (by norm_num) h0)) h1 ze zb qq ?_⟩
  have t1 := abs_sub_le (val p) (val (f64w wOne64) + val r) (1 + val z * val q)
  rw [onev] at pe' t1
  rw [show 1 + val r - (1 + val z * val q) = val r - val z * val q by ring] at t1
  have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 48 := by norm_num
  linarith only [t1, pe', re', n]

theorem polyKF_rel (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 4096 ≤ |F32.val x|)
    (h1 : |F32.val x| < 1 / 64) : Near (polyKF m x) (sinhcR (F32.val x)) (1 / 2 ^ 41) := by
  obtain ⟨zf, ze, zb⟩ := poly_parts m hx h1
  unfold polyKF
  dsimp only
  set z := ExecFloat.Binary.mul (extM m x) (extM m x) m
  obtain ⟨c4f, c4v⟩ := c4_val
  obtain ⟨c2f, c2v⟩ := c2_val
  obtain ⟨onef, onev⟩ := one_val
  have zc : |val z * val (f64w wC4)| ≤ 1 / 2 ^ 17 := by
    rw [abs_mul, c4v, abs_of_pos (show (0 : ℝ) < 4803839602528529 / 576460752303423488 by norm_num)]
    exact (mul_le_mul_of_nonneg_right zb (by norm_num)).trans (by norm_num)
  have qb0 : |val z * val (f64w wC4) + val (f64w wC2)| ≤ 1 / 4 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 17 + 6004799503160661 / 36028797018963968 ≤ 1 / 4 := by norm_num
    have c : |val (f64w wC2)| = 6004799503160661 / 36028797018963968 := by
      rw [c2v, abs_of_pos (by norm_num)]
    linarith only [zc, c, n]
  obtain ⟨qf, qv⟩ := fmaM_val m zf c4f c2f (big (qb0.trans (by norm_num)))
  have qe := roundAtM_err m (val z * val (f64w wC4) + val (f64w wC2))
  rw [← qv] at qe
  have qe' := small_rnd qe (qb0.trans (by norm_num))
  set q := ExecFloat.Binary.fma z (f64w wC4) (f64w wC2) m
  have qq : |val q - (1 / 6 + F32.val x ^ 2 / 120)| ≤ 1 / 2 ^ 45 := by
    have e : val q - (1 / 6 + F32.val x ^ 2 / 120) =
        (val q - (val z * val (f64w wC4) + val (f64w wC2))) + (val (f64w wC2) - 1 / 6) +
        (val z * (val (f64w wC4) - 1 / 120) + (val z - F32.val x ^ 2) / 120) := by ring
    have k1 : |val (f64w wC2) - 1 / 6| ≤ 1 / 2 ^ 55 := by rw [c2v, abs_le]; norm_num
    have k2 : |val z * (val (f64w wC4) - 1 / 120)| ≤ 1 / 2 ^ 11 * (1 / 2 ^ 55) := by
      rw [abs_mul]
      exact mul_le_mul zb (by rw [c4v, abs_le]; norm_num) (abs_nonneg _) (by norm_num)
    have k3 : |(val z - F32.val x ^ 2) / 120| ≤ 1 / 2 ^ 60 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans ze
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add qe' k1))
      ((abs_add_le _ _).trans (add_le_add k2 k3))).trans (by norm_num)
  have qb : |val q| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (val q) (val z * val (f64w wC4) + val (f64w wC2))
    have n : (1 : ℝ) / 4 + 1 / 2 ^ 50 ≤ 1 / 2 := by norm_num
    linarith only [this, qe', qb0, n]
  have zq : |val z * val q| ≤ 1 / 2 ^ 12 := by
    rw [abs_mul]; exact (mul_le_mul zb qb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sb : |val z * val q + val (f64w wOne64)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 12 ≤ 1 := by norm_num
    rw [onev, abs_one]
    linarith only [zq, n]
  obtain ⟨pf, pv⟩ := fmaM_val m zf qf onef (big (sb.trans (by norm_num)))
  have pe := roundAtM_err m (val z * val q + val (f64w wOne64))
  rw [← pv] at pe
  have pe' := small_rnd pe sb
  rw [onev] at pe'
  refine ⟨pf, poly_near (abs_pos.1 (lt_of_lt_of_le (by norm_num) h0)) h1 ze zb qq ?_⟩
  rw [show 1 + val z * val q = val z * val q + 1 by ring]
  exact pe'.trans (by norm_num)

/-! ## The programs' ends -/

private theorem ranges : polyR.ok ∧ tabR.ok ∧ bigR.ok ∧ mainR.ok := by
  unfold Range.ok polyR tabR bigR mainR; norm_num

private theorem r_words : F32.wordAbs32 0x39800000 = 1 / 4096 ∧ F32.wordAbs32 0x3c800000 = 1 / 64 ∧
    F32.wordAbs32 0x42b00000 = 88 ∧ F32.wordAbs32 0x42ba0000 = 93 := by
  unfold F32.wordAbs32; norm_num

/-- A branch of a kernel within `2^-41` of `sinhc`, on magnitudes in `[lo, hi)`. -/
private theorem cut {R : Range} (hR : R.ok) {lo hi : ℝ} (elo : F32.wordAbs32 R.lo = lo)
    (ehi : F32.wordAbs32 R.hi = hi) (h93 : hi ≤ 93) {K : Binary32 → Binary64}
    {els : Binary32 → Binary32 × Binary32} (hels : ∀ x, NaNOr (fun _ => True) sinhcR x (els x))
    (hK : ∀ x : Binary32, F32.Fin32 x → lo ≤ |F32.val x| → |F32.val x| < hi →
      Near (K x) (sinhcR (F32.val x)) (1 / 2 ^ 41))
    (x : Binary32) : NaNOr (fun _ => True) sinhcR x (cutF R wT K els x) := by
  refine Mathri.F32.cutF_spec hR (T := wT) (ε := 1 / 2 ^ 41) (by decide) (by decide) (by norm_num) ?_
    (by norm_num) hels (fun x hx _ _ h1 h2 => ?_) x
  · rw [show (wT.toNat : ℝ) = 8192 by norm_num [wT]]; norm_num
  rw [elo] at h1; rw [ehi] at h2
  have v1 := one_le_sinhcR (F32.val x)
  have v2 : sinhcR (F32.val x) ≤ 2 ^ 127 := sinhc_le (h2.le.trans h93)
  rw [abs_of_pos (by linarith only [v1] : 0 < sinhcR (F32.val x))]
  obtain ⟨f, e⟩ := hK x hx h1 h2
  rw [abs_of_pos (by linarith only [v1] : 0 < sinhcR (F32.val x))] at e
  refine ⟨trivial, le_trans ?_ v1, ?_, f, e⟩
  · exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-120 : ℤ) ≤ 0)).trans_eq
      (zpow_zero 2)
  · rwa [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 from zpow_natCast 2 127]

theorem noFmaFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun _ => True) sinhcR x (noFmaFn.runM m x) := by
  obtain ⟨w12, w6, -, w93⟩ := r_words
  have e : noFmaFn.runM m x = cutF mainR wT (expK m) (cutF polyR wT (polyK m) restF) x := by
    refine Mathri.F32.cutFn_runM m mainR wT (K := expK m) (fun ux x => expKIR_evalM m ux x)
      (elsF := cutF polyR wT (polyK m) restF) _ x ?_
    exact Mathri.F32.cutTryIR_evalM m polyR wT (K := polyK m) (fun ux x => polyKIR_evalM m ux x)
      (elsF := restF) x (restIR_evalM m x)
  rw [e]
  refine cut ranges.2.2.2 w6 w93 le_rfl (fun x => ?_) (fun x hx h1 h2 => expK_rel m hx h1 h2) x
  exact cut ranges.1 w12 w6 (by norm_num) restF_spec (fun x hx h1 h2 => polyK_rel m hx h1 h2) x

theorem fmaFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun _ => True) sinhcR x (fmaFn.runM m x) := by
  obtain ⟨w12, w6, w88, w93⟩ := r_words
  set e2 := cutF bigR wT (expK m) restF with he2
  set e1 := cutF polyR wT (polyKF m) e2 with he1
  have e : fmaFn.runM m x = cutF tabR wT (tabK m) e1 x := by
    refine Mathri.F32.cutFn_runM m tabR wT (K := tabK m) (fun ux x => tabKIR_evalM m ux x)
      (elsF := e1) _ x ?_
    refine Mathri.F32.cutTryIR_evalM m polyR wT (K := polyKF m) (fun ux x => polyKFIR_evalM m ux x)
      (elsF := e2) x ?_
    exact Mathri.F32.cutTryIR_evalM m bigR wT (K := expK m) (fun ux x => expKIR_evalM m ux x)
      (elsF := restF) x (restIR_evalM m x)
  rw [e]
  have s2 : ∀ x, NaNOr (fun _ => True) sinhcR x (e2 x) :=
    cut ranges.2.2.1 w88 w93 le_rfl restF_spec fun x hx h1 h2 =>
      expK_rel m hx (le_trans (by norm_num) h1) h2
  have s1 : ∀ x, NaNOr (fun _ => True) sinhcR x (e1 x) :=
    cut ranges.1 w12 w6 (by norm_num) s2 fun x hx h1 h2 => polyKF_rel m hx h1 h2
  exact cut ranges.2.1 w6 w88 (by norm_num) s1 (fun x hx h1 h2 => tabK_rel m hx h1 h2) x

/-! ## The entries -/

/-- In front of any program that keeps the promise. -/
theorem orElse_spec {f g : Binary32 → Binary32 × Binary32} (hf : SinhcSpec32In f)
    (hg : ∀ x, NaNOr (fun _ => True) sinhcR x (g x)) :
    SinhcSpec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x : Binary32, ¬F32.Fin32 x →
      (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := fun x c => by
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact absurd s.1 c
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key _ (by unfold F32.Fin32; decide +kernel)]; exact h2
  · dsimp only
    rw [key _ (by unfold F32.Fin32; decide +kernel)]; exact h3
  · dsimp only
    rw [key x (fun f => Bool.false_ne_true ((F32.not_nan_of_fin f).symm.trans hx))]; exact h4 x hx

/-- `mathri_sinhcf_in` in the caller's mode, with FMA. -/
def sinhcfTryIn : TryIn where
  F := sinhcfIn
  onRun := SinhcSpec32In
  promise_iff f := by
    show SinhcSpec32In f.run ↔ SinhcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fmaFn
  anyMode m _ hf := orElse_spec hf (fmaFn_spec m)
  theorem_ := "Mathri.Special.Sinhc.F32.IN.sinhcfTryIn"

/-- The same without FMA. -/
def sinhcfTryInNoFma : TryIn where
  F := sinhcfIn
  onRun := SinhcSpec32In
  promise_iff f := by
    show SinhcSpec32In f.run ↔ SinhcSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := noFmaFn
  anyMode m _ hf := orElse_spec hf (noFmaFn_spec m)
  theorem_ := "Mathri.Special.Sinhc.F32.IN.sinhcfTryInNoFma"

end Mathri.Special.Sinhc.F32.IN
