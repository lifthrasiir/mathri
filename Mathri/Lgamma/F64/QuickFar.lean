/-
The function of `lgamma_p0` out of the domain of its kernel (docs/lgamma.md), with one logarithm
`L = log |x|` (`Mathri.Lgamma.qLn`):

    2^-1022 ≤ |x| < 2^-56:    -L
    2^57 ≤ x < 2^1013:        x·(L - 1) = 2^k·(m·(L - 1)),   x = 2^k·m

within an ulp, else a slower program, cold. It is not cold itself, so that SPMD code runs it on its
lanes together.
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Lgamma.F64.CR.FastIRPath
public import Mathri.Lgamma.F64.QuickEnd
public import Mathri.Lgamma.F64.QuickLn
public import Mathri.Lgamma.F64.QuickFn
import all Mathri.Lgamma.F64.CR.FastLn
import Mathri.Lgamma.F64.CR.FastPStirTop
import Mathri.Lgamma.F64.CR.AccLAux
import Mathri.F64.Ziv
import Mathri.F64.TwoSum
import Mathri.Lgamma.F64.Tiny
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Tgamma FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `2^-1022 ≤ |x| < 2^-56`, on words. -/
def lgFarT (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) -
    0x0010000000000000#64).toNat < (0x3c60000000000000#64).toNat

/-- `2^57 ≤ x < 2^1013`, on words. -/
def lgFarB (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x4380000000000000#64).toNat <
    (0x3bc0000000000000#64).toNat

instance (x : Binary64) : Decidable (lgFarT x) := by unfold lgFarT; infer_instance
instance (x : Binary64) : Decidable (lgFarB x) := by unfold lgFarB; infer_instance

/-- `L`. -/
def lgFarL (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  qLn nf (ExecFloat.Binary.abs x) (fw 0)

/-- `m` and `2^k`, `x = m·2^k`. -/
def lgFarM (x : Binary64) : Binary64 :=
  fw (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 0x3ff0000000000000)

def lgFarS (x : Binary64) : Binary64 := fw (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 * 2 ^ 52)

/-- `m·(L - 1)`. -/
def lgFarP (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let p := lgFarM x * (lgFarL nf x).1
  (p, pdMA nf (lgFarM x) ((lgFarL nf x).2 - fw 0x3ff0000000000000)
    (pdTP nf (lgFarM x) (lgFarL nf x).1 p))

/-- The program. -/
def lgFarFn (nf : Bool) (g : Fn1D) (cold : String) : Fn1D :=
  ⟨"lgamma_far", .ite (.expect (.ite (.ult (.isub (.bits64 (absD (v# 0)))
        (.word 0x0010000000000000#64)) (.word 0x3c60000000000000#64)) (.bconst true)
      (.ult (.isub (.bits64 (v# 0)) (.word 0x4380000000000000#64)) (.word 0x3bc0000000000000#64)))
      true)
    -- [L₂, L₁, x]; [m, L₂, L₁, x]; [p, m, L₂, L₁, x]; [o, p, m, L₂, L₁, x]
    (.unpack (qLnIR nf (absD (v# 0)) (.f64 0)) <|
      .let_ (.ofBits64 (.iadd (.and (.bits64 (v# 2)) (.word 0x000fffffffffffff#64))
        (.word 0x3ff0000000000000#64))) <|
      .let_ (.mul64 (v# 0) (v# 2)) <|
      .let_ (pdMAIR nf (v# 1) (.sub64 (v# 2) (.f64 0x3ff0000000000000))
        (pdTPIR nf (v# 1) (v# 3) (v# 0))) <|
      -- [2^k, o, p, m, L₂, L₁, x]
      .let_ (.ofBits64 (.and (.bits64 (v# 5)) (.word 0x7ff0000000000000#64))) <|
      .mul64 (.add64 (.ite (.lt64 (v# 6) (.f64 0x3ff0000000000000)) (v# 5) (v# 2))
          (.ite (.lt64 (v# 6) (.f64 0x3ff0000000000000)) (v# 4) (v# 1)))
        (.ite (.lt64 (v# 6) (.f64 0x3ff0000000000000)) (.f64 0xbff0000000000000) (v# 0)))
    (g.cold cold (v# 0))⟩

private theorem mant_word (w : ℕ) (h : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat =
      w % 2 ^ 52 + 0x3ff0000000000000 := by
  have h1 : (BitVec.ofNat 64 w &&& 0x000fffffffffffff#64).toNat = w % 2 ^ 52 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    exact Nat.and_two_pow_sub_one_eq_mod w 52
  rw [BitVec.toNat_add, h1]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem expo_word (w : ℕ) (h : w < 2 ^ 64) :
    (BitVec.ofNat 64 w &&& 0x7ff0000000000000#64).toNat = w / 2 ^ 52 % 2048 * 2 ^ 52 := by
  have m : (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 := by decide
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, m, ← Nat.shiftLeft_eq,
    ← Nat.shiftRight_eq_div_pow, show (2048 : ℕ) = 2 ^ 11 by norm_num]
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : 52 ≤ j
  · simp only [hj, ge_iff_le, decide_true, Bool.true_and, Nat.add_sub_cancel' hj]
    rw [Bool.and_comm]
  · simp [hj]

theorem lgFar_run (nf : Bool) (g : Fn1D) (cold : String) (x : Binary64) :
    (lgFarFn nf g cold).run x = if lgFarT x ∨ lgFarB x then
      if x < fw 0x3ff0000000000000 then
        ((lgFarL nf x).1 + (lgFarL nf x).2) * fw 0xbff0000000000000
      else ((lgFarP nf x).1 + (lgFarP nf x).2) * lgFarS x else g.run x := by
  have hw := toNatBits_lt64 x
  change (lgFarFn nf g cold).body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold lgFarFn lgFarT lgFarB lgFarP lgFarM lgFarS lgFarL
  dsimp only [List.reverseAux]
  simp only [ev_ite, ev_expect, ev_ult, ev_isub, ev_bits, absD_eval, ev_word, ev_f64, ev_var, ev_un2,
    ev_bconst, qLnIR_eval, ev_lt, ev_let, ev_add, ev_sub, ev_mul, ev_ofBits, ev_and, ev_iadd,
    pdMAIR_eval, pdTPIR_eval, pr, get0, getS, Fn1D.cold_eval, decide_eq_true_eq, mant_word _ hw, expo_word _ hw]
  by_cases h2 : x < fw 0x3ff0000000000000 <;> simp [h2]

/-! ## Its promise -/

private theorem T_word {x : Binary64} (h : lgFarT x) :
    0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000 := by
  unfold lgFarT at h
  have a := toNatBits_abs64 x
  have lt := toNatBits_lt64 x
  rw [BitVec.toNat_sub, a] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem B_word {x : Binary64} (h : lgFarB x) :
    0x4380000000000000 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7f40000000000000 := by
  unfold lgFarB at h
  have lt := toNatBits_lt64 x
  rw [BitVec.toNat_sub] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem one' : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; simp⟩

private theorem zero' : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; simp⟩

private theorem neg_one' : Fin64 (fw 0xbff0000000000000) ∧ val (fw 0xbff0000000000000) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; simp⟩

/-- `L`, for a normal `x`. -/
private theorem L_spec (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|) (h' : |val x| < 2 ^ (1023 : ℤ)) :
    Fin64 (lgFarL nf x).1 ∧ Fin64 (lgFarL nf x).2 ∧ |val (lgFarL nf x).1| ≤ 720 ∧
      |val (lgFarL nf x).2| ≤ 1 / 2 ^ 18 ∧
      |val (lgFarL nf x).1 + val (lgFarL nf x).2 - Real.log (|val x|)| ≤ 1 / 2 ^ 66 := by
  obtain ⟨k, hk, -, -, o1, o2, o3, o4, o5⟩ := qLn_normal nf (a := ExecFloat.Binary.abs x)
    (b := fw 0) (abs_fin fx) zero'.1 (by rw [val_abs fx]; exact h) (by rw [val_abs fx]; exact h')
    (by rw [val_abs fx, zero'.2, abs_zero]; exact div_nonneg (abs_nonneg _) (by positivity))
  rw [val_abs fx, zero'.2, add_zero] at o5
  have kR : |(k : ℝ)| ≤ 1023 := by rw [← Int.cast_abs]; exact_mod_cast hk
  exact ⟨o1, o2, o3.trans (by linarith only [kR]), o4, o5⟩

private theorem le1000 : (2000 : ℝ) ≤ 2 ^ 1000 :=
  le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 11 ≤ 1000))

private theorem le1000' : (2001 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2001 : ℝ) ≤ 2 ^ (11 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem sum_le {q o : Binary64} (f : Fin64 (q + o)) (h : |val q + val o| ≤ 2000) :
    |val (q + o)| ≤ 2001 := by
  have e := rerr (val q + val o)
  rw [← add_val f] at e
  have n : (1 : ℝ) / 2 ^ 53 * 2000 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
  linarith only [abs_le_of_sub e, mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num), n, h]

/-- **The tiny inputs.** -/
private theorem tiny_close (nf : Bool) {x : Binary64} (h : lgFarT x) :
    Fin64 x ∧ val x ≠ 0 ∧ |val x| < 1 / 2 ^ 56 ∧
      Close64 (((lgFarL nf x).1 + (lgFarL nf x).2) * fw 0xbff0000000000000) (lgam (val x)) 0 := by
  obtain ⟨w1, w2⟩ := T_word h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have lo := (le_abs_of_word fx (T := 1) (by norm_num) (by omega)).1
  have hi := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
  rw [show ((1 : ℕ) : ℤ) - 1023 = -1022 by norm_num] at lo
  have hi' : |val x| < 1 / 2 ^ 56 := by
    refine hi.trans_le (le_of_eq ?_); norm_num
  have x0 : 0 < |val x| := (two_zpow_pos _).trans_le lo
  have xne : val x ≠ 0 := abs_pos.1 x0
  obtain ⟨f1, f2, l1, l2, e1⟩ := L_spec nf fx lo
    (hi.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  have t := tiny_real xne (hi'.le.trans (by norm_num))
  -- `log |x| ≤ -38`
  have l38 : Real.log |val x| ≤ -38 := by
    have a := Real.log_le_log x0 hi'.le
    rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num, Real.log_zpow] at a
    have l0 := Real.log_two_gt_d9
    push_cast at a
    linarith only [a, l0]
  have ub : |val (lgFarL nf x).1 + val (lgFarL nf x).2| ≤ 2000 :=
    (abs_add_le _ _).trans ((add_le_add l1 l2).trans (by norm_num))
  have f := (op_add f1 f2 (ub.trans le1000)).1
  set Y := lgam (val x) with hY
  have Yl : 37 ≤ |Y| := by
    have a := abs_le.1 t
    refine le_trans ?_ (le_abs_self Y)
    linarith only [a.1, l38, hi', show (1 : ℝ) / 2 ^ 56 ≤ 1 / 8 by norm_num]
  have c := quick_faithful_fin (Y := -Y) f (by
    have a := abs_le.1 t
    have b := abs_le.1 e1
    have n : (1 : ℝ) / 2 ^ 66 + 4 * (1 / 2 ^ 56) ≤ 1 / 2 ^ 54 * 37 := by norm_num
    have m := mul_le_mul_of_nonneg_left Yl (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    rw [abs_neg, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, n, m, hi'])
  have rb := sum_le f ub
  have e : val ((lgFarL nf x).1 + (lgFarL nf x).2) * val (fw 0xbff0000000000000) =
      -val ((lgFarL nf x).1 + (lgFarL nf x).2) := by rw [neg_one'.2]; ring
  have f' := mul_fin f neg_one'.1 (by rw [e, abs_neg]; exact rb.trans (le1000'))
  refine ⟨fx, xne, hi', Or.inl ⟨f', ?_⟩⟩
  rw [mul_val f', e, roundAt_of_onGrid (onGrid_neg (onGrid_val f)), show
    -val ((lgFarL nf x).1 + (lgFarL nf x).2) - Y =
      -(val ((lgFarL nf x).1 + (lgFarL nf x).2) - -Y) by ring, abs_neg, zpow_zero, one_mul]
  rwa [ulp_neg] at c

/-- `m·(L - 1)` in floating point, `m = 1 + …`, `L = h + l`. -/
private theorem prod_ev (nf : Bool) {m h l : Binary64} {lX : ℝ} (fm : Fin64 m) (fh : Fin64 h)
    (fl : Fin64 l) (m1 : 1 ≤ val m) (m2 : val m ≤ 2) (hh : |val h| ≤ 720)
    (hl : |val l| ≤ 1 / 2 ^ 18) (e : |val h + val l - lX| ≤ 1 / 2 ^ 66) (h39 : 39 ≤ lX) :
    let o := pdMA nf m (l - fw 0x3ff0000000000000) (pdTP nf m h (m * h))
    Fin64 (m * h) ∧ Fin64 o ∧ |val (m * h) + val o| ≤ 2000 ∧
      |val (m * h) + val o - val m * (lX - 1)| ≤ 1 / 2 ^ 56 * (val m * (lX - 1)) := by
  intro o
  have am : |val m| ≤ 2 := by rw [abs_of_nonneg (by linarith only [m1])]; exact m2
  have b64 : (2 : ℝ) ≤ 2 ^ 64 := by norm_num
  obtain ⟨fp, ft, et⟩ := op_tp nf fm fh (am.trans b64) (hh.trans (by norm_num))
  have hl1 : |val l - val (fw 0x3ff0000000000000)| ≤ 1 + 1 / 2 ^ 18 := by
    rw [one'.2]; refine (abs_sub _ _).trans ?_
    rw [abs_one]; linarith only [hl]
  obtain ⟨fd, -, ed⟩ := op_sub fl one'.1 (hl1.trans (le_trans (by norm_num) le1000))
  rw [one'.2] at ed hl1
  set d := l - fw 0x3ff0000000000000 with hd
  have ed' : |val d - (val l - 1)| ≤ 101 / 100 / 2 ^ 53 := by
    have n : (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 1000 ≤ 101 / 100 / 2 ^ 53 := by
      norm_num
    linarith only [ed, n, mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)]
  have db : |val d| ≤ 1 + 1 / 2 ^ 17 := by
    have n : (101 : ℝ) / 100 / 2 ^ 53 + (1 + 1 / 2 ^ 18) ≤ 1 + 1 / 2 ^ 17 := by norm_num
    linarith only [abs_le_of_sub ed', hl1, n]
  -- the error of the product
  have pb : |val m * val h| ≤ 1440 := by
    rw [abs_mul]
    exact (mul_le_mul am hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ep := rerr (val m * val h)
  rw [← mul_val fp] at ep
  set t := pdTP nf m h (m * h) with ht
  have tb : |val t| ≤ 1 / 2 ^ 42 := by
    have h1 := abs_le_of_sub et
    rw [abs_sub_comm] at ep
    have n : (1 : ℝ) / 2 ^ 53 * 1440 + 1 / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 42 := by norm_num
    linarith only [h1, ep, n, mul_le_mul_of_nonneg_left pb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)]
  have m0 : 0 ≤ val m := by linarith only [m1]
  have am' : |val m| = val m := abs_of_nonneg m0
  have mdb : |val m * val d| ≤ val m * (1 + 1 / 2 ^ 17) := by
    rw [abs_mul, am']; exact mul_le_mul_of_nonneg_left db m0
  have b900 : ∀ q : ℝ, q ≤ 4 → q ≤ 2 ^ 900 := fun q h => h.trans (le_trans (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 900)))
  have md4 : |val m * val d| ≤ 3 := by
    have n : (2 : ℝ) * (1 / 2 ^ 17) ≤ 1 := by norm_num
    linarith only [mdb, m2, n, mul_le_mul_of_nonneg_right m2 (show (0 : ℝ) ≤ 1 / 2 ^ 17 by norm_num)]
  obtain ⟨fo, eo⟩ := op_ma nf fm fd ft (b900 _ (md4.trans (by norm_num)))
    (b900 _ (tb.trans (by norm_num)))
  change Fin64 o at fo
  change |val o - _| ≤ _ at eo
  have eo' : |val o - (val m * val d + val t)| ≤ val m * (301 / 100 / 2 ^ 53) := by
    have n : (3 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 17 + 1 / 2 ^ 42) + 1 / 2 ^ 998 ≤
      301 / 100 / 2 ^ 53 := by norm_num
    have n' := mul_le_mul_of_nonneg_left n m0
    linarith only [eo, n', mul_le_mul_of_nonneg_left (add_le_add mdb tb)
      (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num), m1]
  have ob : |val o| ≤ 4 := by
    have n : (2 : ℝ) * (301 / 100 / 2 ^ 53) + 3 + 1 / 2 ^ 42 ≤ 4 := by norm_num
    linarith only [abs_le_of_sub eo', abs_add_le (val m * val d) (val t), md4, tb, n,
      mul_le_mul_of_nonneg_right m2 (show (0 : ℝ) ≤ 301 / 100 / 2 ^ 53 by norm_num)]
  have ph : |val (m * h)| ≤ 1441 := by
    have n : (1 : ℝ) / 2 ^ 53 * 1440 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [abs_le_of_sub ep, pb, n,
      mul_le_mul_of_nonneg_left pb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)]
  refine ⟨fp, fo, (abs_add_le _ _).trans (by linarith only [ob, ph]), ?_⟩
  have g1 : |val m * (val d - (val l - 1))| ≤ val m * (101 / 100 / 2 ^ 53) := by
    rw [abs_mul, am']; exact mul_le_mul_of_nonneg_left ed' m0
  have g2 : |val m * (val h + val l - lX)| ≤ val m * (1 / 2 ^ 66) := by
    rw [abs_mul, am']; exact mul_le_mul_of_nonneg_left e m0
  have mL : val m * 38 ≤ val m * (lX - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [h39]) m0
  have n : (301 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 290 + 101 / 100 / 2 ^ 53 + 1 / 2 ^ 66 ≤
    1 / 2 ^ 56 * 38 := by norm_num
  have n' := mul_le_mul_of_nonneg_left n m0
  have m290 := mul_le_mul_of_nonneg_right m1 (show (0 : ℝ) ≤ 1 / 2 ^ 290 by positivity)
  rw [abs_le] at eo' et g1 g2 ⊢
  constructor <;> linarith only [n', m290, mL, eo'.1, eo'.2, et.1, et.2, g1.1, g1.2, g2.1, g2.2]

/-- **The huge inputs.** -/
private theorem big_close (nf : Bool) {x : Binary64} (h : lgFarB x) :
    Fin64 x ∧ 2 ^ 57 ≤ val x ∧
      Close64 (((lgFarP nf x).1 + (lgFarP nf x).2) * lgFarS x) (lgam (val x)) 0 := by
  obtain ⟨w1, w2⟩ := B_word h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨lo, pos, -⟩ := le_abs_of_word fx (T := 1080) (by norm_num) (by omega)
  have hi := abs_lt_of_word fx (T := 2036) (by norm_num) (by omega)
  have x0 := pos (by omega)
  rw [show ((1080 : ℕ) : ℤ) - 1023 = 57 by norm_num, abs_of_nonneg x0] at lo
  rw [show ((2036 : ℕ) : ℤ) - 1023 = 1013 by norm_num] at hi
  have x1 : (0 : ℝ) < val x := (two_zpow_pos _).trans_le lo
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo
  obtain ⟨f1, f2, l1, l2, e1⟩ := L_spec nf fx (by rw [abs_of_nonneg x0]; exact hn)
    (hi.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  rw [abs_of_nonneg x0] at e1 hi
  -- `x = 2^k·m`
  obtain ⟨e, f, k1, k2, hf, hw, va⟩ := pos_word fx hn
  obtain ⟨fm, vm⟩ := val_fw_norm (e := 1023) (f := f) (by norm_num) (by norm_num) hf
  obtain ⟨fS, vS⟩ := val_fw_norm (e := e) (f := 0) k1 k2 (by norm_num)
  have em : lgFarM x = fw (1023 * 2 ^ 52 + f) := by unfold lgFarM; rw [show ExecFloat.Binary.toNatBits x % 2 ^ 52 + 0x3ff0000000000000 =
      1023 * 2 ^ 52 + f by omega]
  have eS : lgFarS x = fw (e * 2 ^ 52 + 0) := by unfold lgFarS; rw [show ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 * 2 ^ 52 =
      e * 2 ^ 52 + 0 by omega]
  rw [← em] at fm vm
  rw [← eS] at fS vS
  have vm' : val (lgFarM x) = 1 + f / 2 ^ 52 := by
    rw [vm, show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    push_cast; field_simp; norm_num
  have fr : (f : ℝ) / 2 ^ 52 ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hf.le)
  have fr0 : (0 : ℝ) ≤ (f : ℝ) / 2 ^ 52 := by positivity
  set k : ℤ := (e : ℤ) - 1023 with hk
  have vS' : val (lgFarS x) = 2 ^ k := by
    rw [vS, show (e : ℤ) - 1075 = k - (52 : ℕ) by omega, zpow_sub₀ (two_ne_zero' ℝ), zpow_natCast]
    push_cast; ring
  have xk : val x = val (lgFarM x) * 2 ^ k := by
    rw [va, vm, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 2
    push_cast; omega
  have hk1 : 57 ≤ k := by omega
  have hk2 : k ≤ 1012 := by omega
  set m := lgFarM x with hm
  -- the logarithm
  have x57 : (2 : ℝ) ^ 57 ≤ val x := by
    rw [← zpow_natCast]; exact lo
  have h39 : 39 ≤ Real.log (val x) := by
    have a := Real.log_le_log (two_zpow_pos _) lo
    rw [Real.log_zpow] at a
    have l0 := Real.log_two_gt_d9
    push_cast at a
    linarith only [a, l0]
  set lX := Real.log (val x) with hlX
  obtain ⟨fp, fo, sb, d⟩ := prod_ev nf fm f1 f2 (by linarith only [vm', fr0])
    (by linarith only [vm', fr]) l1 l2 e1 h39
  change Fin64 (lgFarP nf x).1 at fp
  change Fin64 (lgFarP nf x).2 at fo
  change |val (lgFarP nf x).1 + val (lgFarP nf x).2| ≤ 2000 at sb
  change |val (lgFarP nf x).1 + val (lgFarP nf x).2 - val m * (lX - 1)| ≤ _ at d
  -- `log Γ(x) = 2^k·Z`
  have P0 := two_zpow_pos k
  have P57 : (2 : ℝ) ^ 57 ≤ 2 ^ k := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hk1)
  set y := val m * (lX - 1) with hy
  have ylo : lX - 1 ≤ y := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ val m by linarith only [vm', fr0])
      (show 0 ≤ lX - 1 by linarith only [h39])
    linarith only [this]
  have st := stir_far ((pow_le_pow_right₀ (by norm_num) (by norm_num : 52 ≤ 57)).trans x57)
  rw [← lgam_pos_eq x1] at st
  set Y := lgam (val x) with hY
  have hZ : |Y - y * 2 ^ k| ≤ y / 2 ^ 56 * 2 ^ k := by
    have p1 : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith only [Real.pi_gt_three])
    have p2 := Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by linarith only [Real.pi_pos])
    have p3 := Real.pi_le_four
    have e : Real.log (2 * Real.pi) / 2 - lX / 2 = Mathri.Real.stirMain (val x) - y * 2 ^ k := by
      unfold Mathri.Real.stirMain
      rw [← hlX, hy]
      linear_combination -(lX - 1) * xk
    have c : |Mathri.Real.stirMain (val x) - y * 2 ^ k| ≤ lX - 2 := by
      rw [← e, abs_le]; constructor <;> linarith only [p1, p2, p3, h39]
    have t := abs_sub_le Y (Mathri.Real.stirMain (val x)) (y * 2 ^ k)
    have n : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    have u := mul_le_mul_of_nonneg_left P57 (show 0 ≤ y / 2 ^ 56 by
      exact div_nonneg (by linarith only [ylo, h39]) (by positivity))
    have v : y / 2 ^ 56 * 2 ^ 57 = 2 * y := by ring
    linarith only [t, st, c, n, u, v, ylo, h39]
  set Z := Y / 2 ^ k with hZd
  have YZ : Y = Z * 2 ^ k := by rw [hZd, div_mul_cancel₀ _ P0.ne']
  have dZ : |Z - y| ≤ y / 2 ^ 56 := by
    rw [YZ, ← sub_mul, abs_mul, abs_of_pos P0] at hZ
    exact le_of_mul_le_mul_right hZ P0
  have Zlo : y - y / 2 ^ 56 ≤ Z := by linarith only [(abs_le.1 dZ).1]
  have y0 : 0 ≤ y := by linarith only [ylo, h39]
  have y56 : y / 2 ^ 56 ≤ y / 4 := div_le_div_of_nonneg_left y0 (by norm_num) (by norm_num)
  have Z1 : 1 ≤ Z := by linarith only [Zlo, y56, ylo, h39]
  have Za : |Z| = Z := abs_of_nonneg (by linarith only [Z1])
  have f0 := (op_add fp fo (sb.trans le1000)).1
  have c := quick_faithful_fin (Y := Z) f0 (by
    have t := abs_sub_le (val (lgFarP nf x).1 + val (lgFarP nf x).2) y Z
    rw [abs_sub_comm y Z] at t
    rw [Za]
    have n : (1 : ℝ) / 2 ^ 56 * y + y / 2 ^ 56 ≤ 1 / 2 ^ 54 * (y - y / 4) := by
      have : (0 : ℝ) ≤ y / 2 ^ 56 := by positivity
      have e : (1 : ℝ) / 2 ^ 54 * (y - y / 4) = 3 * (y / 2 ^ 56) := by ring
      rw [e]; linarith only [this]
    linarith only [t, d, dZ, n, mul_le_mul_of_nonneg_left (show y - y / 4 ≤ Z by
      linarith only [Zlo, y56]) (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)])
  have rb := sum_le f0 sb
  -- the scale
  have ub : |val ((lgFarP nf x).1 + (lgFarP nf x).2) * val (lgFarS x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vS', abs_mul, abs_of_pos P0]
    have h1 := mul_le_mul (rb.trans (show (2001 : ℝ) ≤ 2 ^ (11 : ℤ) by norm_num))
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2) P0.le (by positivity)
    rwa [← zpow_add₀ (two_ne_zero' ℝ), show (11 : ℤ) + 1012 = 1023 by norm_num] at h1
  have F := mul_fin f0 fS ub
  have gr : OnGrid (val ((lgFarP nf x).1 + (lgFarP nf x).2) * 2 ^ k) := by
    obtain ⟨n, j, e, hn, hj⟩ := onGrid_val f0
    exact ⟨n, j + k, by rw [e, zpow_add₀ (two_ne_zero' ℝ), mul_assoc], hn, by omega⟩
  refine ⟨fx, x57, Or.inl ⟨F, ?_⟩⟩
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have Pk1 : (1 : ℝ) ≤ 2 ^ k := (one_le_pow₀ (by norm_num)).trans P57
  rw [mul_val F, vS', roundAt_of_onGrid gr, YZ, ← sub_mul, abs_mul, abs_of_pos P0, zpow_zero,
    one_mul, ulp_mul_two_zpow k (by rw [Za]; exact small.trans Z1) (by
      rw [abs_mul, Za, abs_of_pos P0]
      exact small.trans (one_le_mul_of_one_le_of_one_le Z1 Pk1))]
  exact mul_le_mul_of_nonneg_right c P0.le

/-- **Within an ulp**, for a `g` that is. -/
theorem lgFar_spec (nf : Bool) {g : Fn1D} (hg : LgammaSpec64 g.run 0) (cold : String) :
    LgammaSpec64 (lgFarFn nf g cold).run 0 := by
  have key : ∀ x, lgFarT x ∨ lgFarB x → Fin64 x ∧ Reg (val x) ∧ val x ≠ 1 ∧ val x ≠ 2 := by
    intro x h
    have t56 : (1 : ℝ) / 2 ^ 56 ≤ 1 := by norm_num
    rcases h with h | h
    · obtain ⟨fx, x0, h1, -⟩ := tiny_close nf h
      refine ⟨fx, fun n hn => ?_, fun e => ?_, fun e => ?_⟩
      · rw [hn, abs_neg, Nat.abs_cast] at h1
        have : n < 1 := by exact_mod_cast h1.trans_le t56
        exact x0 (by rw [hn, show n = 0 by omega]; simp)
      · rw [e, abs_one] at h1; linarith only [h1, t56]
      · rw [e, abs_two] at h1; linarith only [h1, t56]
    · obtain ⟨fx, h1, -⟩ := big_close nf h
      have p : (4 : ℝ) ≤ 2 ^ 57 := by norm_num
      refine ⟨fx, fun n hn => ?_, fun e => ?_, fun e => ?_⟩
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith only [hn, h1, p, this]
      · linarith only [e, h1, p]
      · linarith only [e, h1, p]
  refine ⟨fun x fx reg => ?_, lg_ends_congr hg.2 (fun x hx => ?_) ?_ ?_⟩
  · rw [lgFar_run]
    split_ifs with h hs
    · rcases h with h | h
      · exact (tiny_close nf h).2.2.2
      · have h1 := (big_close nf h).2.1
        rw [lt_iff fx one'.1, one'.2] at hs
        exact absurd hs (not_lt.2 (le_trans (by norm_num) h1))
    · rcases h with h | h
      · have h1 := (tiny_close nf h).2.2.1
        rw [lt_iff fx one'.1, one'.2] at hs
        exact absurd ((le_abs_self _).trans_lt (h1.trans_le (by norm_num))) hs
      · exact (big_close nf h).2.2
    · exact hg.1 x fx reg
  · rw [lgFar_run, ite_eq_right]
    exact fun c => hx ⟨(key x c).1, (key x c).2.1⟩
  · rw [lgFar_run, ite_eq_right]
    exact fun c => (key _ c).2.2.1 val_w1
  · rw [lgFar_run, ite_eq_right]
    exact fun c => (key _ c).2.2.2 val_w2

end Mathri.Lgamma
