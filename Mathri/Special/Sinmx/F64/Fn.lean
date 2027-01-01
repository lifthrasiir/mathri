/-
`sinmx` in binary64 as MathriIR and its correctness, in round-to-nearest, with FMA or without:

    2^-330 ≤ |x| < 2       the kernel `x³·S(x²)` (`Mathri.Special.Sinmx.F64.fmaK`, `nfK`), rounded once
    2 ≤ |x| < 2^53         sin x - x, `sin x` by a program within an ulp: that error is at most half an ulp of the
                           difference
    2^-360 ≤ |x| < 2^-330  the kernel at `x·2^290`, scaled back
    |x| < 2^-360           `∓0`: the value is below half the least subnormal
    otherwise              -x: `|sin x|` is at most an ulp; `∓∞` for `±∞`, NaN for NaN
-/
module

public import Mathri.Special.Sinmx.F64.Ker
public import Mathri.Special.Sinmx.Spec
public import Mathri.Sin.Spec
public import Mathri.IR.Cold
public import Mathri.F64.Word
import Mathri.Special.Sinmx.F64.FmaSpec
import Mathri.Special.Sinmx.F64.NoFmaSpec
import Mathri.Special.Sinmx.F64.Bound
import Mathri.Special.Sinmx.F64.Range
import Mathri.Special.Sinmx.Real
import Mathri.Special.Sinc.F64.Quot
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.PHR
import Mathri.Sin.F64.Core
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathri.F64.Tight

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.Special.Sinmx.Data
open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

/-! ## The program -/

/-- The kernel up to `2`. -/
def mK (b : Bool) (x : Binary64) : Binary64 := if b then fmaK x else nfK x

def mKIR {Γ : List Ty} (b : Bool) : Exp (.f64 :: Γ) .f64 := if b then fmaKIR else nfKIR

theorem mKIR_eval {Γ : List Ty} (b : Bool) (x : Binary64) (ρ : Env Γ) :
    (mKIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = mK b x := by
  cases b
  · exact nfKIR_eval x ρ
  · exact fmaKIR_eval x ρ

/-- The kernel at `x·2^290`, times `2^-870` in two steps, the first exact. -/
def tinyF (b : Bool) (x : Binary64) : Binary64 :=
  mK b (x * d64 0x5210000000000000) * d64 0x3190000000000000 * d64 0x17f0000000000000

def tinyFn (b : Bool) : Fn1D := ⟨"",
  .let_ "y" (.note (.rem "The kernel at x*2^290, times 2^-870 in two steps.") (.mul64 (v# 0) (.f64 0x5210000000000000)))
    (.mul64 (.mul64 (mKIR b) (.f64 0x3190000000000000)) (.f64 0x17f0000000000000))⟩

theorem tinyFn_run (b : Bool) (x : Binary64) : (tinyFn b).run x = tinyF b x := by
  unfold tinyFn tinyF Fn1D.run
  simp only [Exp.evalP, Env.get]
  exact congrArg (fun y : Binary64 => y * d64 0x3190000000000000 * d64 0x17f0000000000000) (mKIR_eval b _ _)

/-- `c ≤ w < c + d` for a word. -/
def In (w c d : BitVec 64) : Prop := (w - c).toNat < d.toNat

instance (w c d : BitVec 64) : Decidable (In w c d) := inferInstanceAs (Decidable (_ < _))

/-- The model, `sinS` a sine. -/
def sF (b : Bool) (sinS : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if In (absW x) 0x2b50000000000000#64 0x14b0000000000000#64 then mK b x
  else if In (absW x) 0x4000000000000000#64 0x0340000000000000#64 then sinS x - x
  else if In (absW x) 0x2970000000000000#64 0x01e0000000000000#64 then tinyF b x
  else if (absW x).toNat < (0x2970000000000000#64).toNat then x * d64 0x8000000000000000 else -x

/-- The program. -/
def sFn (b : Bool) (name sname tname : String) (sinS : Fn1D) : Fn1D := ⟨name,
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [a, x]
  (.ite (.ult (.isub (v# 0) (.word 0x2b50000000000000#64)) (.word 0x14b0000000000000#64))
    (.note (.rem "2^-330 <= |x| < 2: x^3 times a polynomial near (sin x - x)/x^3.") (.let_ "" (v# 1) (mKIR b)))
  (.ite (.ult (.isub (v# 0) (.word 0x4000000000000000#64)) (.word 0x0340000000000000#64))
    (.note (.rem "2 <= |x| < 2^53: the error of the sine is at most half an ulp of the difference.")
      (.sub64 (.call (ps := [.f64]) sname .dontCare sinS.body (.tcons (v# 1) .tnil) (params := ["x"])) (v# 1)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x2970000000000000#64)) (.word 0x01e0000000000000#64)) false)
    ((tinyFn b).cold tname (v# 1))
    (.let_ "tiny" (.note (.rem "|x| < 2^-360: the result underflows to 0. |x| >= 2^53, infinities, NaN: -x.")
      (.mul64 (v# 1) (.f64 0x8000000000000000)))
    (.let_ "big" (.neg64 (v# 2))
      (.ite (.ult (v# 2) (.word 0x2970000000000000#64)) (v# 1) (v# 0)))))))⟩

theorem sFn_run (b : Bool) (name sname tname : String) (sinS : Fn1D) (x : Binary64) :
    (sFn b name sname tname sinS).run x = sF b sinS.run x := by
  unfold sFn sF Fn1D.run
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (mKIR_eval b x _) (if_congr Iff.rfl rfl (if_congr Iff.rfl (tinyFn_run b x) rfl))

/-! ## Its correctness -/

/-- The kernel before its last rounding. -/
private theorem mK_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-330 : ℤ) ≤ |val x|)
    (h2 : |val x| ≤ 2) : ∃ v : ℝ, Fin64 (mK b x) ∧ val (mK b x) = Model.roundAt fmt v ∧
      |v - sinmxR (val x)| ≤ 1 / 2 ^ 53 * (|val x| * (val x * val x) * (23 / 1000 + val x * val x * (95 / 10000))) := by
  obtain ⟨-, Z4, -⟩ := sizes h1 h2
  have q := (polyD_sinmx Z4).1
  have key : ∃ v : ℝ, Fin64 (mK b x) ∧ val (mK b x) = Model.roundAt fmt v ∧
      |v - val x * (val x * val x * polyD (val x * val x))| ≤
        1 / 2 ^ 53 * (|val x| * (val x * val x) * (3 / 1000 + val x * val x * (95 / 10000))) := by
    cases b
    · exact nfK_spec fx h1 h2
    · exact fmaK_spec fx h1 h2
  obtain ⟨v, f, e, h⟩ := key
  refine ⟨v, f, e, ?_⟩
  have t := abs_sub_le v (val x * (val x * val x * polyD (val x * val x))) (sinmxR (val x))
  linarith only [t, h, q]

/-- From `2^-330` to `2`. -/
private theorem mid_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-330 : ℤ) ≤ |val x|)
    (h2 : |val x| ≤ 2) : Fin64 (mK b x) ∧ |val (mK b x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  obtain ⟨v, f, e, h⟩ := mK_spec b fx h1 h2
  obtain ⟨-, Z4, -⟩ := sizes h1 h2
  have q := (polyD_sinmx Z4).2
  refine ⟨f, ?_⟩
  rw [e]
  refine rn_one (h.trans ?_)
  have u1 := ulp_ge (sinmxR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have T0 := mul_nonneg (abs_nonneg (val x)) (mul_self_nonneg (val x))
  have a := mul_le_mul_of_nonneg_left (show 23 / 1000 + val x * val x * (95 / 10000) ≤ (1 / 16 : ℝ) by
    linarith only [Z4]) T0
  linarith only [a, q, u1]

/-- The cube near `0`. -/
private theorem cube {Y : ℝ} (h : |Y| ≤ 2 ^ (-40 : ℤ)) : |sinmxR Y - -(Y ^ 3 / 6)| ≤ 1 / 2 ^ 70 * |Y ^ 3 / 6| := by
  obtain ⟨S, e, hS⟩ := sinmx_S Y
  have z0 := sq_nonneg Y
  have z1 : Y ^ 2 ≤ 1 / 2 ^ 80 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  have k : ∀ i : ℕ, 0 ≤ (Y ^ 2) ^ (i + 1) ∧ (Y ^ 2) ^ (i + 1) ≤ 1 / 2 ^ 80 := fun i => by
    refine ⟨pow_nonneg z0 _, ?_⟩
    calc (Y ^ 2) ^ (i + 1) = (Y ^ 2) ^ i * Y ^ 2 := pow_succ _ _
      _ ≤ 1 * (1 / 2 ^ 80) := mul_le_mul (pow_le_one₀ z0 (z1.trans (by norm_num))) z1 z0 (by norm_num)
      _ = _ := one_mul _
  have a1 := k 0
  have a2 := k 1
  have a3 := k 2
  have a4 := k 3
  have a5 := k 4
  have a6 := k 5
  have a7 := k 6
  have a8 := k 7
  have a9 := k 8
  have a10 := k 9
  have a11 := k 10
  simp only [Nat.reduceAdd] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have t : |S + 1 / 6| ≤ 1 / 2 ^ 73 := by
    have b := abs_le.1 (hS.trans (show _ ≤ (1 / 2 ^ 80 : ℝ) by
      rw [div_le_iff₀ (by norm_num)]; exact a11.2.trans (by norm_num)))
    unfold Data.tay at b
    rw [abs_le]
    constructor <;>
      linarith only [b.1, b.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2,
        a8.1, a8.2, a9.1, a9.2, a10.1, a10.2]
  rw [e, show Y ^ 3 * S - -(Y ^ 3 / 6) = Y ^ 3 / 6 * (6 * (S + 1 / 6)) by ring, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith only [t]

private theorem pw {w : ℕ} {q : ℚ} {e : ℤ} (h : decodes w q = true) (hq : (q : ℝ) = 2 ^ e) :
    Fin64 (d64 w) ∧ val (d64 w) = 2 ^ e := by
  obtain ⟨f, v⟩ := of_decodes h; exact ⟨f, v.trans hq⟩

/-- From `2^-360` to `2^-330`. -/
private theorem tiny_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-360 : ℤ) ≤ |val x|)
    (h2 : |val x| ≤ 2 ^ (-330 : ℤ)) :
    Fin64 (tinyF b x) ∧ |val (tinyF b x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  obtain ⟨f1, v1⟩ := pw (w := 0x5210000000000000) (q := 2 ^ 290) (e := 290) (by decide +kernel)
    (by push_cast; norm_cast)
  obtain ⟨f2, v2⟩ := pw (w := 0x3190000000000000) (q := 1 / 2 ^ 230) (e := -230) (by decide +kernel)
    (by push_cast; rw [zpow_neg, one_div]; norm_cast)
  obtain ⟨f3, v3⟩ := pw (w := 0x17f0000000000000) (q := 1 / 2 ^ 640) (e := -640) (by decide +kernel)
    (by push_cast; rw [zpow_neg, one_div]; norm_cast)
  have p1 := two_zpow_pos 290
  have p2 := two_zpow_pos (-230)
  have p3 := two_zpow_pos (-640)
  -- `y`
  have hy1 : (2 : ℝ) ^ (-70 : ℤ) ≤ |val x * 2 ^ (290 : ℤ)| := by
    rw [abs_mul, abs_of_pos p1, show (-70 : ℤ) = -360 + 290 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right h1 p1.le
  have hy2 : |val x * 2 ^ (290 : ℤ)| ≤ 2 ^ (-40 : ℤ) := by
    rw [abs_mul, abs_of_pos p1, show (-40 : ℤ) = -330 + 290 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right h2 p1.le
  obtain ⟨fy, vy⟩ := mul_ok fx f1 (by rw [v1]; exact hy2.trans (by norm_num))
  have gy : OnGrid (val x * 2 ^ (290 : ℤ)) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fx
    exact ⟨m, e + 290, by rw [hv, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩
  rw [v1, roundAt_of_onGrid gy] at vy
  unfold tinyF
  obtain ⟨y, hy⟩ : ∃ t : Binary64, x * d64 0x5210000000000000 = t := ⟨_, rfl⟩
  rw [hy] at fy vy ⊢
  have hY2 : |val y| ≤ 2 ^ (-40 : ℤ) := by rw [vy]; exact hy2
  have hY1 : (2 : ℝ) ^ (-70 : ℤ) ≤ |val y| := by rw [vy]; exact hy1
  obtain ⟨v, fk, ek, hk⟩ := mK_spec b fy ((zp (by norm_num)).trans hY1) (hY2.trans (by norm_num))
  -- everything against `C = |y|³/6`
  have hc := cube hY2
  have hcx := cube (h2.trans (zp (by norm_num)))
  have eC : |val y| * (val y * val y) = 6 * |val y ^ 3 / 6| := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), ← abs_mul_abs_self (val y)]; ring
  have yy : val y * val y ≤ 1 / 100 := by
    rw [← abs_mul_abs_self (val y)]
    exact (mul_le_mul hY2 hY2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have C0 : (2 : ℝ) ^ (-213 : ℤ) ≤ |val y ^ 3 / 6| := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), le_div_iff₀ (by norm_num)]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hY1 3)
    norm_num
  have hv : |v - -(val y ^ 3 / 6)| ≤ 1 / 2 ^ 53 * (15 / 100 * |val y ^ 3 / 6|) := by
    have t := abs_sub_le v (sinmxR (val y)) (-(val y ^ 3 / 6))
    rw [eC] at hk
    have a := mul_le_mul_of_nonneg_left yy (abs_nonneg (val y ^ 3 / 6))
    have c := abs_nonneg (val y ^ 3 / 6)
    linarith only [t, hk, hc, a, c]
  have hvb : (2 : ℝ) ^ (-214 : ℤ) ≤ |v| := by
    have a := abs_sub_abs_le_abs_sub (-(val y ^ 3 / 6)) v
    rw [abs_sub_comm, abs_neg] at a
    have e : (2 : ℝ) ^ (-213 : ℤ) = 2 * 2 ^ (-214 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
    have c := two_zpow_pos (-214)
    rw [e] at C0
    generalize (2 : ℝ) ^ (-214 : ℤ) = q at *
    linarith only [a, hv, C0, c]
  -- the first scaling, exact
  have hvs : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (-230 : ℤ)| := by
    rw [abs_mul, abs_of_pos p2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hvb p2.le)
    rw [← zpow_add₀ (by norm_num)]; exact zp (by norm_num)
  have es := roundAt_mul_two_zpow (-230) ((zp (by norm_num)).trans hvb) hvs
  have bk : |val (mK b y)| ≤ 1 := by
    rw [ek]
    have a := abs_le_of_sub (err v)
    have c := abs_le_of_sub hv
    have d : |val y ^ 3 / 6| ≤ 1 / 100 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hY2 3).trans (by norm_num)
    have q : η ≤ 1 / 2 ^ 200 := η_le
    rw [abs_neg] at c
    linarith only [a, c, d, q]
  have le1 : ∀ {k : ℤ}, k ≤ 0 → (2 : ℝ) ^ k ≤ 1 := fun h => zpow_le_one_of_nonpos₀ (by norm_num) h
  obtain ⟨g1, w1⟩ := mul_ok fk f2 (by
    rw [v2]; exact (pm bk (show |(2 : ℝ) ^ (-230 : ℤ)| ≤ 1 by rw [abs_of_pos p2]; exact le1 (by norm_num))).trans
      (by norm_num))
  rw [v2, ek, ← es, roundAt_of_onGrid (onGrid_roundAt _)] at w1
  have b1 : |val (mK b y * d64 0x3190000000000000)| ≤ 1 := by
    rw [w1, es, abs_mul, abs_of_pos p2, ← ek]
    exact (mul_le_mul bk (le1 (by norm_num)) p2.le (by norm_num)).trans (by norm_num)
  obtain ⟨g2, w2⟩ := mul_ok g1 f3 (by
    rw [v3]; exact (pm b1 (show |(2 : ℝ) ^ (-640 : ℤ)| ≤ 1 by rw [abs_of_pos p3]; exact le1 (by norm_num))).trans
      (by norm_num))
  refine ⟨g2, ?_⟩
  rw [w2, w1, v3]
  -- the second
  have p4 := two_zpow_pos 640
  have e6 : (2 : ℝ) ^ (640 : ℤ) * 2 ^ (-640 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have ecx : -(val x ^ 3 / 6) * 2 ^ (640 : ℤ) = -(val y ^ 3 / 6) * 2 ^ (-230 : ℤ) := by
    have : (2 : ℝ) ^ (640 : ℤ) = 2 ^ (290 : ℤ) * 2 ^ (290 : ℤ) * 2 ^ (290 : ℤ) * 2 ^ (-230 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
    rw [vy, this]; ring
  have hV : |v * 2 ^ (-230 : ℤ) - sinmxR (val x) * 2 ^ (640 : ℤ)| ≤
      1 / 2 ^ 55 * |sinmxR (val x) * 2 ^ (640 : ℤ)| ∧ sinmxR (val x) * 2 ^ (640 : ℤ) ≠ 0 := by
    have a1 : |v * 2 ^ (-230 : ℤ) - -(val y ^ 3 / 6) * 2 ^ (-230 : ℤ)| ≤
        1 / 2 ^ 53 * (15 / 100 * (|val y ^ 3 / 6| * 2 ^ (-230 : ℤ))) := by
      rw [← sub_mul, abs_mul, abs_of_pos p2]
      exact (mul_le_mul_of_nonneg_right hv p2.le).trans (le_of_eq (by ring))
    have a2 : |sinmxR (val x) * 2 ^ (640 : ℤ) - -(val y ^ 3 / 6) * 2 ^ (-230 : ℤ)| ≤
        1 / 2 ^ 70 * (|val y ^ 3 / 6| * 2 ^ (-230 : ℤ)) := by
      have k : |val x ^ 3 / 6| * 2 ^ (640 : ℤ) = |val y ^ 3 / 6| * 2 ^ (-230 : ℤ) := by
        have := congrArg abs ecx
        rwa [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos p4, abs_of_pos p2] at this
      rw [← ecx, ← sub_mul, abs_mul, abs_of_pos p4, ← k]
      exact (mul_le_mul_of_nonneg_right hcx p4.le).trans (le_of_eq (by ring))
    have a3 : 0 < |val y ^ 3 / 6| * 2 ^ (-230 : ℤ) := mul_pos ((two_zpow_pos _).trans_le C0) p2
    have a4 := abs_sub_abs_le_abs_sub (-(val y ^ 3 / 6) * 2 ^ (-230 : ℤ)) (sinmxR (val x) * 2 ^ (640 : ℤ))
    rw [abs_sub_comm, abs_mul (-(val y ^ 3 / 6)), abs_neg, abs_of_pos p2] at a4
    have a5 := abs_sub_le (v * 2 ^ (-230 : ℤ)) (-(val y ^ 3 / 6) * 2 ^ (-230 : ℤ))
      (sinmxR (val x) * 2 ^ (640 : ℤ))
    rw [abs_sub_comm (-(val y ^ 3 / 6) * 2 ^ (-230 : ℤ))] at a5
    generalize |val y ^ 3 / 6| * 2 ^ (-230 : ℤ) = C at *
    refine ⟨by linarith only [a1, a2, a3, a4, a5], fun h => ?_⟩
    rw [h, abs_zero] at a4
    rw [h] at a2
    linarith only [a2, a3, a4]
  have r := Mathri.Special.Sinc.scale_spec hV.2 hV.1
  rwa [mul_assoc, e6, mul_one] at r

/-- From `2` to `2^53`. -/
private theorem sub_spec {sinS : Binary64 → Binary64} (hs : Mathri.Sin.SinSpec64 sinS 0) {x : Binary64}
    (fx : Fin64 x) (h1 : 2 ≤ |val x|) (h2 : |val x| ≤ 2 ^ 60) :
    Fin64 (sinS x - x) ∧ |val (sinS x - x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  obtain ⟨fs, es⟩ := hs.1 x fx
  rw [zpow_zero, one_mul] at es
  have hS : |Real.sin (val x)| ≤ 1 := Real.abs_sin_le_one _
  -- `|sin x| < 1`, so its ulp is at most `2^-53`
  have hS' : |Real.sin (val x)| < 2 ^ (0 : ℤ) := by
    have c := Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
    have c' := mul_self_le_mul_self (by norm_num) c
    rw [abs_mul_abs_self] at c'
    have e := Real.sin_sq_add_cos_sq (val x)
    rw [zpow_zero, abs_lt]
    constructor <;> nlinarith only [c', e, abs_le.1 hS]
  have h0 : Real.sin (val x) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity)
    (Mathri.Sin.d1_sin_lower (onGrid_val fx) (le_trans (by norm_num) h1) (Mathri.Sin.abs_val_lt_1024 fx)))
  have hu : ulp (Real.sin (val x)) ≤ 2 ^ (-53 : ℤ) := ulp_le_of_lt h0 (by norm_num) hS'
  have hF : (2 : ℝ) ^ (0 : ℤ) ≤ |sinmxR (val x)| := by
    have := sinmx_ge (val x); rw [zpow_zero]; linarith only [this, h1]
  have hU := ulp_ge_pow hF
  norm_num at hu hU
  have bs : |val (sinS x)| ≤ 2 := by
    have := abs_le_of_sub es; linarith only [this, hS, hu]
  obtain ⟨f, v⟩ := sub_ok fs fx ((abs_sub _ _).trans ((add_le_add bs h2).trans (by norm_num)))
  refine ⟨f, ?_⟩
  rw [v]
  refine rn_one ?_
  rw [show val (sinS x) - val x - sinmxR (val x) = val (sinS x) - Real.sin (val x) by unfold sinmxR; ring]
  linarith only [es, hu, hU]

/-- Below `2^-360` the value is within an ulp of `0`. -/
theorem small_ulp {X : ℝ} (h : |X| < 2 ^ (-360 : ℤ)) : |sinmxR X| ≤ ulp (sinmxR X) := by
  refine le_trans ?_ (ulp64_ge_min _)
  have c := cube (h.le.trans (zp (by norm_num)))
  have d := abs_le_of_sub c
  rw [abs_neg] at d
  have e : |X ^ 3 / 6| ≤ 1 / 6 * 2 ^ (-1080 : ℤ) := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := pow_le_pow_left₀ (abs_nonneg _) h.le 3
    rw [show ((2 : ℝ) ^ (-360 : ℤ)) ^ 3 = 2 ^ (-1080 : ℤ) by rw [← zpow_natCast, ← zpow_mul]; norm_num] at this
    generalize (2 : ℝ) ^ (-1080 : ℤ) = q at *
    linarith only [this]
  have g : (2 : ℝ) ^ (-1080 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zp (by norm_num)
  have g0 := two_zpow_pos (-1080)
  generalize (2 : ℝ) ^ (-1080 : ℤ) = q at *
  linarith only [d, e, g, g0]

/-- Below `2^-360`. -/
private theorem zero_spec {x : Binary64} (fx : Fin64 x) (h : |val x| < 2 ^ (-360 : ℤ)) :
    Fin64 (x * d64 0x8000000000000000) ∧
      |val (x * d64 0x8000000000000000) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v0
  obtain ⟨f, v⟩ := mul_ok fx f0 (by rw [show val (d64 0x8000000000000000) = _ from v0, mul_zero, abs_zero]; positivity)
  refine ⟨f, ?_⟩
  rw [v, show val (d64 0x8000000000000000) = _ from v0, mul_zero, roundAt_of_onGrid onGrid_zero, zero_sub, abs_neg]
  exact small_ulp h

/-- From `2^53` on. -/
theorem big_spec {x : Binary64} (fx : Fin64 x) (h : (2 : ℝ) ^ (53 : ℤ) ≤ |val x|) :
    Fin64 (-x) ∧ |val (-x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  refine ⟨neg_fin fx, ?_⟩
  rw [val_neg fx, show -val x - sinmxR (val x) = -Real.sin (val x) by unfold sinmxR; ring, abs_neg]
  have := ulp_ge_pow (v := sinmxR (val x)) (E := 52) (by
    have := sinmx_ge (val x); norm_num at h ⊢; linarith only [this, h])
  norm_num at this
  exact (Real.abs_sin_le_one _).trans this

theorem isNaN_neg (z : Binary64) : ExecFloat.Binary.isNaN (-z) = ExecFloat.Binary.isNaN z := by
  unfold ExecFloat.Binary.isNaN
  rw [ExecFloat.Binary.toModel_neg, Model.isNaN_neg]

theorem in_iff (x : Binary64) {c d : BitVec 64} (h : c.toNat + d.toNat < 2 ^ 63) :
    In (absW x) c d ↔ c.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c.toNat + d.toNat := by
  unfold In
  rw [BitVec.toNat_sub, sp64_absW]
  omega

/-- `|x|` against a power of two, by the words. -/
theorem cmp {x : Binary64} (fx : Fin64 x) {c : ℕ} {e : ℤ} (hc : 2 ^ 52 ≤ c) (he : wordAbs c = 2 ^ e) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < 2 ^ e) ∧
      (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → 2 ^ e ≤ |val x|) := by
  obtain ⟨a, b, d⟩ := word_cmp fx hc
  rw [he] at a b d
  exact ⟨a, fun h => h.lt_or_eq.elim (fun h => (d h).le) (fun h => (b h.symm).ge)⟩

private theorem w1 : wordAbs 0x2b50000000000000 = 2 ^ (-330 : ℤ) := by unfold wordAbs; norm_num
private theorem w2 : wordAbs 0x4000000000000000 = 2 ^ (1 : ℤ) := by unfold wordAbs; norm_num
private theorem w3 : wordAbs 0x4340000000000000 = 2 ^ (53 : ℤ) := by unfold wordAbs; norm_num
private theorem w4 : wordAbs 0x2970000000000000 = 2 ^ (-360 : ℤ) := by unfold wordAbs; norm_num

private theorem n1 : (0x2b50000000000000#64).toNat = 0x2b50000000000000 := rfl
private theorem n1' : (0x14b0000000000000#64).toNat = 0x14b0000000000000 := rfl
private theorem n2 : (0x4000000000000000#64).toNat = 0x4000000000000000 := rfl
private theorem n2' : (0x0340000000000000#64).toNat = 0x0340000000000000 := rfl
private theorem n3 : (0x2970000000000000#64).toNat = 0x2970000000000000 := rfl
private theorem n3' : (0x01e0000000000000#64).toNat = 0x01e0000000000000 := rfl

private theorem sF_fin (b : Bool) {sinS : Binary64 → Binary64} (hs : Mathri.Sin.SinSpec64 sinS 0) {x : Binary64}
    (fx : Fin64 x) : Fin64 (sF b sinS x) ∧ |val (sF b sinS x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  have c1 := cmp fx (by norm_num) w1
  have c2 := cmp fx (by norm_num) w2
  have c3 := cmp fx (by norm_num) w3
  have c4 := cmp fx (by norm_num) w4
  unfold sF
  split_ifs with h1 h2 h3 h4
  · have h := (in_iff x (by decide)).1 h1
    simp only [n1, n1'] at h
    exact mid_spec b fx (c1.2 h.1) ((c2.1 (by omega)).le.trans (by norm_num))
  · have h := (in_iff x (by decide)).1 h2
    simp only [n2, n2'] at h
    exact sub_spec hs fx (le_trans (by norm_num) (c2.2 h.1)) ((c3.1 (by omega)).le.trans (by norm_num))
  · have h := (in_iff x (by decide)).1 h3
    simp only [n3, n3'] at h
    exact tiny_spec b fx (c4.2 h.1) (c1.1 (by omega)).le
  · rw [sp64_absW] at h4
    exact zero_spec fx (c4.1 h4)
  · rw [in_iff x (by decide)] at h1 h2 h3
    rw [sp64_absW] at h4
    simp only [n1, n1', n2, n2', n3, n3'] at h1 h2 h3 h4
    exact big_spec fx (c3.2 (by omega))

private theorem sF_off (b : Bool) (sinS : Binary64 → Binary64) {x : Binary64}
    (h1 : ¬ In (absW x) 0x2b50000000000000#64 0x14b0000000000000#64)
    (h2 : ¬ In (absW x) 0x4000000000000000#64 0x0340000000000000#64)
    (h3 : ¬ In (absW x) 0x2970000000000000#64 0x01e0000000000000#64) :
    sF b sinS x =
      if (absW x).toNat < (0x2970000000000000#64).toNat then x * d64 0x8000000000000000 else -x := by
  unfold sF; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- **The program is within one ulp of `sin x - x`.** -/
theorem sFn_spec (b : Bool) (name sname tname : String) {sinS : Fn1D} (hs : Mathri.Sin.SinSpec64 sinS.run 0) :
    Spec64 (sFn b name sname tname sinS).run 0 := by
  rw [show (sFn b name sname tname sinS).run = sF b sinS.run from funext (sFn_run b name sname tname sinS)]
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]; exact sF_fin b hs hx
  · rw [sF_off b _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [sF_off b _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [sF_off b _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [sF_off b _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel
  · have h := sp64_nan_word hx
    have k : ∀ {c d : BitVec 64}, c.toNat + d.toNat ≤ 0x7ff0000000000000 → ¬ In (absW x) c d := fun h' hc => by
      rw [in_iff x (by omega)] at hc
      omega
    rw [sF_off b _ (k (by decide)) (k (by decide)) (k (by decide)), ite_eq_right (by
      rw [sp64_absW]
      rw [show (0x2970000000000000#64).toNat = 0x2970000000000000 from rfl]; omega), isNaN_neg]
    exact hx

end Mathri.Special.Sinmx.F64
