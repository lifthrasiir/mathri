/-
`compoundn` off the range of its reduction (`Mathri.Compoundn.F64.cnG`): `cnW` lets in every finite `x > -1` but
`0`, with `0 < |n| ≤ 2^53`, and `tiny1`, `tiny2` run a kernel where `|x|` allows it. Below that range, for
`|n·x| < 2^-57`, `(1 + x)^n` rounds to `1` and lies between `1` and its neighbour on the side of `n·x`. Above it,
from `2^898` up, it is off the range of binary64 for `|n| ≥ 2`. What is left has the flag of the cold path.
-/
module

public import Mathri.Compoundn.F64.FsRed
import Mathri.Pow.F64.Far
import Mathri.Exp2.F64.CR.Spec
import Mathri.F64.EndsW
import Mathri.F64.EndsX
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Pow.F64.CR.FnEval
import Mathri.Pow.F64.CR.SpecN
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs

set_option exponentiation.threshold 2000

/-! ## The guards -/

/-- `x > -1` finite, not `0`, `0 < |n| ≤ 2^53`, on `[n, x]`. -/
def cnW : Exp [.u64, .f64] .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 1)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64)))
    (.ite (.ult (.iadd (v# 0) (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- The range of `|x|` in `cnG`. -/
def cnX : Exp [.u64, .f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64))
    (.word 0x3b40000000000000#64)

private theorem or_swap {a a' b c d : BitVec 64} (h : decide ((((a ||| b) ||| c) ||| d) = 0#64) = true)
    (ha : a' = 0#64) : decide ((((a' ||| b) ||| c) ||| d) = 0#64) = true := by
  obtain ⟨h123, h4⟩ := or_zero (of_decide_eq_true h)
  obtain ⟨h12, h3⟩ := or_zero h123
  obtain ⟨-, h2⟩ := or_zero h12
  rw [ha, h2, h3, h4]; decide

theorem cnG_of {x : Binary64} {n : BitVec 64} (h : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (hx : cnX.evalP P0 (.cons n (.cons x .nil)) = true) : cnG.evalP P0 (.cons n (.cons x .nil)) = true := by
  simp only [cnW, cnX, cnG, Exp.evalP, Env.get] at h hx ⊢
  exact or_swap h (ite_eq_left hx)

theorem cnW_dom {x : Binary64} {n : BitVec 64} (h : cnW.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧ |n.toInt| ≤ 2 ^ 53 := by
  obtain ⟨h123, h4⟩ := or_zero (of_decide_eq_true h)
  obtain ⟨h12, h3⟩ := or_zero h123
  obtain ⟨h1, h2⟩ := or_zero h12
  have h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
    (0x7fefffffffffffff#64).toNat := ite_zero h1
  have h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat :=
    ite_zero h2
  have h3 : (n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat := ite_zero h3
  have hn0 : n ≠ 0#64 := fun e => by
    rw [e] at h4; exact absurd h4 (by change ¬ (1#64 = 0#64); decide)
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at h2
  have w1 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have w2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have v3 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  obtain ⟨c3, -, -⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
  obtain ⟨-, -, s3, s4⟩ := val_word_sign x fx
  refine ⟨fx, ?_, fun e => ?_, hn0, ?_⟩
  · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with g | g
    · have := (val_word_sign x fx).1 g; linarith only [this]
    · have g' := c3 (by omega)
      rw [v3] at g'
      exact (abs_lt.1 g').1
  · have := word_zero fx e; omega
  · rw [BitVec.toNat_add, show (0x20000000000000#64).toNat = 0x20000000000000 from rfl,
      show (0x40000000000001#64).toNat = 0x40000000000001 from rfl] at h3
    rw [BitVec.toInt_eq_toNat_cond, abs_le]
    have := n.isLt
    split_ifs <;> constructor <;> omega

/-! ## Next to `1` -/

/-- `n·x`. -/
def cnP (x : Binary64) (n : BitVec 64) : Binary64 := cvt64F n * x

/-- `|n·x| < 2^-57`. -/
def cnNear (x : Binary64) (n : BitVec 64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cnP x n)) &&& 0x7fffffffffffffff#64).toNat <
    (0x3c60000000000000#64).toNat)

private theorem tiny_le {x : Binary64} (fx : Fin64 x) (x0 : val x ≠ 0) : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fx
  have m0 : m ≠ 0 := fun g => x0 (by rw [h, g, Int.cast_zero, zero_mul])
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
  rw [h, abs_mul, abs_of_pos (two_zpow_pos e)]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (two_zpow_pos e).le m1)

/-- The sign of `m·log2(1 + s)`. -/
private theorem sgn {m s : ℝ} (s1 : -1 < s) :
    (0 < m * s → 0 < m * Real.logb 2 (1 + s)) ∧ (m * s < 0 → m * Real.logb 2 (1 + s) < 0) := by
  have pos : 0 < s → 0 < Real.logb 2 (1 + s) := fun h => Real.logb_pos (by norm_num) (by linarith only [h])
  have neg : s < 0 → Real.logb 2 (1 + s) < 0 := fun h =>
    Real.logb_neg (by norm_num) (by linarith only [s1]) (by linarith only [h])
  constructor
  · intro h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_pos a (pos b)
    · exact mul_pos_of_neg_of_neg a (neg b)
  · intro h
    rcases mul_neg_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_neg_of_pos_of_neg a (neg b)
    · exact mul_neg_of_neg_of_pos a (pos b)

private theorem near {x : Binary64} {n : BitVec 64} (h : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (hp : cnNear x n = true) : Fin64 (cnP x n) ∧ |val x| ≤ 1 / 2 ^ 56 ∧
      |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| < 1 / 2 ^ 56 ∧
      (0 < val (cnP x n) → 0 < (n.toInt : ℝ) * Real.logb 2 (1 + val x)) ∧
      (¬ 0 < val (cnP x n) → (n.toInt : ℝ) * Real.logb 2 (1 + val x) < 0) := by
  obtain ⟨fx, x1, x0, n0, hn⟩ := cnW_dom h
  obtain ⟨fy, vy⟩ := cvt64_small hn
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => n0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  obtain ⟨fp, hp⟩ := Fs.fs_lt (by decide) (by decide) (of_decide_eq_true hp)
  rw [show wordAbs (0x3c60000000000000#64).toNat = 1 / 2 ^ 57 by
    change wordAbs 0x3c60000000000000 = 1 / 2 ^ 57; unfold wordAbs; norm_num] at hp
  have vp := mul_val fp
  rw [vy] at vp
  have ep := weaken_η (roundAt_err ((n.toInt : ℝ) * val x))
  rw [← vp] at ep
  change |val (cnP x n) - _| ≤ _ at ep
  change val (cnP x n) = _ at vp
  have a := abs_sub_abs_le_abs_sub ((n.toInt : ℝ) * val x) (val (cnP x n))
  rw [abs_sub_comm] at a
  have b : |(n.toInt : ℝ) * val x| ≤ 101 / 100 / 2 ^ 57 := by
    linarith only [a, ep, hp, abs_nonneg ((n.toInt : ℝ) * val x)]
  have t := tiny_le fx x0
  have q : |val x| ≤ |(n.toInt : ℝ) * val x| := by
    rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) hn1
  have xb : |val x| ≤ 1 / 2 ^ 56 := by linarith only [q, b]
  obtain ⟨s1, s2⟩ := sgn (m := n.toInt) x1
  have g0 : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by
    have := onGrid_of_int 1 (-1074) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  refine ⟨fp, xb, ?_, fun g => s1 ?_, fun g => s2 ?_⟩
  · have l := Mathri.Real.abs_logb2_one_add_le (xb.trans (by norm_num))
    have m := mul_le_mul_of_nonneg_left l (abs_nonneg (n.toInt : ℝ))
    rw [← abs_mul, mul_left_comm, ← abs_mul (n.toInt : ℝ) (val x)] at m
    linarith only [m, b]
  · by_contra hc
    have := Model.roundAt_mono fmt (not_lt.1 hc)
    rw [← vp, roundAt_of_onGrid onGrid_zero] at this
    exact absurd g (not_lt.2 this)
  · refine lt_of_le_of_ne (not_lt.1 fun hc => g ?_) (mul_ne_zero (fun e => ?_) x0)
    · rw [abs_of_pos hc] at q
      have := Model.roundAt_mono fmt (t.trans q)
      rw [← vp, roundAt_of_onGrid g0] at this
      exact (two_zpow_pos _).trans_le this
    · rw [e, abs_zero] at hn1; norm_num at hn1

/-- `2^X` for a tiny `X`. -/
private theorem one_rn {X : ℝ} (h : |X| < 1 / 2 ^ 56) : Model.roundAt fmt ((2 : ℝ) ^ X) = 1 :=
  Mathri.Exp2.roundAt_two_rpow_tiny64 h

private theorem one64 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The neighbours of `1`. -/
private theorem one_in {X : ℝ} (h : |X| < 1 / 2 ^ 56) :
    (0 < X → EnclX (d64 w1) (d64 0x3ff0000000000001) ((2 : ℝ) ^ X)) ∧
      (X < 0 → EnclX (d64 0x3fefffffffffffff) (d64 w1) ((2 : ℝ) ^ X)) := by
  have r := one_rn h
  have o1 := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
  have o0 := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  constructor
  · intro g
    refine enclX_step64 (L := 0x3ff0000000000000) (by norm_num) ?_ (.inr ?_)
    · change val (d64 w1) < _; rw [one64.2]; exact Real.one_lt_rpow (by norm_num) g
    · by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [r, roundAt_of_onGrid (onGrid_val o1.1)] at this
      change val (d64 0x3ff0000000000001) ≤ 1 at this
      rw [o1.2] at this; norm_num at this
  · intro g
    refine enclX_step64 (L := 0x3fefffffffffffff) (by norm_num) ?_ (.inr ?_)
    · by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [r, roundAt_of_onGrid (onGrid_val o0.1)] at this
      change 1 ≤ val (d64 0x3fefffffffffffff) at this
      rw [o0.2] at this; norm_num at this
    · change _ < val (d64 w1); rw [one64.2]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) g

private theorem one_add {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 56) :
    Fin64 (d64 w1 + x) ∧ val (d64 w1 + x) = 1 := by
  have e : val (d64 w1) + val x = 1 + val x := by rw [one64.2]
  obtain ⟨a, b⟩ := abs_le.1 h
  have f := add_fin one64.1 fx (by
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_one]; exact (add_le_add le_rfl h).trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [add_val f, e]
  have r := round_nearest (onGrid_int 1 (by norm_num)) (1 + val x)
  rw [Int.cast_one, show (1 : ℝ) - (1 + val x) = -val x by ring, abs_neg] at r
  have r' := abs_le.1 (r.trans h)
  by_contra hc
  rcases grid_near_one (onGrid_roundAt (1 + val x)) hc with g | g <;> norm_num at g a b r' <;>
    linarith only [g, a, b, r'.1, r'.2]

/-! ## The values -/

/-- `|x| < 2^-50`, on `[n, x]`. -/
def smallIR : Exp [.u64, .f64] .bool :=
  .ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x3cd0000000000000#64)

/-- `hi` for `n ≥ 2`, `lo` for `n ≤ -2`, else `mid`. -/
def hugeIR {t : Ty} (hi lo mid : Exp [.u64, .f64] t) : Exp [.u64, .f64] t :=
  .ite (.ult (.iadd (v# 0) (.word 1#64)) (.word 3#64)) mid (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) hi lo)

/-- `1`, as `1 + x`, where `n·x` is tiny, and `+∞` or `+0` for a huge `x`; else the flag of the cold path. The
product is not formed for a huge `x`, where it could overflow. -/
def nearIR1 : Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .ite smallIR
    (.ite (.ult (.and (.bits64 (.mul64 (.cvt64 (v# 0)) (v# 1))) (.word 0x7fffffffffffffff#64))
        (.word 0x3c60000000000000#64))
      (.tcons (.add64 (.f64 w1) (v# 1)) (.tcons (.word 0#64) .tnil)) (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))
    (hugeIR (.tcons (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.tcons (.word 0#64) .tnil))
      (.tcons (.flag .underflow (.f64 1) (.f64 0)) (.tcons (.word 0#64) .tnil))
      (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))

/-- The ends. -/
def nearIR2 : Exp [.u64, .f64] (.tup [.f64, .f64, .u64]) :=
  .ite smallIR
    (.let_ (.mul64 (.cvt64 (v# 0)) (v# 1))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c60000000000000#64))
      (.ite (.lt64 (.f64 0) (v# 0)) (.tcons (.f64 w1) (.tcons (.f64 0x3ff0000000000001) (.tcons (.word 0#64) .tnil)))
        (.tcons (.f64 0x3fefffffffffffff) (.tcons (.f64 w1) (.tcons (.word 0#64) .tnil))))
      (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 1#64) .tnil)))))
    (hugeIR (.tcons (.flag .overflow (.f64 0x7fe0000000000000) (.f64 0x7fefffffffffffff)) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64))
        (.tcons (.word 0#64) .tnil)))
      (.tcons (.flag .underflow (.f64 1) (.f64 0)) (.tcons (.f64 1) (.tcons (.word 0#64) .tnil)))
      (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 1#64) .tnil))))

/-- What `hugeIR` gives above the range of `cnX`. -/
private theorem huge {t : Ty} {hi lo mid : Exp [.u64, .f64] t} {x : Binary64} {n : BitVec 64}
    (hW : cnW.evalP P0 (.cons n (.cons x .nil)) = true) (hX : ¬ cnX.evalP P0 (.cons n (.cons x .nil)) = true)
    (hs : ¬ smallIR.evalP P0 (.cons n (.cons x .nil)) = true) :
    ((hugeIR hi lo mid).evalP P0 (.cons n (.cons x .nil)) = hi.evalP P0 (.cons n (.cons x .nil)) ∧
      1024 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + val x)) ∨
    ((hugeIR hi lo mid).evalP P0 (.cons n (.cons x .nil)) = lo.evalP P0 (.cons n (.cons x .nil)) ∧
      (n.toInt : ℝ) * Real.logb 2 (1 + val x) ≤ -1076) ∨
    (hugeIR hi lo mid).evalP P0 (.cons n (.cons x .nil)) = mid.evalP P0 (.cons n (.cons x .nil)) := by
  obtain ⟨fx, x1, -, -, hn⟩ := cnW_dom hW
  have hX : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3cd0000000000000#64).toNat < (0x3b40000000000000#64).toNat := fun g => hX (decide_eq_true g)
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
    (0x3cd0000000000000#64).toNat := fun g => hs (decide_eq_true g)
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x3cd0000000000000#64).toNat = 0x3cd0000000000000 from rfl,
    show (0x3b40000000000000#64).toNat = 0x3b40000000000000 from rfl] at hX
  rw [word64_abs_toNat, show (0x3cd0000000000000#64).toNat = 0x3cd0000000000000 from rfl] at hs
  have w1 : 0x7810000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have ax : 2 ^ 898 ≤ |val x| := by
    obtain ⟨-, c1, c2⟩ := word_cmp fx (c := 0x7810000000000000) (by norm_num)
    rw [show (2 : ℝ) ^ 898 = wordAbs 0x7810000000000000 by unfold wordAbs; norm_num]
    rcases Nat.lt_or_eq_of_le w1 with g | g
    · exact (c2 g).le
    · exact (c1 g.symm).ge
  have x2 : 2 ^ 898 ≤ val x := by
    rcases abs_cases (val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ax
    · exact ax
    · linarith only [ax, x1, show (1 : ℝ) < 2 ^ 898 by norm_num]
  have hL : 898 ≤ Real.logb 2 (1 + val x) := by
    refine (Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [x1])).2 ?_
    rw [show (898 : ℝ) = ((898 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [x2]
  have e : (hugeIR hi lo mid).evalP P0 (.cons n (.cons x .nil)) =
      if decide ((n + 1#64).toNat < (3#64).toNat) = true then mid.evalP P0 (.cons n (.cons x .nil)) else
        if decide (n.toNat < (0x8000000000000000#64).toNat) = true then hi.evalP P0 (.cons n (.cons x .nil))
          else lo.evalP P0 (.cons n (.cons x .nil)) := rfl
  rw [e]
  clear hX hs w1 ax e
  have hn' := n.isLt
  have ti := BitVec.toInt_eq_toNat_cond n
  split_ifs with h1 h2
  · exact .inr (.inr rfl)
  · refine .inl ⟨rfl, ?_⟩
    have h1 : ¬ (n + 1#64).toNat < (3#64).toNat := fun g => h1 (decide_eq_true g)
    have h2 := of_decide_eq_true h2
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, show (3#64).toNat = 3 from rfl] at h1
    rw [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl] at h2
    have : (2 : ℤ) ≤ n.toInt := by rw [ti]; split_ifs <;> omega
    have : (2 : ℝ) ≤ n.toInt := by exact_mod_cast this
    have := mul_le_mul this hL (by norm_num) (by linarith only [this])
    linarith only [this]
  · refine .inr (.inl ⟨rfl, ?_⟩)
    have h1 : ¬ (n + 1#64).toNat < (3#64).toNat := fun g => h1 (decide_eq_true g)
    have h2 : ¬ n.toNat < (0x8000000000000000#64).toNat := fun g => h2 (decide_eq_true g)
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, show (3#64).toNat = 3 from rfl] at h1
    rw [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl] at h2
    have : n.toInt ≤ -2 := by rw [ti]; split_ifs <;> omega
    have : (n.toInt : ℝ) ≤ -2 := by exact_mod_cast this
    have := mul_le_mul (by linarith only [this] : (2 : ℝ) ≤ -n.toInt) hL (by norm_num) (by linarith only [this])
    linarith only [this]

/-! ## The kernels on the wider guard -/

def tiny1 (k : Exp [.u64, .f64] (.tup [.f64, .u64])) : Exp [.u64, .f64] (.tup [.f64, .u64]) := .ite cnX k nearIR1
def tiny2 (k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])) : Exp [.u64, .f64] (.tup [.f64, .f64, .u64]) :=
  .ite cnX k nearIR2

theorem tiny1_nf {k : Exp [.u64, .f64] (.tup [.f64, .u64])} (h : k.hasFail = false) : (tiny1 k).hasFail = false := by
  change (cnX.hasFail || k.hasFail || nearIR1.hasFail) = false; rw [h]; rfl

theorem tiny2_nf {k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])} (h : k.hasFail = false) :
    (tiny2 k).hasFail = false := by
  change (cnX.hasFail || k.hasFail || nearIR2.hasFail) = false; rw [h]; rfl

private theorem near1_eval (x : Binary64) (n : BitVec 64) (h : smallIR.evalP P0 (.cons n (.cons x .nil)) = true) :
    nearIR1.evalP P0 (.cons n (.cons x .nil)) =
    if cnNear x n = true then (d64 w1 + x, 0#64, ()) else (d64 0, 1#64, ()) := by
  unfold nearIR1
  rw [show ∀ a b : Exp [.u64, .f64] (.tup [.f64, .u64]), (Exp.ite smallIR a b).evalP P0 (.cons n (.cons x .nil)) =
    if smallIR.evalP P0 (.cons n (.cons x .nil)) = true then a.evalP P0 (.cons n (.cons x .nil)) else
      b.evalP P0 (.cons n (.cons x .nil)) from fun _ _ => rfl, ite_eq_left h]
  simp only [Exp.evalP, Env.get]; rfl

private theorem near2_eval (x : Binary64) (n : BitVec 64) (h : smallIR.evalP P0 (.cons n (.cons x .nil)) = true) :
    nearIR2.evalP P0 (.cons n (.cons x .nil)) =
    if cnNear x n = true then (if decide (d64 0 < cnP x n) = true then (d64 w1, d64 0x3ff0000000000001, 0#64, ())
      else (d64 0x3fefffffffffffff, d64 w1, 0#64, ())) else (d64 0, d64 0, 1#64, ()) := by
  unfold nearIR2
  rw [show ∀ a b : Exp [.u64, .f64] (.tup [.f64, .f64, .u64]),
    (Exp.ite smallIR a b).evalP P0 (.cons n (.cons x .nil)) =
    if smallIR.evalP P0 (.cons n (.cons x .nil)) = true then a.evalP P0 (.cons n (.cons x .nil)) else
      b.evalP P0 (.cons n (.cons x .nil)) from fun _ _ => rfl, ite_eq_left h]
  simp only [Exp.evalP, Env.get]; rfl

private theorem word1 : ((1#64 : BitVec 64) = 0#64) → False := by decide

/-- One value: any property of `2^X` that `RN(2^X) = 1` gives to `1`, and that holds of `+∞` and `+0` off the
range. -/
theorem tiny1_spec {k : Exp [.u64, .f64] (.tup [.f64, .u64])} {P : Binary64 → ℝ → Prop} {x : Binary64}
    {n : BitVec 64} (hW : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (hk : cnG.evalP P0 (.cons n (.cons x .nil)) = true → (k.evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64 →
      P (k.evalP P0 (.cons n (.cons x .nil))).1 ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x))))
    (h1 : ∀ (z : Binary64) (X : ℝ), Fin64 z → val z = 1 → |X| < 1 / 2 ^ 56 → Model.roundAt fmt ((2 : ℝ) ^ X) = 1 → P z ((2 : ℝ) ^ X))
    (h2 : ∀ X : ℝ, 1024 ≤ X → P (d64 0x7ff0000000000000) ((2 : ℝ) ^ X))
    (h3 : ∀ X : ℝ, X ≤ -1076 → P (d64 0) ((2 : ℝ) ^ X))
    (h : ((tiny1 k).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    P ((tiny1 k).evalP P0 (.cons n (.cons x .nil))).1 ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x))) := by
  have e : (tiny1 k).evalP P0 (.cons n (.cons x .nil)) = if cnX.evalP P0 (.cons n (.cons x .nil)) = true then
    k.evalP P0 (.cons n (.cons x .nil)) else nearIR1.evalP P0 (.cons n (.cons x .nil)) := rfl
  rw [e] at h ⊢
  by_cases a : cnX.evalP P0 (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left a] at h ⊢; exact hk (cnG_of hW a) h
  rw [ite_eq_right a] at h ⊢
  by_cases sm : smallIR.evalP P0 (.cons n (.cons x .nil)) = true
  swap
  · have eh : nearIR1.evalP P0 (.cons n (.cons x .nil)) = (hugeIR _ _ _).evalP P0 (.cons n (.cons x .nil)) :=
      ite_eq_right sm
    rw [eh] at h ⊢
    rcases huge hW a sm with ⟨g, k⟩ | ⟨g, k⟩ | g
    · rw [g]; exact h2 _ k
    · rw [g]; exact h3 _ k
    · rw [g] at h; exact (word1 h).elim
  rw [near1_eval x n sm] at h ⊢
  split_ifs at h ⊢ with b
  · obtain ⟨-, xb, X1, -, -⟩ := near hW b
    obtain ⟨f, v⟩ := one_add (cnW_dom hW).1 xb
    exact h1 _ _ f v X1 (one_rn X1)
  · exact (word1 h).elim

/-- The ends. -/
theorem tiny2_spec {k : Exp [.u64, .f64] (.tup [.f64, .f64, .u64])} {x : Binary64}
    {n : BitVec 64} (hW : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (hk : cnG.evalP P0 (.cons n (.cons x .nil)) = true → (k.evalP P0 (.cons n (.cons x .nil))).2.2.1 = 0#64 →
      EnclX (k.evalP P0 (.cons n (.cons x .nil))).1 (k.evalP P0 (.cons n (.cons x .nil))).2.1
        ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x))))
    (h : ((tiny2 k).evalP P0 (.cons n (.cons x .nil))).2.2.1 = 0#64) :
    EnclX ((tiny2 k).evalP P0 (.cons n (.cons x .nil))).1 ((tiny2 k).evalP P0 (.cons n (.cons x .nil))).2.1
      ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x))) := by
  have e : (tiny2 k).evalP P0 (.cons n (.cons x .nil)) = if cnX.evalP P0 (.cons n (.cons x .nil)) = true then
    k.evalP P0 (.cons n (.cons x .nil)) else nearIR2.evalP P0 (.cons n (.cons x .nil)) := rfl
  have w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  rw [e] at h ⊢
  by_cases a : cnX.evalP P0 (.cons n (.cons x .nil)) = true
  · rw [ite_eq_left a] at h ⊢; exact hk (cnG_of hW a) h
  rw [ite_eq_right a] at h ⊢
  by_cases sm : smallIR.evalP P0 (.cons n (.cons x .nil)) = true
  swap
  · have eh : nearIR2.evalP P0 (.cons n (.cons x .nil)) = (hugeIR _ _ _).evalP P0 (.cons n (.cons x .nil)) :=
      ite_eq_right sm
    rw [eh] at h ⊢
    rcases huge hW a sm with ⟨g, k⟩ | ⟨g, k⟩ | g
    · rw [g]; exact high_in k
    · rw [g]; exact low_in k
    · rw [g] at h; exact (word1 h).elim
  rw [near2_eval x n sm] at h ⊢
  split_ifs at h ⊢ with b c
  · obtain ⟨fp, -, X1, s1, -⟩ := near hW b
    refine (one_in X1).1 (s1 ?_)
    have := (lt_iff w0.1 fp).1 (of_decide_eq_true c)
    rwa [w0.2] at this
  · obtain ⟨fp, -, X1, -, s2⟩ := near hW b
    refine (one_in X1).2 (s2 fun g => c (decide_eq_true ((lt_iff w0.1 fp).2 (by rw [w0.2]; exact g))))
  · exact (word1 h).elim

end Mathri.Compoundn.F64
