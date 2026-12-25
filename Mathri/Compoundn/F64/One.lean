/-
`(1 + x)^n` for `n = 0` and `n = 1` in binary64: `RN(1 + x')`, where `x'` is `0` for `n = 0` and `x` for `n = 1`,
without a branch, and the strict ends of `1 + x'` by its 2Sum. The kernels answer `n = 0` through a cold call, and the
rounding and neighbour tests of `n = 1` often fail (`1 + x` is a midpoint or a binary64); the programs of
`Mathri.Compoundn.F64.FsFns` ask first (`Mathri.Pow.F64.front1x`).

* `cnWz`: the guard `cnW` without `n ≠ 0`;
* `cnQ`: `n` is `0` or `1`, and `|x'| < 2^900` (a larger `x` is for `Mathri.Compoundn.F64.Tiny`);
* `cnOne`, `cnOne2`: the value and the ends.
-/
module

public import Mathri.Compoundn.F64.Tiny
import Mathri.Pow.F64.CR.FastFns
public import Mathri.F64.TwoSum
import Mathri.F64.EndsW
import Mathri.F64.EndsX
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs

set_option exponentiation.threshold 2000

/-- `cnW` without `n ≠ 0`. -/
def cnWz : Exp [.u64, .f64] .bool :=
  .eq (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.bits64 (v# 1)) (.word 0xbff0000000000000#64)) (.word 0#64) (.word 1#64))) (.word 0#64)

theorem cnWz_of {x : Binary64} {n : BitVec 64} (h : cnWz.evalP P0 (.cons n (.cons x .nil)) = true)
    (hn : n ≠ 0#64) : cnW.evalP P0 (.cons n (.cons x .nil)) = true := by
  have e : (if decide (n = 0#64) then 1#64 else 0#64 : BitVec 64) = 0#64 :=
    ite_eq_right (by rw [decide_eq_true_iff]; exact hn)
  refine decide_eq_true ?_
  refine (congrArg₂ (· ||| ·) (of_decide_eq_true h) e).trans ?_
  change (0#64 ||| 0#64 : BitVec 64) = 0#64
  decide

theorem cnWz_dom {x : Binary64} {n : BitVec 64} (h : cnWz.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 := by
  have h' : cnWz.evalP P0 (.cons 1#64 (.cons x .nil)) = true := h
  obtain ⟨a, b, c, -⟩ := cnW_dom (cnWz_of h' (by decide))
  exact ⟨a, b, c⟩

/-- `x'`: `0` for `n = 0`, `x` elsewhere. -/
def cnXz : Exp [.u64, .f64] .f64 := .ite (.eq (v# 0) (.word 0#64)) (.f64 0) (v# 1)

def cnQ : Exp [.u64, .f64] .bool :=
  .eq (.or (.ite (.ult (v# 0) (.word 2#64)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 cnXz) (.word 0x7fffffffffffffff#64)) (.word 0x7830000000000000#64))
      (.word 0#64) (.word 1#64))) (.word 0#64)

/-- `RN(1 + x')`. -/
def cnOne : Exp [.u64, .f64] .f64 := .add64 (.f64 0x3ff0000000000000) cnXz

/-- The ends of `1 + x'`. -/
def cnOne2 : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "X + t = 1 + x exactly: the ends are X, or X and its neighbour on the side of t") <|
  .let_ "xp" cnXz
  (.let_ "X" (.add64 (.f64 0x3ff0000000000000) (v# 0))
  (.let_ "bb" (.sub64 (v# 0) (.f64 0x3ff0000000000000))
  (.let_ "t" (.add64 (.sub64 (.f64 0x3ff0000000000000) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
  (.tcons (.ofBits64 (.isub (.bits64 (v# 2)) (.ite (.lt64 (v# 0) (.f64 0)) (.word 1#64) (.word 0#64))))
    (.tcons (.ofBits64 (.iadd (.bits64 (v# 2)) (.ite (.lt64 (.f64 0) (v# 0)) (.word 1#64) (.word 0#64)))) .tnil)))))

/-- `x'`. -/
def xz (x : Binary64) (n : BitVec 64) : Binary64 := if decide (n = 0#64) then d64 0 else x

private theorem zero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- What `cnQ` gives. -/
theorem cnQ_dom {x : Binary64} {n : BitVec 64} (hW : cnWz.evalP P0 (.cons n (.cons x .nil)) = true)
    (h : cnQ.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 (xz x n) ∧ -1 < val (xz x n) ∧ |val (xz x n)| < 2 ^ 900 ∧ (1 + val x) ^ n.toInt = 1 + val (xz x n) := by
  obtain ⟨fx, x1, -⟩ := cnWz_dom hW
  obtain ⟨h1, h2⟩ := or_zero (of_decide_eq_true h)
  have h1 : n.toNat < (2#64).toNat := ite_zero h1
  have h2 : (word64 (xz x n) &&& 0x7fffffffffffffff#64).toNat < (0x7830000000000000#64).toNat := ite_zero h2
  have fz : Fin64 (xz x n) := by unfold xz; split_ifs; exacts [zero64.1, fx]
  refine ⟨fz, ?_, ?_, ?_⟩
  · unfold xz; split_ifs
    · rw [zero64.2]; norm_num
    · exact x1
  · rw [ax_toNatD] at h2
    have := (word_cmp fz (c := 0x7830000000000000) (by norm_num)).1 h2
    rwa [show wordAbs 0x7830000000000000 = 2 ^ 900 by unfold wordAbs; norm_num] at this
  · rcases (by change n.toNat < 2 at h1; omega : n.toNat = 0 ∨ n.toNat = 1) with g | g
    · have e : n = 0#64 := BitVec.eq_of_toNat_eq g
      rw [e, show (0#64).toInt = 0 from rfl, zpow_zero]
      change 1 = 1 + val (d64 0)
      rw [zero64.2, add_zero]
    · have e : n = 1#64 := BitVec.eq_of_toNat_eq g
      rw [e, show (1#64).toInt = 1 from rfl, zpow_one]; rfl

theorem cnOne_spec {X : Binary64} (fX : Fin64 X) (hX : |val X| < 2 ^ 900) :
    RN64 (d64 0x3ff0000000000000 + X) (1 + val X) := by
  have b : |1 + val X| ≤ 1 + 2 ^ 900 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hX])
  have f : Fin64 (d64 0x3ff0000000000000 + X) := add_fin one_fin.1 fX (by
    rw [one_fin.2]
    exact b.trans (le_trans (by norm_num : (1 : ℝ) + 2 ^ 900 ≤ 2 ^ 1000) big900))
  refine ⟨fun _ => ⟨f, by rw [add_val f, one_fin.2]⟩, fun g => absurd g (not_le.2 (b.trans_lt ?_))⟩
  rw [ovf64_def]; norm_num

/-- The ends from a rounding to nearest and its error. -/
theorem ends_of {s e : Binary64} {v : ℝ} (fs : Fin64 s) (s0 : 0 < val s) (fe : Fin64 e)
    (hr : val s = Model.roundAt fmt v) (hv : val s + val e = v) :
    EnclX (ExecFloat.Binary.ofNatBits (word64 s - if decide (e < d64 0) then 1#64 else 0#64).toNat)
      (ExecFloat.Binary.ofNatBits (word64 s + if decide (d64 0 < e) then 1#64 else 0#64).toNat) v := by
  obtain ⟨w0, w1⟩ := word_pos fs s0
  have ws : (word64 s).toNat = ExecFloat.Binary.toNatBits s := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have es : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits s) : Binary64) = s :=
    ExecFloat.Binary.ofNatBits_toNatBits s
  have l1 : e < d64 0 ↔ val e < 0 := by rw [lt_iff fe zero64.1, zero64.2]
  have l2 : d64 0 < e ↔ 0 < val e := by rw [lt_iff zero64.1 fe, zero64.2]
  have n0 : (word64 s - 0#64).toNat = ExecFloat.Binary.toNatBits s := by rw [BitVec.sub_zero, ws]
  have p0 : (word64 s + 0#64).toNat = ExecFloat.Binary.toNatBits s := by rw [BitVec.add_zero, ws]
  rcases lt_trichotomy (val e) 0 with h | h | h
  · rw [ite_eq_left (decide_eq_true (l1.2 h)), ite_eq_right (by rw [decide_eq_true_iff, l2]; exact not_lt.2 h.le), p0]
    have m1 : (word64 s - 1#64).toNat = ExecFloat.Binary.toNatBits s - 1 := by
      rw [BitVec.toNat_sub, ws, show (1#64).toNat = 1 from rfl]
      have := toNatBits_lt64 s; omega
    rw [m1]
    have fp : Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits s - 1) : Binary64) :=
      fin_of_word (by omega)
    have E := enclX_step64 (L := ExecFloat.Binary.toNatBits s - 1) (by omega) (v := v) ?_ ?_
    · rwa [Nat.sub_add_cancel (by omega)] at E
    · by_contra g
      have m := Model.roundAt_mono fmt (not_lt.1 g)
      rw [roundAt_of_onGrid (onGrid_val fp), ← hr] at m
      have := (prev_spec (.inl ⟨fs, s0⟩)).2.2.1 fs
      linarith only [this, m]
    · right; rw [Nat.sub_add_cancel (by omega), es]; linarith only [hv, h]
  · rw [ite_eq_right (by rw [decide_eq_true_iff, l1, h]; exact lt_irrefl _),
      ite_eq_right (by rw [decide_eq_true_iff, l2, h]; exact lt_irrefl _), n0, p0, es, ← hv, h, add_zero]
    exact enclX_self fs
  · rw [ite_eq_right (by rw [decide_eq_true_iff, l1]; exact not_lt.2 h.le), ite_eq_left (decide_eq_true (l2.2 h)), n0]
    have m1 : (word64 s + 1#64).toNat = ExecFloat.Binary.toNatBits s + 1 := by
      rw [BitVec.toNat_add, ws, show (1#64).toNat = 1 from rfl]; omega
    rw [m1]
    refine enclX_step64 w1 (by rw [es]; linarith only [hv, h]) ?_
    rcases (next_spec fs s0).1 with q | ⟨f, q⟩
    · left
      have := congrArg ExecFloat.Binary.toNatBits q
      rwa [pinf_bits, bits_lt64 _ (by omega)] at this
    · right
      by_contra g
      have m := Model.roundAt_mono fmt (not_lt.1 g)
      rw [roundAt_of_onGrid (onGrid_val f), ← hr] at m
      linarith only [q, m]

theorem cnOne2_spec {x : Binary64} {n : BitVec 64} (hW : cnWz.evalP P0 (.cons n (.cons x .nil)) = true)
    (h : cnQ.evalP P0 (.cons n (.cons x .nil)) = true) :
    EnclX (cnOne2.evalP P0 (.cons n (.cons x .nil))).1 (cnOne2.evalP P0 (.cons n (.cons x .nil))).2.1
      ((1 + val x) ^ n.toInt) := by
  obtain ⟨fX, X1, hX, e⟩ := cnQ_dom hW h
  rw [e]
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec one_fin.1 fX (by rw [one_fin.2, abs_one]; norm_num) hX.le
  rw [one_fin.2] at v1 v2
  have p : 0 < val (t2s (d64 0x3ff0000000000000) (xz x n)).1 := by
    have g1 : OnGrid (1 + val (xz x n) - Model.roundAt fmt (1 + val (xz x n))) := by
      have := add_err_onGrid (onGrid_val one_fin.1) (onGrid_val fX)
      rwa [one_fin.2] at this
    have m := Model.roundAt_mono fmt (show (0 : ℝ) ≤ 1 + val (xz x n) by linarith only [X1])
    rw [roundAt_of_onGrid onGrid_zero, ← v1] at m
    refine lt_of_le_of_ne m fun z => ?_
    -- a sum of two grid points that rounds to `0` is on the grid
    rw [← v1, ← z, sub_zero] at g1
    have := roundAt_of_onGrid g1
    rw [← v1, ← z] at this
    linarith only [this, X1]
  exact ends_of f1 p f2 v1 v2

/-! ## `n = 0` -/

theorem cnQ_zero {x : Binary64} {n : BitVec 64} (h : n = 0#64) : cnQ.evalP P0 (.cons n (.cons x .nil)) = true := by
  subst h
  have a : (cnQ.evalP P0 (.cons 0#64 (.cons (d64 0) .nil))) = true := by decide +kernel
  exact a

theorem cnOne_zero {x : Binary64} {n : BitVec 64} (h : n = 0#64) :
    cnOne.evalP P0 (.cons n (.cons x .nil)) = d64 0x3ff0000000000000 := by
  subst h
  change d64 0x3ff0000000000000 + d64 0 = d64 0x3ff0000000000000
  decide +kernel

/-- `cnOne2` on `x'`. -/
def one2 (X : Binary64) : Binary64 × Binary64 × Unit :=
  (ExecFloat.Binary.ofNatBits (word64 (t2s (d64 0x3ff0000000000000) X).1 -
      if decide ((t2s (d64 0x3ff0000000000000) X).2 < d64 0) then 1#64 else 0#64).toNat,
    ExecFloat.Binary.ofNatBits (word64 (t2s (d64 0x3ff0000000000000) X).1 +
      if decide (d64 0 < (t2s (d64 0x3ff0000000000000) X).2) then 1#64 else 0#64).toNat, ())

theorem cnOne2_zero {x : Binary64} {n : BitVec 64} (h : n = 0#64) :
    cnOne2.evalP P0 (.cons n (.cons x .nil)) = (d64 0x3ff0000000000000, d64 0x3ff0000000000000, ()) := by
  have a : cnOne2.evalP P0 (.cons n (.cons x .nil)) = one2 (xz x n) := rfl
  have b : xz x n = d64 0 := ite_eq_left (decide_eq_true h)
  rw [a, b]
  decide +kernel

end Mathri.Compoundn.F64
