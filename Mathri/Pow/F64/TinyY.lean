/-
`pow` and `powr` for `0 < |y| < 2^-70`, below the range of the kernels' guard (`Mathri.Pow.F64.Fs.powG'`), and a
positive normal `x ≠ 1`: `x^y` is within `2^-59` of `1`, relatively. `tinyG` is the guard, `1` the value within an ulp
(`tiny_close`), and `tinyIn` the ends (`tiny_in`).
-/
module

public import Mathri.Pow.F64.CR.FastPow
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- On `[y, x]`. -/
def tinyG : Exp [.f64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.bits64 (v# 1)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x3b8fffffffffffff#64)) (.word 0#64) (.word 1#64)))
    (.ite (.eq (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

theorem tinyG_dom {x y : Binary64} (h : tinyG.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ 0 < val x ∧ ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ Fin64 y ∧ val y ≠ 0 ∧ val x ≠ 1 ∧
      |val y * Real.logb 2 (val x)| < 1 / 2 ^ 56 := by
  obtain ⟨h12, h3⟩ := or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := or_zero h12
  have h1 : (word64 x - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := ite_zero h1
  have h2 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
    (0x3b8fffffffffffff#64).toNat := ite_zero h2
  have hne : word64 x ≠ 0x3ff0000000000000#64 := fun e => by
    have h3 : (if decide (word64 x = 0x3ff0000000000000#64) then 1#64 else 0#64) = 0#64 := h3
    rw [ite_eq_left (decide_eq_true e)] at h3
    exact absurd h3 (by decide)
  have hw := (word64 x).isLt
  have hy := toNatBits_lt64 y
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at h1
  rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
    show (0x3b8fffffffffffff#64).toNat = 0x3b8fffffffffffff from rfl] at h2
  obtain ⟨fx, hp, hlo⟩ := LnCR.pz_x (x := x) (by omega) (by omega)
  have hb : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := fun e => hne (by
    change BitVec.ofNat 64 _ = _; rw [e])
  have w1 : 1 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
  have w2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x3b90000000000000 := by omega
  have fy : Fin64 y := (fin_iff_word64 y).2 (by omega)
  have y2 := (word_cmp fy (c := 0x3b90000000000000) (by norm_num)).1 w2
  rw [show wordAbs 0x3b90000000000000 = 1 / 2 ^ 70 by unfold wordAbs; norm_num] at y2
  refine ⟨fx, hp, hb, fy, fun e => by have := word_zero fy e; omega, ne_one fx hlo hb, ?_⟩
  have x2 := (word_cmp fx (c := 0x7ff0000000000000) (by norm_num)).1 (by
    have := (fin_iff_word64 x).1 fx; omega)
  rw [show wordAbs 0x7ff0000000000000 = 2 ^ 1024 by unfold wordAbs; norm_num, abs_of_pos hp] at x2
  have l : |Real.logb 2 (val x)| ≤ 1024 := by
    rw [abs_le]
    constructor
    · refine (Real.le_logb_iff_rpow_le (by norm_num) hp).2 (le_trans ?_ hlo)
      rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by norm_num)
    · refine (Real.logb_le_iff_le_rpow (by norm_num) hp).2 (x2.le.trans (le_of_eq ?_))
      rw [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [abs_mul]
  refine (mul_le_mul y2.le l (abs_nonneg _) (by positivity)).trans_lt (by norm_num)

/-- `1`, within an ulp. -/
theorem tiny_close {x y : Binary64} (h : tinyG.evalP P0 (.cons y (.cons x .nil)) = true) {p : ℤ} (hp : 0 ≤ p) :
    Close64 (d64 0x3ff0000000000000) (powR (val x) (val y)) p := by
  obtain ⟨-, x0, -, -, -, -, t⟩ := tinyG_dom h
  have := one_close hp t
  rwa [powRed_X x0] at this

/-- `1` and its neighbour on the side of `y·log2 x`, that of `y` or `-y`. -/
def tinyIn : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "A tiny y: the result lies between 1 and its neighbour on the side of y*log2 x") <|
  .let_ "ny" (.neg64 (v# 0))
  (.let_ "" (v# 1)
  (.let_ "s" (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 3)) (v# 0) (v# 1))
  (.tcons (.ite (.lt64 (.f64 0) (v# 0)) (.f64 0x3ff0000000000000) (.f64 0x3fefffffffffffff))
    (.tcons (.ite (.lt64 (.f64 0) (v# 0)) (.f64 0x3ff0000000000001) (.f64 0x3ff0000000000000)) .tnil))))

/-- The ends for any finite `x > 0` but `1` and finite `y ≠ 0` with `|y·log2 x|` that small. -/
theorem tinyIn_encl {x y : Binary64} (fx : Fin64 x) (x0 : 0 < val x) (fy : Fin64 y) (y0 : val y ≠ 0)
    (x1 : val x ≠ 1) (t : |val y * Real.logb 2 (val x)| < 1 / 2 ^ 56) :
    EnclX (tinyIn.evalP P0 (.cons y (.cons x .nil))).1 (tinyIn.evalP P0 (.cons y (.cons x .nil))).2.1
      (powR (val x) (val y)) := by
  have w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨u, hu⟩ : ∃ u, u = if decide (d64 0x3ff0000000000000 < x) = true then y else -y := ⟨_, rfl⟩
  have e : tinyIn.evalP P0 (.cons y (.cons x .nil)) = (if decide (d64 0 < u) = true then d64 0x3ff0000000000000 else
      d64 0x3fefffffffffffff, if decide (d64 0 < u) = true then d64 0x3ff0000000000001 else d64 0x3ff0000000000000,
        ()) := by rw [hu]; rfl
  rw [e, ← powRed_X x0]
  obtain ⟨a, b⟩ := one_in t
  have key : Fin64 u ∧ ((0 < val u → 0 < val y * Real.logb 2 (val x)) ∧
      (¬ 0 < val u → val y * Real.logb 2 (val x) < 0)) := by
    rw [hu]
    split_ifs with g
    · have g := (lt_iff one_val.1 fx).1 (of_decide_eq_true g)
      rw [one_val.2] at g
      have l := Real.logb_pos (b := 2) (by norm_num) g
      exact ⟨fy, fun h => mul_pos h l, fun h => mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 h) y0) l⟩
    · have g : ¬ 1 < val x := fun h => g (decide_eq_true ((lt_iff one_val.1 fx).2 (by rw [one_val.2]; exact h)))
      have l := Real.logb_neg (b := 2) (by norm_num) x0 (lt_of_le_of_ne (not_lt.1 g) x1)
      rw [val_neg fy]
      exact ⟨neg_fin fy, fun h => mul_pos_of_neg_of_neg (by linarith only [h]) l, fun h =>
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (by linarith only [h]) y0.symm) l⟩
  obtain ⟨fu, k1, k2⟩ := key
  by_cases g : decide (d64 0 < u) = true
  · rw [ite_eq_left g, ite_eq_left g]
    have := (lt_iff w0.1 fu).1 (of_decide_eq_true g)
    rw [w0.2] at this
    exact a (k1 this)
  · rw [ite_eq_right g, ite_eq_right g]
    exact b (k2 fun h => g (decide_eq_true ((lt_iff w0.1 fu).2 (by rw [w0.2]; exact h))))

theorem tiny_in {x y : Binary64} (h : tinyG.evalP P0 (.cons y (.cons x .nil)) = true) :
    EnclX (tinyIn.evalP P0 (.cons y (.cons x .nil))).1 (tinyIn.evalP P0 (.cons y (.cons x .nil))).2.1
      (powR (val x) (val y)) := by
  obtain ⟨fx, x0, -, fy, y0, x1, t⟩ := tinyG_dom h
  exact tinyIn_encl fx x0 fy y0 x1 t

end Mathri.Pow.F64.Fs
