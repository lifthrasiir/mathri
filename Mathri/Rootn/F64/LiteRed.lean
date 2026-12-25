/-
The reduction of the binary64 `rootn` for the kernels in plain binary64 (`Mathri.Pow.F64.LiteRed`): that of
`pown` with `y = RN(1/n)`, exact for `|n| = 1`, so that `log2 x/n` is within `512·2^-53` of `y·log2 x`.
-/
module

public import Mathri.Pow.F64.LiteRed
public import Mathri.Rootn.F64.FsFns
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Rootn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs Mathri.Pow.F64.Lite
open Mathri.Pow.F64.Dd (ddIn ddTabOK ddTab4OK ddExpOK)

set_option exponentiation.threshold 2000

def rootnL (nf : Bool) (T : List (BitVec 64)) : LRed .u64 where
  g := pownG'
  red := .let_ "y" (.div64 (.f64 0x3ff0000000000000) (.cvt64 (v# 0)))
    (.let_ "" (v# 2) (ltInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  gF := rfl
  redF := by cases nf <;> rfl

/-- `L/n` against `y·L`. -/
private theorem div_err {n : Binary64} {L : ℝ} (fn : Fin64 n) (hL : |L| ≤ 1025) {m : ℤ} (vn : val n = m)
    (n1 : 1 ≤ |val n|) : Fin64 (d64 0x3ff0000000000000 / n) ∧ |val (d64 0x3ff0000000000000 / n)| ≤ 2 ^ 64 ∧
    |1 / (m : ℝ) * L - val (d64 0x3ff0000000000000 / n) * L| ≤ 520 / 2 ^ 53 := by
  have h1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have n0 : val n ≠ 0 := fun h => by rw [h, abs_zero] at n1; norm_num at n1
  have hp : 0 < |val n| := by linarith only [n1]
  have i1 : |1 / val n| ≤ 1 := by rw [abs_div, abs_one]; exact (div_le_one hp).2 n1
  have fy : Fin64 (d64 0x3ff0000000000000 / n) :=
    div_fin h1.1 fn n0 (by rw [h1.2]; exact i1.trans (by norm_num))
  have vy := div_val fn fy
  rw [h1.2] at vy
  have b := abs_le_of_sub (weaken_η (roundAt_err (1 / val n)))
  rw [← vy] at b
  refine ⟨fy, by linarith only [b, i1], ?_⟩
  rw [← sub_mul, ← vn, abs_mul]
  by_cases hm : |m| = 1
  · have e : (1 : ℝ) / val n = val n := by
      rcases (abs_eq (by norm_num)).1 hm with h | h <;> rw [vn, h] <;> norm_num
    rw [vy, e, roundAt_of_onGrid (onGrid_val fn), sub_self, abs_zero, zero_mul]; positivity
  · have h2 : (2 : ℝ) ≤ |val n| := by
      rw [vn, ← Int.cast_abs] at n1 ⊢
      have : (1 : ℤ) ≤ |m| := by exact_mod_cast n1
      exact_mod_cast (by omega : (2 : ℤ) ≤ |m|)
    have i2 : |1 / val n| ≤ 1 / 2 := by
      rw [abs_div, abs_one]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    have ey := weaken_η (roundAt_err (1 / val n))
    rw [← vy, abs_sub_comm] at ey
    have ey2 : |1 / val n - val (d64 0x3ff0000000000000 / n)| ≤ (1 / 2 + 1 / 2 ^ 20) / 2 ^ 53 :=
      ey.trans (by linarith only [i2])
    exact (mul_le_mul ey2 hL (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem rootnL_ok (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) :
    (rootnL nf T).OK (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) (520 / 2 ^ 53) 0 fun x n => 1 / (n.toInt : ℝ) * Real.logb 2 (val x) := by
  intro x n h
  obtain ⟨fn, hX, -, n1, -, vn⟩ := pownG'_red hT h
  obtain ⟨fx, hlo⟩ := pownG'_norm h
  unfold rootnL
  simp only [Exp.evalP, Env.get]
  rw [ltInIR_eval nf T x _ (f := fun r s => (d64 0x3ff0000000000000 / cvt64F n, r, s, ())) (fun _ _ _ _ _ => rfl)]
  have hL : |Real.logb 2 (val x)| ≤ 1024 := by
    have x0 : 0 < val x := (two_zpow_pos _).trans_le hlo
    have a : (-1022 : ℝ) ≤ Real.logb 2 (val x) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) x0]
      have := Mathri.Real.two_rpow_int (-1022)
      push_cast at this
      rwa [this]
    have hhi : val x < 2 ^ (1024 : ℝ) := by
      have hw := (fin_iff_word64 x).1 fx
      have := (word_cmp fx (c := 0x7ff0000000000000) (by norm_num)).1 (by omega)
      rw [abs_of_pos x0] at this
      refine this.trans_le (le_of_eq ?_)
      have e := Mathri.Real.two_rpow_int 1024
      push_cast at e
      rw [e]; unfold wordAbs; norm_num
    have b := (Real.logb_lt_iff_lt_rpow (by norm_num) x0).2 hhi
    rw [abs_le]; constructor <;> linarith only [a, b]
  obtain ⟨g1, g2, g3⟩ := div_err fn (hL.trans (by norm_num)) vn n1
  exact ⟨_, inS_r nf hT h4 fx hlo hX, g1, g2, .of le_rfl g3⟩

theorem rootnL_KOK {T E : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
    (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {nf : Bool} {K : Tier} {p : ℤ} {e w : ℝ} (hK : K.OK p e (53 / 100 / 2 ^ 53) (520 / 2 ^ 53) w)
    (he : 26 / 10 / 2 ^ 53 ≤ e) (hw : 0 ≤ w := by positivity) : RootnKOK ((rootnL nf T).run E K) p :=
  ⟨LRed.run_nf _ _ _ (hK.1 E), fun x n hg h => by
    have := LRed.run_spec ((rootnL_ok nf hT h4).mono he le_rfl hw) hE hE' hK hg h
    rwa [rootnRed_X (pownG'_dom hg).2.1] at this⟩

end Mathri.Rootn.F64
