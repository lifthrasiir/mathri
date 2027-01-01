/-
What the binary64 `exp2`, `exp` and `exp10` with a fast path run outside its range: the program `slow`
through a call that is not cold (`restD`, `restDI`), so that the SPMD versions run its vector code
once instead of its scalar code lane by lane; and the results at once for a tiny `x`, which the fast paths
leave out: `b^x` rounds to `1` there (`tinyCR`), and lies between `1` and its neighbour on the side of `x`
(`outerIn`, which takes the `x` whose `b^x` overflows or underflows as well: `Mathri.F64.outerIR`).
-/
module

public import Mathri.Exp2.F64.IN.Fn
public import Mathri.F64.EndsX
public import Mathri.F64.OuterIn
import Mathri.Exp2.F64.Scaled
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `slow` on `x`, as a function `nm`. -/
def restD (slow : Fn1D) (nm : String) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) nm .dontCare slow.body (.tcons x .tnil)

/-- `slow` on `x`, as a function `nm`. -/
def restDI (slow : Fn1DI) (nm : String) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) nm .dontCare slow.body (.tcons x .tnil)

/-- `x` is below the value of the word `lo` in magnitude. -/
def tinyT (lo : BitVec 64) (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat

instance (lo : BitVec 64) (x : Binary64) : Decidable (tinyT lo x) := by unfold tinyT; infer_instance

/-- `1` for a tiny `x`, else `slow`. -/
def tinyCR (lo : BitVec 64) (slow : Fn1D) (nm : String) : Fn1D :=
  ⟨slow.name, .note (.rem "Tiny |x|: the result is next to 1.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.f64 wOne64) (restD slow nm (v# 0))⟩

/-- The words of the ends of `b^x` for a tiny `x` and a huge one. -/
def expOuter : Outer := ⟨0x3ff0000000000000#64, 0x3fefffffffffffff#64, 0x7fefffffffffffff#64, 0#64⟩

/-- The ends for an `x` of `quickCond S B`, tiny or huge, else `slow`. -/
def outerIn (S B : ℕ) (slow : Fn1DI) (nm : String) : Fn1DI :=
  ⟨slow.name, .ite (F64.quickCond S B)
    (.note (.rem "Tiny |x|: the result is next to 1. Huge |x|: it overflows or underflows. The ends are the words lo, lo + 1.")
      (outerIR expOuter S)) (restDI slow nm (v# 0))⟩

theorem tinyCR_run (lo : BitVec 64) (slow : Fn1D) (nm : String) (x : Binary64) :
    (tinyCR lo slow nm).run x = if tinyT lo x then d64 wOne64 else slow.run x := by
  unfold tinyCR restD tinyT Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-! ## The value -/

/-- `RN(Y) = 1` from just above `1 - 2^-54` to just below `1 + 2^-53`. -/
theorem round_one {Y : ℝ} (h1 : -(1 / 2 ^ 54) < Y - 1) (h2 : Y - 1 < 1 / 2 ^ 53) :
    Model.roundAt fmt Y = 1 := by
  by_contra h
  have hn := round_nearest (by simpa using onGrid_int 1 (by norm_num) : OnGrid (1 : ℝ)) Y
  have ha : |1 - Y| < 1 / 2 ^ 53 := by
    rw [abs_lt]; constructor <;> linarith only [h1, h2]
  rcases grid_near_one (onGrid_roundAt Y) h with h3 | h3
  · rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at h3
    have := (le_abs_self _).trans hn
    linarith only [this, h3, h2, ha]
  · rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
    have h4 := (neg_le_abs _).trans hn
    rcases le_total Y 1 with h5 | h5
    · rw [abs_of_nonneg (by linarith only [h5])] at h4
      linarith only [h4, h3, h1]
    · rw [abs_of_nonpos (by linarith only [h5])] at h4
      linarith only [h4, h3, h5, h2]

/-- A tiny `x`, and what it is not. -/
theorem tinyT_lt {lo : BitVec 64} {H : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat) (h3 : lo.toNat < 2047 * 2 ^ 52)
    (hH : wordAbs lo.toNat = H) {x : Binary64} (h : tinyT lo x) : Fin64 x ∧ |val x| < H := by
  unfold tinyT at h
  rw [word64_abs_toNat] at h
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf h1).1 h
  rwa [hH] at this

/-- `e^t` for `|t| < 2^-54`. -/
theorem exp_near_one {t : ℝ} (h : |t| < 1 / 2 ^ 54) :
    -(1 / 2 ^ 54) < Real.exp t - 1 ∧ Real.exp t - 1 < 1 / 2 ^ 53 := by
  have h1 := Real.add_one_le_exp t
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t) (h.le.trans (by norm_num)))).2
  exact ⟨by linarith only [h1, (abs_lt.1 h).1], by linarith only [h2, h]⟩

set_option exponentiation.threshold 2000 in
/-- `e^746` overflows and `e^-746` underflows. -/
theorem exp_huge {t : ℝ} (h : 746 ≤ t) : 2 ^ 1024 - 2 ^ 971 < Real.exp t := by
  have h1 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ 1024 = Real.exp (1024 * Real.log 2) := by
    rw [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have h2 : (2 : ℝ) ^ 1024 ≤ Real.exp t := by
    rw [e]; exact Real.exp_le_exp.2 (by norm_num at h1; linarith only [h, h1])
  exact (sub_lt_self _ (by positivity)).trans_le h2

theorem exp_neg_huge {t : ℝ} (h : t ≤ -746) : Real.exp t < 2 ^ (-1074 : ℤ) := by
  have h1 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ (-1074 : ℤ) = Real.exp (-1074 * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, ← Real.rpow_intCast]; norm_num
  rw [e]; exact Real.exp_lt_exp.2 (by norm_num at h1; linarith only [h, h1])

/-- **`outerIn` returns what `slow` does, or strict ends of `e^(x·L)`**, `L > 0`, for a finite `x`. -/
theorem outerIn_or {S B : ℕ} (hS : 2 ^ 52 ≤ S) (hSB : S < B) (hB : B < 0x7ff0000000000000) {L : ℝ} (hL : 0 < L)
    (hSL : wordAbs S * L ≤ 1 / 2 ^ 53) (hBL : 746 ≤ wordAbs B * L) (slow : Fn1DI) (nm : String) (x : Binary64) :
    (outerIn S B slow nm).run x = slow.run x ∨ Fin64 x ∧
      EnclX ((outerIn S B slow nm).run x).1 ((outerIn S B slow nm).run x).2 (Real.exp (val x * L)) := by
  unfold outerIn restDI Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get]
  split_ifs with h
  · refine .inr (outerIR_encl (o := expOuter) hS hSB hB h (fun h0 => ?_) (fun h1 h0 => ?_) (fun h1 h0 => ?_)
      (fun h1 => ?_) (fun h1 => ?_))
    · rw [h0, zero_mul, Real.exp_zero]; exact encl_one
    · have hv := mul_pos h0 hL
      have h2 : val x * L < 1 / 2 ^ 53 :=
        (mul_lt_mul_of_pos_right (by rwa [abs_of_pos h0] at h1) hL).trans_le hSL
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_le (x := val x * L)
        (by rw [abs_of_pos hv]; exact h2.le.trans (by norm_num)))).2
      rw [abs_of_pos hv] at h3
      exact step_one (Real.one_lt_exp_iff.2 hv) (by linarith only [h2, h3])
    · have hv := mul_neg_of_neg_of_pos h0 hL
      have h2 : -val x * L < 1 / 2 ^ 53 :=
        (mul_lt_mul_of_pos_right (by rwa [abs_of_neg h0] at h1) hL).trans_le hSL
      exact step_pred_one (by linarith only [h2, Real.add_one_le_exp (val x * L)]) (Real.exp_lt_one_iff.2 hv)
    · exact step_top (exp_huge (hBL.trans (mul_le_mul_of_nonneg_right h1 hL.le)))
    · exact step_zero (Real.exp_pos _)
        (exp_neg_huge (by linarith only [hBL, mul_le_mul_of_nonneg_right h1 hL.le]))
  · exact .inl rfl

/-- `RN(e^(x·L))` for a tiny `x`. -/
theorem tinyCR_exp {X : ℝ} (h : |X| < 1 / 2 ^ 54) :
    Fin64 (d64 wOne64) ∧ val (d64 wOne64) = Model.roundAt fmt (Real.exp X) := by
  obtain ⟨h1, h2⟩ := exp_near_one h
  exact ⟨wOne64_spec.1, by rw [wOne64_spec.2, round_one h1 h2]⟩

/-- A NaN is not finite. -/
theorem nan_not_fin {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := fun h => by
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans h)

/-- `2^-54`, the least `|x|` of the fast paths of `exp2` and `exp`. -/
theorem wordAbs_54 : wordAbs (0x3c90000000000000#64).toNat = 1 / 2 ^ 54 := by
  change wordAbs 0x3c90000000000000 = _
  unfold wordAbs; norm_num

/-- `2^-56`, that of `exp10`. -/
theorem wordAbs_56 : wordAbs (0x3c70000000000000#64).toNat = 1 / 2 ^ 56 := by
  change wordAbs 0x3c70000000000000 = _
  unfold wordAbs; norm_num

end Mathri.Exp2
