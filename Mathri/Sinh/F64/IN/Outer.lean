/-
What `sinh_in`, `cosh_in` and `tanh_in` run outside the range of their fast paths, with no axiom: the ends at once
for a tiny `x` and a huge one, by selects (`Mathri.F64.outerSFn`, `outerIR`), else the earlier program:

            |x| tiny                                       |x| huge
    sinh    < 2^-27: x and its neighbour away from 0       ≥ 712: ±[largest finite, ∞]
    tanh    < 2^-27: x and its neighbour toward 0          ≥ 20:  ±[1 - 2^-53, 1]
    cosh    < 2^-26: 1 and its neighbour above             ≥ 712: [largest finite, ∞]

At `±0` the ends are `x` itself, and `1` for `cosh`.
-/
module

public import Mathri.F64.OuterIn
public import Mathri.F64.OuterSgn
public import Mathri.Sinh.F64.IN.Promise
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Exp2.F64.CR.Quick
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The words of `2^-27`, `2^-26`, `712` and `20`. -/
def wOutLo : ℕ := 0x3e40000000000000
def wOutLoC : ℕ := 0x3e50000000000000
def wOutHi : ℕ := 0x4086400000000000
def wOutHiT : ℕ := 0x4034000000000000

private theorem out_words : wordAbs wOutLo = 1 / 2 ^ 27 ∧ wordAbs wOutLoC = 1 / 2 ^ 26 ∧ wordAbs wOutHi = 712 ∧
    wordAbs wOutHiT = 20 := by
  unfold wordAbs wOutLo wOutLoC wOutHi wOutHiT; norm_num

def sinhOuter : OuterS := ⟨0x7fefffffffffffff, 0xffefffffffffffff, none⟩
def tanhOuter : OuterS := ⟨0x3fefffffffffffff, 0xbfefffffffffffff, some (.bits64 (.neg64 (v# 0)))⟩
def coshOuter : Outer := ⟨0x3ff0000000000000#64, 0x3ff0000000000000#64, 0x7fefffffffffffff#64, 0x7fefffffffffffff#64⟩

/-- `sinh_in` outside the fast path. -/
def sinhOuterFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  outerSFn sinhOuter wOutLo wOutHi slow slowName name

/-- `tanh_in` outside the fast path. -/
def tanhOuterFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  outerSFn tanhOuter wOutLo wOutHiT slow slowName name

/-- `cosh_in` outside the fast path. -/
def coshOuterFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, .ite (F64.quickCond wOutLoC wOutHi)
    (.note (.rem "Tiny or huge |x|: [1, the next number] (1 itself for x = 0) or [the largest finite, inf].")
      (outerIR coshOuter wOutLoC)) (slow.far slowName (v# 0))⟩

set_option maxRecDepth 100000 in
private theorem neg_max : (d64 0xffefffffffffffff : Binary64) = -d64 0x7fefffffffffffff := by decide +kernel

set_option maxRecDepth 100000 in
private theorem neg_pred : (d64 0xbfefffffffffffff : Binary64) = -d64 0x3fefffffffffffff := by decide +kernel

/-- The truncation of an odd function for a huge `x` of either sign, from that for a positive one. -/
private theorem far_odd {o : OuterS} (hn : d64 o.n = -d64 o.p) {F : ℝ → ℝ} (hF : ∀ t, F (-t) = -F t) {H : ℝ}
    (hp : ∀ t, H ≤ t → TruncOK (d64 o.p) (F t)) {x : Binary64} (h : H ≤ |val x|) : TruncOK (o.far x) (F (val x)) := by
  unfold OuterS.far
  split_ifs with hv
  · rw [abs_of_neg hv] at h
    have := truncOK_neg (hp _ h)
    rwa [hF, neg_neg, ← hn] at this
  · rw [abs_of_nonneg (not_lt.1 hv)] at h
    exact hp _ h

/-- **`sinhOuterFn` encloses strictly**, given a slow path that does. -/
theorem sinhOuterFn_spec {slow : Fn1DI} (hS : SinhSpec64In slow.run) (slowName name : String) :
    SinhSpec64In (sinhOuterFn slow slowName name).run := by
  obtain ⟨s1, s4, s5, s6, s7⟩ := hS
  obtain ⟨w1, -, w3, -⟩ := out_words
  have key := outerSFn_or (o := sinhOuter) (S := wOutLo) (B := wOutHi) (by decide) (by decide) (by decide)
    (F := Real.sinh) (fun x hx h => mag_zero hx h)
    (fun x hx h => sinh_tiny_encl hx (by rw [w1] at h; exact h.trans (by norm_num)))
    (fun x hx h => far_odd neg_max Real.sinh_neg (H := 712) (fun t ht => by
      have := sinh_ovf (a := t) (by rw [abs_of_nonneg (by linarith only [ht])]; linarith only [ht])
      rw [abs_of_nonneg (by linarith only [ht])] at this
      exact maxF_truncOK this) (by rwa [w3] at h)) slow slowName name
  have hslow (x : Binary64) (h : ¬ Fin64 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, (hslow _ (by decide)).trans s4, (hslow _ (by decide)).trans s5, fun x hx => ?_,
    fun x hx h => ?_⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (s1 x hx)) (·.2.1)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (not_fin_of_nan hx))).mpr (s6 x hx)
  · exact (key x).elim (·.trans (s7 x hx h)) fun e => e.2.2 h

/-- **`tanhOuterFn` encloses strictly**, given a slow path that does. -/
theorem tanhOuterFn_spec {slow : Fn1DI} (hS : TanhSpec64In slow.run) (slowName name : String) :
    TanhSpec64In (tanhOuterFn slow slowName name).run := by
  obtain ⟨s1, s4, s5, s6, s7⟩ := hS
  obtain ⟨w1, -, -, w4⟩ := out_words
  have key := outerSFn_or (o := tanhOuter) (S := wOutLo) (B := wOutHiT) (by decide) (by decide) (by decide)
    (F := Real.tanh) (fun x hx h => mag_zero (x := -x) (neg_fin hx) (by rw [val_neg hx, h, neg_zero]))
    (fun x hx h => tanh_tiny_encl hx (by rw [w1] at h; exact h.trans (by norm_num)))
    (fun x hx h => far_odd neg_pred Real.tanh_neg (H := 20) (fun t ht => by
      obtain ⟨h1, h2⟩ := tanh_ge19 (a := t) (by linarith only [ht])
      exact pred1_truncOK h1 h2) (by rwa [w4] at h)) slow slowName name
  have hslow (x : Binary64) (h : ¬ Fin64 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, (hslow _ (by decide)).trans s4, (hslow _ (by decide)).trans s5, fun x hx => ?_,
    fun x hx h => ?_⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (s1 x hx)) (·.2.1)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (not_fin_of_nan hx))).mpr (s6 x hx)
  · exact (key x).elim (·.trans (s7 x hx h)) fun e => e.2.2 h

/-- **`coshOuterFn` encloses strictly**, given a slow path that does. -/
theorem coshOuterFn_spec {slow : Fn1DI} (hS : CoshSpec64In slow.run) (slowName name : String) :
    CoshSpec64In (coshOuterFn slow slowName name).run := by
  obtain ⟨s1, s4, s5, s6⟩ := hS
  obtain ⟨-, w2, w3, -⟩ := out_words
  have key (x : Binary64) : (coshOuterFn slow slowName name).run x = slow.run x ∨ Fin64 x ∧
      EnclX ((coshOuterFn slow slowName name).run x).1 ((coshOuterFn slow slowName name).run x).2
        (Real.cosh (val x)) := by
    unfold coshOuterFn Fn1DI.run Exp.eval
    simp only [Exp.evalP]
    split_ifs with h
    · have near (h1 : |val x| < wordAbs wOutLoC) (h0 : val x ≠ 0) : Step 0x3ff0000000000000#64 (Real.cosh (val x)) :=
        step_one (Real.one_lt_cosh.2 h0) (cosh_lt_succ (by rwa [w2] at h1))
      have far (h1 : 712 ≤ |val x|) : Step 0x7fefffffffffffff#64 (Real.cosh (val x)) :=
        step_top ((sub_lt_self _ (by positivity)).trans_le (cosh_ovf (by linarith only [h1])))
      refine .inr (outerIR_encl (o := coshOuter) (by decide) (by decide) (by decide) h (fun h0 => ?_)
        (fun h1 h0 => near h1 h0.ne') (fun h1 h0 => near h1 h0.ne) (fun h1 => ?_) (fun h1 => ?_))
      · rw [h0, Real.cosh_zero]; exact encl_one
      · rw [w3] at h1; exact far (h1.trans (le_abs_self _))
      · rw [w3] at h1; exact far (le_abs.2 (.inr (by linarith only [h1])))
    · exact .inl rfl
  have hslow (x : Binary64) (h : ¬ Fin64 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, (hslow _ (by decide)).trans s4, (hslow _ (by decide)).trans s5, fun x hx => ?_⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (s1 x hx)) (·.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (not_fin_of_nan hx))).mpr (s6 x hx)

end Mathri.Sinh
