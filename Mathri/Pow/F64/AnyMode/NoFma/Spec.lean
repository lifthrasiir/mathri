/-
What `Mathri.Pow.F64.AnyMode.NoFma.wideIR` returns when it is not NaN: within an ulp of `x^y` or an
`∞` or `0` standing for a result past the range (`wide_alt`); and `crIR`: `x^y` rounded in the mode
(`cr_dir`).
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Words
public import Mathri.Pow.F64.AnyMode.Inst
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (tinyG tinyG_dom tiny_close powG')
open Mathri.Pow.F64.AnyMode.Inst (PowAlt alt_of_dom fix_of nan_isNaN)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The value of `farIR`. -/
def far (x y : Binary64) : Binary64 :=
  if 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 then
    if ExecFloat.Binary.toNatBits y < 2 ^ 63 then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0
  else
    if ExecFloat.Binary.toNatBits y < 2 ^ 63 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- `far` is `x^y` within every number of ulp. -/
private theorem huge_alt {any : Bool} {x y : Binary64} {p : ℤ} (hp : 0 ≤ p)
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    PowAlt p x y (far x y) ∧ (any = false → 0 < val x) := by
  obtain ⟨fx, x0, fy, even, yne, x3, pos, X, P, hi, lo⟩ := huge_facts h
  have far_close : Close64 (far x y) (powR (val x) (val y)) p := by
    have hi' : ∀ X : ℝ, 2048 ≤ X → Close64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
        ((2 : ℝ) ^ X) p := fun X h => Mathri.Pow.F64.high_close p (by linarith only [h])
    have lo' : ∀ X : ℝ, X ≤ -2048 → Close64 (ExecFloat.Binary.ofNatBits 0) ((2 : ℝ) ^ X) p :=
      fun X h => Mathri.Pow.F64.low_close hp (by linarith only [h])
    rw [P]
    unfold far
    split_ifs with c1 c2 c2
    · exact hi' _ (hi ⟨fun _ => c2, fun _ => c1⟩)
    · exact lo' _ (lo fun h => c2 (h.1 c1))
    · exact lo' _ (lo fun h => c1 (h.2 c2))
    · exact hi' _ (hi ⟨fun h => absurd h c1, fun h => absurd h c2⟩)
  obtain ⟨k, hk⟩ := even
  refine ⟨⟨fx, x0, fy, fun _ => ⟨k + k, hk⟩, yne, fun e => x3 ?_, far_close⟩, pos⟩
  simp only [mag]; rw [e]; norm_num

/-- `farIR` on its words. -/
private theorem farIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farIR.evalM m pool (.cons y (.cons x .nil)) = far x y := by
  unfold far farIR
  have h := farUpIR_evalM m pool x y
  simp only [Exp.evalM]
  split_ifs <;> first | rfl | tauto

/-- What `outIR` returns when it is not NaN. -/
private theorem out_alt {any : Bool} {x y : Binary64} {p : ℤ} (hp : 0 ≤ p) (m : Mode)
    (pool : Nat → Binary32)
    (h : ExecFloat.Binary.isNaN ((outIR any).evalM m pool (.cons y (.cons x .nil))) = false) :
    PowAlt p x y ((outIR any).evalM m pool (.cons y (.cons x .nil))) ∧ (any = false → 0 < val x) := by
  have t : tinyG.evalM m pool (.cons y (.cons x .nil)) =
      tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  have g : (hugeG any).evalM m pool (.cons y (.cons x .nil)) =
      (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    cases any <;> rfl
  have e : (outIR any).evalM m pool (.cons y (.cons x .nil)) =
      if tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true then
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else if (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
      then far x y else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
    rw [← t, ← g, ← farIR_evalM m pool x y]
    rfl
  rw [e] at h ⊢
  by_cases c1 : tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c1]
    obtain ⟨fx, x0, hb, fy, y0, -, -⟩ := tinyG_dom c1
    exact ⟨⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, hb, tiny_close c1 hp⟩, fun _ => x0⟩
  rw [ite_eq_right c1] at h ⊢
  by_cases c2 : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c2]
    exact huge_alt hp c2
  rw [ite_eq_right c2] at h
  exact absurd (show ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true by decide +kernel)
    (by rw [h]; decide)

/-- The program under the guard, and the rest elsewhere. -/
private theorem guard_runM (name : String) (k o : Exp [.f64, .f64] .f64) (m : Mode) (x y : Binary64) :
    (⟨name, .ite powG' k o⟩ : Fn2D).runM m x y =
      if powDom x y = true then k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else o.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  have g : powG'.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = powDom x y := rfl
  change (if powG'.evalM m _ (.cons y (.cons x .nil)) = true then _ else _) = _
  rw [g]

private theorem endNaN (cr : Bool) (m : Mode) :
    ExecFloat.Binary.isNaN (endV cr m nanD (d64 0) (d64 0)) = true := by
  cases cr <;> cases m <;> decide +kernel

/-- What the kernel gives under the guard: the two facts of a sure result. -/
theorem sure_dom (m : Mode) {x y : Binary64} (hd : powDom x y = true)
    (hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))) :
    ∃ X : ℝ, powR (val x) (val y) = (2 : ℝ) ^ X ∧
      (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63 → 1076 ≤ X) ∧
      (¬ ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63 → X ≤ -1076) := by
  obtain ⟨H, -, x0, fy, -, -, y2⟩ := pow_red false m hd
  obtain ⟨u, l⟩ := sure_th m H.toM fy y2 hs
  exact ⟨_, (rpow_eq x0).symm, fun h => le_trans (by norm_num) (u h), fun h => (l h).trans (by norm_num)⟩

/-- **What the faithful programs of `pow` and `powr` return** when not NaN. -/
theorem wide_alt (any : Bool) (name : String) {p : ℤ} (hp : 0 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN ((⟨name, wideIR any⟩ : Fn2D).runM m x y) = false) :
    PowAlt p x y ((⟨name, wideIR any⟩ : Fn2D).runM m x y) ∧ (any = false → 0 < val x) := by
  unfold wideIR at h ⊢
  rw [guard_runM] at h ⊢
  by_cases hd : powDom x y = true
  swap
  · rw [ite_eq_right hd] at h ⊢
    exact out_alt hp m _ h
  rw [ite_eq_left hd, kIR1_evalM] at h ⊢
  obtain ⟨fx, x0, b, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom (show powG'.evalP Mathri.Pow.F64.Fs.P0
    (.cons y (.cons x .nil)) = true from hd)
  have mk : ∀ z : Binary64, Close64 z (powR (val x) (val y)) p → PowAlt p x y z ∧ (any = false → 0 < val x) :=
    fun z c => ⟨⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, b, c⟩, fun _ => x0⟩
  by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨f, e⟩ := powFix_near false hm hd hr
    exact mk _ (alt_of_dom (p := p) hp hd f e).2.2.2.2.2.2
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
  swap
  · rw [ite_eq_right hs, endNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hs]
  obtain ⟨X, eX, u, l⟩ := sure_dom m hd hs
  refine mk _ ?_
  have C := sure_close false (up := decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))
    hp (X := X) (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
  simpa only [sg, Bool.false_eq_true, ite_false, eX, sureV] using C

/-- `nextIR` on its words. -/
private theorem nextIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    nextIR.evalM m pool (.cons y (.cons x .nil)) =
      ExecFloat.Binary.add (d64 0x3ff0000000000000)
        (d64 (wMin (!decide (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x ↔
          ExecFloat.Binary.toNatBits y < 2 ^ 63)))) m := by
  have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [nextIR, Exp.evalM, Env.get, decide_eq_true_eq, e, wOneW, wSgn,
    w64n, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases c : (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63)
  · simp only [c, ite_true]; rfl
  · simp only [c, ite_false]; rfl

/-- `farCrIR` on its words. -/
private theorem farCrIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farCrIR.evalM m pool (.cons y (.cons x .nil)) =
      ExecFloat.Binary.mul
        (d64 (if decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) then wHuge false
          else wMin false))
        (d64 (if decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) then wHuge false
          else wMin false)) m := by
  have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [farCrIR, Exp.evalM, Env.get, decide_eq_true_eq, e, wOneW, wSgn, wMag,
    w64n, word64_abs_toNat, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases c : (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63)
  · simp only [c, ite_true]; rfl
  · simp only [c, ite_false]; rfl

private theorem nanD_isNaN (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    ExecFloat.Binary.isNaN ((nanIR (Γ := [.f64, .f64])).evalM m pool (.cons y (.cons x .nil))) = true := by
  change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true
  decide +kernel

/-- **What the correctly rounded programs return**: NaN, or `x^y` rounded in the mode. -/
theorem cr_dir (any : Bool) (name : String) (m : Mode) (x y : Binary64) :
    ExecFloat.Binary.isNaN ((⟨name, crIR any⟩ : Fn2D).runM m x y) = true ∨
      (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y)) ∧ (any = false → 0 < val x) ∧
        IsRound m (powR (val x) (val y)) ((⟨name, crIR any⟩ : Fn2D).runM m x y)) := by
  unfold crIR
  rw [guard_runM]
  by_cases hd : powDom x y = true
  · rw [ite_eq_left hd, kIR1_evalM]
    obtain ⟨fx, x0, -, fy, -⟩ := Mathri.Pow.F64.Fs.powG'_dom (show powG'.evalP Mathri.Pow.F64.Fs.P0
      (.cons y (.cons x .nil)) = true from hd)
    have mk : ∀ z : Binary64, IsRound m (powR (val x) (val y)) z →
        Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y)) ∧ (any = false → 0 < val x) ∧
          IsRound m (powR (val x) (val y)) z := fun z r => ⟨fx, fy, x0.ne', .inl x0, fun _ => x0, r⟩
    by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
    · rw [ite_eq_left hr]
      rcases powCr_near false m hd hr with e | e
      · exact .inl ((congrArg ExecFloat.Binary.isNaN e).trans (by decide +kernel))
      · exact .inr (mk _ e)
    rw [ite_eq_right hr]
    by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
    swap
    · rw [ite_eq_right hs]; exact .inl (endNaN true m)
    rw [ite_eq_left hs]
    obtain ⟨X, eX, u, l⟩ := sure_dom m hd hs
    refine .inr (mk _ ?_)
    have C := sure_round m false (up := decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))
      (X := X) (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
    rw [eX]
    exact C
  rw [ite_eq_right hd]
  have t : tinyG.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  have g : (hugeG any).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    cases any <;> rfl
  have e : (outCrIR any).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true then
        nextIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else if (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
      then farCrIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else (nanIR (Γ := [.f64, .f64])).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    rw [← t, ← g]
    rfl
  rw [e]
  by_cases c1 : tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c1, nextIR_evalM]
    obtain ⟨fx, x0, hb, fy, y0, -, t⟩ := tinyG_dom c1
    refine .inr ⟨fx, fy, x0.ne', .inl x0, fun _ => x0, ?_⟩
    have mx : mag x = ExecFloat.Binary.toNatBits x := by
      have := toNatBits_lt64 x
      have s := val_word_sign x fx
      have : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra h
        exact absurd (s.2.1 (not_lt.1 h)) (not_le.2 x0)
      exact Nat.mod_eq_of_lt this
    have L := logb_far fx x0.ne'
    rw [abs_of_pos x0, mx] at L
    have s := val_word_sign y fy
    have ys : (ExecFloat.Binary.toNatBits y < 2 ^ 63 → 0 < val y) ∧
        (¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 → val y < 0) :=
      ⟨fun h => lt_of_le_of_ne (s.1 h) y0.symm, fun h => lt_of_le_of_ne (s.2.1 (not_lt.1 h)) y0⟩
    have xne : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := hb
    have V : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) := (rpow_eq x0).symm
    rw [V]
    set X := val y * Real.logb 2 (val x) with hX
    have b : |X| < 1 / 2 ^ 56 := t
    have l2 := Mathri.Real.log2_lt
    have l0 := Mathri.Real.log2_gt
    have ex : (2 : ℝ) ^ X = Real.exp (X * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have a : |X * Real.log 2| ≤ 1 / 2 ^ 56 := by
      rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [l0])]
      exact (mul_le_mul b.le (by linarith only [l2] : Real.log 2 ≤ 1) (by linarith only [l0])
        (by positivity)).trans_eq (mul_one _)
    have near := Real.abs_exp_sub_one_le (x := X * Real.log 2) (a.trans (by norm_num))
    have c56 : (2 : ℝ) * (1 / 2 ^ 56) = 1 / 2 ^ 55 := by norm_num
    have n2 : |(2 : ℝ) ^ X - 1| ≤ 1 / 2 ^ 55 := by
      rw [ex, ← c56]; exact near.trans (by linarith only [a])
    have strict : |(2 : ℝ) ^ X - 1| < 1 / 2 ^ 55 := by
      refine lt_of_le_of_ne n2 fun h => ?_
      have : |Real.exp (X * Real.log 2) - 1| ≤ 2 * |X * Real.log 2| := near
      rw [← ex, h, ← c56] at this
      have lt : |X * Real.log 2| < 1 / 2 ^ 56 := by
        rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [l0])]
        exact (mul_le_mul_of_nonneg_left (by linarith only [l2] : Real.log 2 ≤ 1) (abs_nonneg X)).trans_lt
          (by rw [mul_one]; exact b)
      linarith only [this, lt]
    obtain ⟨s1, s2⟩ := abs_lt.1 strict
    refine next_round m _ (fun h => ?_) (fun h => ?_)
    · have c := of_decide_eq_true h
      have X0 : 0 < X := by
        by_cases k : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x
        · exact mul_pos (ys.1 (c.1 k)) (lt_of_lt_of_le (by positivity) (L.1 k))
        · have k' : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by omega
          exact mul_pos_of_neg_of_neg (ys.2 fun h => k (c.2 h))
            ((L.2 k').trans_lt (neg_neg_of_pos (by positivity)))
      exact ⟨Real.one_lt_rpow one_lt_two X0, by linarith only [s2]⟩
    · have c := of_decide_eq_false h
      have X0 : X < 0 := by
        by_cases k : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x
        · exact mul_neg_of_neg_of_pos (ys.2 fun h => c ⟨fun _ => h, fun _ => k⟩)
            (lt_of_lt_of_le (by positivity) (L.1 k))
        · have k' : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by omega
          have yp : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
            by_contra h
            exact c ⟨fun h' => absurd h' k, fun h' => absurd h' h⟩
          exact mul_neg_of_pos_of_neg (ys.1 yp) ((L.2 k').trans_lt (neg_neg_of_pos (by positivity)))
      exact ⟨by linarith only [s1], Real.rpow_lt_one_of_one_lt_of_neg one_lt_two X0⟩
  rw [ite_eq_right c1]
  by_cases c2 : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c2, farCrIR_evalM]
    obtain ⟨fx, x0, fy, even, -, -, pos, X, P, hi, lo⟩ := huge_facts c2
    obtain ⟨k, hk⟩ := even
    refine .inr ⟨fx, fy, x0, .inr ⟨k + k, hk⟩, pos, ?_⟩
    rw [P]
    exact sure_round m false (X := X) (fun h => le_trans (by norm_num) (hi (of_decide_eq_true h)))
      (fun h => (lo (of_decide_eq_false h)).trans (by norm_num))
  rw [ite_eq_right c2]
  exact .inl (nanD_isNaN m _ x y)

end Mathri.Pow.F64.AnyMode.NoFma
