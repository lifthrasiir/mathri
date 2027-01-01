/-
`mathri_tgamma` without FMA in the caller's rounding mode, on `-1.59 < x < 2.4`, from
`Mathri.Tgamma.F64.AnyMode.NoFma`: the `_cr` entry of the directed modes (`altDir`,
`Mathri.AltDir64`), the pN entries (`altP3`, `altP0`, `Mathri.TryMode`) and `mathri_tgamma_in`
(`tryIn`, `Mathri.TryIn`). Elsewhere the kernel returns NaN and the present program runs.
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Spec
public import Mathri.Tgamma.F64.AnyMode.NoFma.Arms
public import Mathri.Tgamma.F64.P3.Gen
public import Mathri.Tgamma.F64.P0.Gen
public import Mathri.Tgamma.Promise
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Try
public import Mathri.Promise.TryNaN
public import Mathri.Promise.TryIn
import Mathri.F64.ModeEnds
import Mathri.F64.Ovf
import Mathri.F64.Bits
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
import Mathri.F64.ModeDD
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma.Inst

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Tgamma Mathri.Tgamma.F64.AnyMode.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

private theorem nanIR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (nanIR Γ).evalM m pool ρ = altNaN64 := by
  simp only [nanIR, Exp.evalM]; rfl

private theorem nan2IR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (nan2IR Γ).evalM m pool ρ = (altNaN64, altNaN64, ()) := by
  simp only [nan2IR, Exp.evalM, nanIR_evalM]

private theorem tinyIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (tinyIR.evalM m pool (.cons x .nil) : Bool) = decide (Tiny x) := by
  simp only [tinyIR, Exp.evalM, Env.get]
  unfold Tiny
  simp only [decide_eq_true_eq, ← BitVec.lt_def]
  split_ifs <;> simp_all

private theorem overIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (overIR.evalM m pool (.cons x .nil) : Bool) = decide (Over x) := by
  simp only [overIR, Exp.evalM, Env.get]
  unfold Over
  simp only [← BitVec.lt_def]

private theorem armIR_evalM {T : Ty} (t o k : Exp [.f64] T) (m : Mode) (pool : Nat → Binary32)
    (x : Binary64) :
    (armIR t o k).evalM m pool (.cons x .nil) =
      if Tiny x then t.evalM m pool (.cons x .nil)
      else if Over x then o.evalM m pool (.cons x .nil) else k.evalM m pool (.cons x .nil) := by
  have e : (armIR t o k).evalM m pool (.cons x .nil) =
      if (tinyIR.evalM m pool (.cons x .nil) : Bool) then t.evalM m pool (.cons x .nil)
      else if (overIR.evalM m pool (.cons x .nil) : Bool) then o.evalM m pool (.cons x .nil)
      else k.evalM m pool (.cons x .nil) := by
    simp only [armIR, Exp.evalM]; rfl
  rw [e, tinyIR_evalM, overIR_evalM]
  simp only [decide_eq_true_eq]

private theorem recIR_evalM (m : Mode) (pool : Nat → Binary32) {x : Binary64} (h : Tiny x) :
    recIR.evalM m pool (.cons x .nil) = ExecFloat.Binary.div one64 x m := by
  have e : (denIR.evalM m pool (.cons x .nil) : Binary64) = x := by
    have e0 : (denIR.evalM m pool (.cons x .nil) : Binary64) =
        if (tinyIR.evalM m pool (.cons x .nil) : Bool) then x
        else ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
      simp only [denIR, Exp.evalM, Env.get]
    rw [e0, tinyIR_evalM, ite_eq_left (decide_eq_true h)]
  have e1 : recIR.evalM m pool (.cons x .nil) =
      ExecFloat.Binary.div one64 (denIR.evalM m pool (.cons x .nil)) m := by
    simp only [recIR, Exp.evalM]; rfl
  rw [e1, e]

private theorem ovfIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ovfIR.evalM m pool (.cons x .nil) = ExecFloat.Binary.mul max64w max64w m := by
  simp only [ovfIR, Exp.evalM]; rfl

private theorem ovf_big (m : Mode) : one64 < ExecFloat.Binary.mul max64w max64w m := by
  cases m <;> decide +kernel

private theorem pnOvIR_evalM (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) : pnOvIR.evalM m pool (.cons x .nil) = pinf := by
  have e : pnOvIR.evalM m pool (.cons x .nil) =
      if one64 < ovfIR.evalM m pool (.cons x .nil) then pinf else altNaN64 := by
    simp only [pnOvIR, infIR, Exp.evalM, nanIR_evalM]; rfl
  rw [e, ovfIR_evalM, ite_eq_left (ovf_big m)]

/-- What `_cr` returns. -/
theorem crFn_runM (m : Mode) (x : Binary64) :
    (Tiny x ∧ crFn.runM m x = ExecFloat.Binary.div one64 x m) ∨
      (Over x ∧ crFn.runM m x = ExecFloat.Binary.mul max64w max64w m) ∨
      crFn.runM m x = altNaN64 ∨
      (domM m x ∧ crFn.runM m x = zivDDN m (EM m x) (kM m x).1 (kM m x).2) := by
  have e : crFn.runM m x = if Tiny x then ExecFloat.Binary.div one64 x m
      else if Over x then ExecFloat.Binary.mul max64w max64w m
      else (Fn1D.mk "" (kerIR zivIR nanIR)).runM m x := by
    unfold Fn1D.runM
    dsimp only [crFn]
    rw [armIR_evalM]
    split_ifs with h1 h2
    · exact recIR_evalM m _ h1
    · exact ovfIR_evalM m _ x
    · rfl
  by_cases h1 : Tiny x
  · exact .inl ⟨h1, by rw [e, ite_eq_left h1]⟩
  by_cases h2 : Over x
  · exact .inr (.inl ⟨h2, by rw [e, ite_eq_right h1, ite_eq_left h2]⟩)
  rw [ite_eq_right h1, ite_eq_right h2] at e
  refine .inr (.inr ?_)
  rw [e]
  unfold Fn1D.runM
  dsimp only
  rcases kerIR_evalM zivIR nanIR m (fun w => ExecFloat.Binary.ofNatBits w) x altNaN64
    (fun Γ ρ => nanIR_evalM m _ Γ ρ) with h | ⟨d, ρ, h⟩
  · exact .inl h
  refine .inr ⟨d, h.trans ?_⟩
  simp only [zivIR, Exp.evalM, Env.get, decide_eq_true_eq, nanIR_evalM]
  unfold zivDDN
  by_cases hc : zivEq m (ExecFloat.Binary.mul (kM m x).1 (EM m x) m) (kM m x).1 (kM m x).2
  · rw [ite_eq_left hc]; exact ite_eq_left hc
  · rw [ite_eq_right hc]; exact ite_eq_right hc

/-- What `_pN` returns. -/
theorem pnFn_runM (m : Mode) (x : Binary64) :
    (Tiny x ∧ pnFn.runM m x = ExecFloat.Binary.div one64 x m) ∨
      (Over x ∧ pnFn.runM m x = pinf) ∨
      pnFn.runM m x = altNaN64 ∨ (domM m x ∧ pnFn.runM m x = fixDD m (kM m x).1 (kM m x).2) := by
  have e : pnFn.runM m x = if Tiny x then ExecFloat.Binary.div one64 x m
      else if Over x then pinf else (Fn1D.mk "" (kerIR fixIR nanIR)).runM m x := by
    unfold Fn1D.runM
    dsimp only [pnFn]
    rw [armIR_evalM]
    split_ifs with h1 h2
    · exact recIR_evalM m _ h1
    · exact pnOvIR_evalM m _ x
    · rfl
  by_cases h1 : Tiny x
  · exact .inl ⟨h1, by rw [e, ite_eq_left h1]⟩
  by_cases h2 : Over x
  · exact .inr (.inl ⟨h2, by rw [e, ite_eq_right h1, ite_eq_left h2]⟩)
  rw [ite_eq_right h1, ite_eq_right h2] at e
  refine .inr (.inr ?_)
  rw [e]
  unfold Fn1D.runM
  dsimp only
  rcases kerIR_evalM fixIR nanIR m (fun w => ExecFloat.Binary.ofNatBits w) x altNaN64
    (fun Γ ρ => nanIR_evalM m _ Γ ρ) with h | ⟨d, ρ, h⟩
  · exact .inl h
  refine .inr ⟨d, h.trans ?_⟩
  simp only [fixIR, Exp.evalM, Env.get]
  rfl

private theorem endsSIR_free {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

private theorem orderPair (u v n : Binary64) :
    (if u < v then (u, v, ()) else if v < u then (v, u, ()) else (n, n, ())) =
      ((if u < v then (u, v) else if v < u then (v, u) else (n, n)).1,
        (if u < v then (u, v) else if v < u then (v, u) else (n, n)).2, ()) := by
  split_ifs <;> rfl

private theorem recEndsIR_evalM (m : Mode) (pool : Nat → Binary32) {x : Binary64} (h : Tiny x) :
    recEndsIR.evalM m pool (.cons x .nil) =
      let a := ExecFloat.Binary.div one64 x m
      let b := ExecFloat.Binary.sub zero64 (ExecFloat.Binary.div mone64 x m) m
      let r := if a < b then (a, b) else if b < a then (b, a) else (altNaN64, altNaN64)
      (r.1, r.2, ()) := by
  have h1 := h.1
  have h3 := recIR_evalM m pool h
  simp only [recEndsIR, Exp.evalM, Env.get, nan2IR_evalM, decide_eq_true_eq, h3, ← BitVec.lt_def,
    h1, ite_true]
  exact orderPair _ _ altNaN64

private theorem ovEndsIR_evalM (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) :
    ovEndsIR.evalM m pool (.cons x .nil) = (max64w, pinf, ()) := by
  have e : ovEndsIR.evalM m pool (.cons x .nil) =
      if one64 < ovfIR.evalM m pool (.cons x .nil) then (max64w, pinf, ())
      else (altNaN64, altNaN64, ()) := by
    simp only [ovEndsIR, infIR, Exp.evalM, nan2IR_evalM]; rfl
  rw [e, ovfIR_evalM, ite_eq_left (ovf_big m)]

/-- What `_in` returns outside the two other classes. -/
theorem inCore_runM (m : Mode) (x : Binary64) :
    (Fn1DI.mk "" (kerIR endsIR nan2IR)).runM m x = (altNaN64, altNaN64) ∨
      (domM m x ∧ (Fn1DI.mk "" (kerIR endsIR nan2IR)).runM m x = endsDD m (EM m x) (kM m x).1 (kM m x).2 (altNaN64, altNaN64)) := by
  unfold Fn1DI.runM
  dsimp only
  rcases kerIR_evalM endsIR nan2IR m (fun w => ExecFloat.Binary.ofNatBits w) x
    (altNaN64, altNaN64, ()) (fun Γ ρ => nan2IR_evalM m _ Γ ρ) with h | ⟨d, ρ, h⟩
  · exact .inl (by rw [h])
  refine .inr ⟨d, ?_⟩
  rw [h]
  have e : endsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (EM m x) (.cons (kM m x).2 (.cons (kM m x).1 ρ))) =
      ((endsDD m (EM m x) (kM m x).1 (kM m x).2 (altNaN64, altNaN64)).1,
        (endsDD m (EM m x) (kM m x).1 (kM m x).2 (altNaN64, altNaN64)).2, ()) := by
    simp only [endsIR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsSIR_free,
      endsSIR_eval, nan2IR_evalM]
    unfold endsDD endsOKDD zivEq lbDD ubDD errDD
    dsimp only
    by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (kM m x).1
        (ExecFloat.Binary.sub (kM m x).2 (ExecFloat.Binary.mul (kM m x).1 (EM m x) m) m) m)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (kM m x).1
        (ExecFloat.Binary.add (kM m x).2 (ExecFloat.Binary.mul (kM m x).1 (EM m x) m) m) m))
    · simp only [h1, true_and, ite_true, decide_eq_true_eq]
      split_ifs <;> rfl
    · simp only [h1, false_and, ite_false, Bool.false_eq_true]
  rw [e]

theorem inFn_runM (m : Mode) (x : Binary64) :
    inFn.runM m x = if Tiny x then
        (let a := ExecFloat.Binary.div one64 x m
         let b := ExecFloat.Binary.sub zero64 (ExecFloat.Binary.div mone64 x m) m
         if a < b then (a, b) else if b < a then (b, a) else (altNaN64, altNaN64))
      else if Over x then (max64w, pinf)
      else (Fn1DI.mk "" (kerIR endsIR nan2IR)).runM m x := by
  unfold Fn1DI.runM
  dsimp only [inFn]
  rw [armIR_evalM]
  split_ifs with h1 h2 h3 h4
  all_goals try rfl
  all_goals first
    | (rw [recEndsIR_evalM m _ h1]; dsimp only; simp only [*, ite_true, ite_false])
    | rw [ovEndsIR_evalM m]

/-! ## The special values -/

/-- The words that are not finite, and the zeros. -/
private theorem special :
    (∀ w : ℕ, w = 0 ∨ w = 0x8000000000000000 →
      Fin64 (ExecFloat.Binary.ofNatBits w) ∧ val (ExecFloat.Binary.ofNatBits w) = 0) ∧
    ¬ Fin64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
    ¬ Fin64 (ExecFloat.Binary.ofNatBits 0xfff0000000000000) := by
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  refine ⟨fun w hw => ?_, nf _ (by decide +kernel), nf _ (by decide +kernel)⟩
  rcases hw with rfl | rfl
  · obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩

/-- Outside the finite arguments without a pole. -/
private theorem out (w : ℕ) (hw : w = 0 ∨ w = 0x8000000000000000 ∨ w = 0x7ff0000000000000 ∨
    w = 0xfff0000000000000) :
    ¬ (Fin64 (ExecFloat.Binary.ofNatBits w) ∧ Reg (val (ExecFloat.Binary.ofNatBits w))) := by
  obtain ⟨z, pi, ni⟩ := special
  rintro ⟨f, r⟩
  rcases hw with h | h | h | h
  · exact r 0 (by rw [(z w (.inl h)).2]; simp)
  · exact r 0 (by rw [(z w (.inr h)).2]; simp)
  · subst h; exact pi f
  · subst h; exact ni f

private theorem tgEnds_congr {f g : Binary64 → Binary64} (hf : TgammaEnds64 f)
    (h : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → g x = f x) : TgammaEnds64 g := by
  obtain ⟨a, b, c, d, e, k⟩ := hf
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [h x fun c => Mathri.F64.nan_not_fin hx c.1]; exact a x hx
  · rw [h _ (out _ (.inl rfl))]; exact b
  · rw [h _ (out _ (.inr (.inl rfl)))]; exact c
  · rw [h _ (out _ (.inr (.inr (.inl rfl))))]; exact d
  · rw [h _ (out _ (.inr (.inr (.inr rfl))))]; exact e
  · rw [h x fun c => c.2 n hv]; exact k x hx n hn hv

private theorem tgInEnds_congr {f g : Binary64 → Binary64 × Binary64}
    (hf : f (ExecFloat.Binary.ofNatBits 0) =
        (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
      f (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
        (ExecFloat.Binary.ofNatBits 0xfff0000000000000, ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
      f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
        (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
      (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
        ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
      (ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).1 = true ∧
        ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).2 = true) ∧
      (∀ x : Binary64, Fin64 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
        ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true))
    (h : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → g x = f x) :
    g (ExecFloat.Binary.ofNatBits 0) =
        (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
      g (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
        (ExecFloat.Binary.ofNatBits 0xfff0000000000000, ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
      g (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
        (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
      (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
        ExecFloat.Binary.isNaN (g x).1 = true ∧ ExecFloat.Binary.isNaN (g x).2 = true) ∧
      (ExecFloat.Binary.isNaN (g (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).1 = true ∧
        ExecFloat.Binary.isNaN (g (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).2 = true) ∧
      (∀ x : Binary64, Fin64 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
        ExecFloat.Binary.isNaN (g x).1 = true ∧ ExecFloat.Binary.isNaN (g x).2 = true) := by
  obtain ⟨b, c, d, a, e, k⟩ := hf
  refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [h _ (out _ (.inl rfl))]; exact b
  · rw [h _ (out _ (.inr (.inl rfl)))]; exact c
  · rw [h _ (out _ (.inr (.inr (.inl rfl))))]; exact d
  · rw [h x fun c => Mathri.F64.nan_not_fin hx c.1]; exact a x hx
  · rw [h _ (out _ (.inr (.inr (.inr rfl))))]; exact e
  · rw [h x fun c => c.2 n hv]; exact k x hx n hn hv

/-! ## The entries -/

theorem cr_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) :
    crFn.runM m x = altNaN64 ∨ IsRound m (Real.Gamma (val x)) (crFn.runM m x) := by
  rcases crFn_runM m x with ⟨t, h⟩ | ⟨o, h⟩ | h | ⟨d, h⟩
  · rw [h]; exact .inr (tiny_run hm t).2
  · rw [h]; exact .inr (over_run hm o)
  · exact .inl h
  obtain ⟨-, -, e, B, -, H⟩ := kM_spec m d
  rw [h]
  exact zivDDN_spec m H

/-- `mathri_tgamma_cr` without FMA in the directed modes, on finite `x`. -/
def altDir : AltDir64 where
  func := "tgamma"
  F := .mk Real.Gamma
  alt := crFn
  lo := 0x0000000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x _ _ _ => by rw [Erased.out_mk]; exact cr_spec m hm x
  theorem_ := "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.cr_spec"

/-- A directed rounding is within an ulp. -/
private theorem directed_err (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (v : ℝ) :
    |Model.roundAt Mathri.F64.fmt v m - v| ≤ ulp v := by
  refine (Model.abs_roundAt_sub_le_halfUlps_mul _ v m).trans (le_of_eq ?_)
  rcases hm with rfl | rfl | rfl <;>
    simp [Model.IEEERoundingMode.halfUlps, ulp] <;> ring

/-- What the kernel and the two other classes give is within an ulp. -/
private theorem pn_close (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x y : Binary64}
    (c : (Tiny x ∧ y = ExecFloat.Binary.div one64 x m) ∨ (Over x ∧ y = pinf) ∨ (domM m x ∧ y = fixDD m (kM m x).1 (kM m x).2)) :
    Fin64 x ∧ Reg (val x) ∧ Close64 y (Real.Gamma (val x)) 0 := by
  rcases c with ⟨t, h⟩ | ⟨o, h⟩ | ⟨d, h⟩
  · have fx := tiny_fin t
    obtain ⟨e, -⟩ := tiny_run hm t
    obtain ⟨f, v⟩ := tiny_recval m t
    refine ⟨fx, (tiny_val_spec fx t).2.1, ?_⟩
    rw [h]
    refine .inl ⟨f, ?_⟩
    rw [v, ← e, zpow_zero, one_mul]
    exact directed_err m hm _
  · have fx := over_fin o
    obtain ⟨reg, hG⟩ := over_val_spec fx o
    refine ⟨fx, reg, ?_⟩
    rw [h]
    have G0 : 0 < Real.Gamma (val x) := lt_of_lt_of_le (by positivity) hG
    refine .inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 G0.le)]; rfl
    · rw [abs_of_pos G0, zpow_zero, one_mul]
      have u0 : 0 ≤ ulp (Real.Gamma (val x)) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have : max64 < (2 : ℝ) ^ 1024 := by
        rw [max64_def]
        exact sub_lt_self _ (by positivity)
      linarith only [this, hG, u0]
  · obtain ⟨fx, hreg, e, B, hB, H⟩ := kM_spec m d
    rw [h]
    obtain ⟨f, b⟩ := H.faithful hB hm
    exact ⟨fx, hreg, .inl ⟨f, by rw [zpow_zero, one_mul]; exact b⟩⟩

theorem pn_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) :
    pnFn.runM m x = altNaN64 ∨
      (Fin64 x ∧ Reg (val x) ∧ Close64 (pnFn.runM m x) (Real.Gamma (val x)) 0) := by
  rcases pnFn_runM m x with h | h | h | h
  · exact .inr (pn_close m hm (.inl h))
  · exact .inr (pn_close m hm (.inr (.inl h)))
  · exact .inl h
  · exact .inr (pn_close m hm (.inr (.inr h)))

theorem try_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TgammaSpec64 f.run p) (m : Mode)
    (hm : m.InC) : TgammaSpec64 (Kind.runTry .f64 f pnFn m) p := by
  have key : ∀ x, Kind.runTry .f64 f pnFn m x = f.run x ∨
      (Fin64 x ∧ Reg (val x) ∧
        Close64 (Kind.runTry .f64 f pnFn m x) (Real.Gamma (val x)) 0) := by
    intro x
    have e : Kind.runTry .f64 f pnFn m x =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (pnFn.runM m x) = false
        then pnFn.runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rcases pn_spec m (hm.resolve_left hn) x with c | c
    · rw [c] at hnan
      exact absurd hnan (by decide +kernel)
    · exact .inr c
  obtain ⟨h1, h2⟩ := hf
  have same : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → Kind.runTry .f64 f pnFn m x = f.run x := fun x h =>
    (key x).resolve_right fun c => h ⟨c.1, c.2.1⟩
  refine ⟨fun x hx hr => ?_, ?_⟩
  · rcases key x with e | ⟨-, -, c⟩
    · rw [e]; exact h1 x hx hr
    exact c.mono hp
  · exact tgEnds_congr h2 same

/-! ## With the arguments far below zero -/

private theorem undIR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (undIR Γ).evalM m pool ρ = ExecFloat.Binary.ofNatBits undW64.toNat := by
  simp only [undIR, Exp.evalM]; rfl

/-- What `pnFnN` returns. -/
private theorem pnFnN_runM (m : Mode) (x : Binary64) :
    (0xc32fffffffffffff < ExecFloat.Binary.toNatBits x ∧ pnFnN.runM m x = altNaN64) ∨
      pnFnN.runM m x = ExecFloat.Binary.ofNatBits undW64.toNat ∨
      ((Tiny x ∧ pnFnN.runM m x = ExecFloat.Binary.div one64 x m) ∨ (Over x ∧ pnFnN.runM m x = pinf) ∨
        (domM m x ∧ pnFnN.runM m x = fixDD m (kM m x).1 (kM m x).2)) := by
  have n : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have e : pnFnN.runM m x = if 0xc32fffffffffffff < ExecFloat.Binary.toNatBits x then altNaN64
      else if Tiny x then ExecFloat.Binary.div one64 x m
      else if Over x then pinf else (Fn1D.mk "" (kerIR fixIR undIR)).runM m x := by
    unfold Fn1D.runM
    dsimp only [pnFnN]
    have e1 : ∀ (a b : Exp [.f64] .f64) (pool : Nat → Binary32),
        (Exp.ite (.ult (.word 0xc32fffffffffffff#64) (.bits64 (v# 0))) a b).evalM m pool (.cons x .nil) =
          if (0xc32fffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat then a.evalM m pool (.cons x .nil)
          else b.evalM m pool (.cons x .nil) := fun a b pool => by
      simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    rw [e1, n, armIR_evalM, show (0xc32fffffffffffff#64).toNat = 0xc32fffffffffffff from rfl]
    split_ifs with h0 h1 h2
    · exact nanIR_evalM m _ _ _
    · exact recIR_evalM m _ h1
    · exact pnOvIR_evalM m _ x
    · rfl
  by_cases h0 : 0xc32fffffffffffff < ExecFloat.Binary.toNatBits x
  · exact .inl ⟨h0, by rw [e, ite_eq_left h0]⟩
  rw [ite_eq_right h0] at e
  by_cases h1 : Tiny x
  · exact .inr (.inr (.inl ⟨h1, by rw [e, ite_eq_left h1]⟩))
  by_cases h2 : Over x
  · exact .inr (.inr (.inr (.inl ⟨h2, by rw [e, ite_eq_right h1, ite_eq_left h2]⟩)))
  rw [ite_eq_right h1, ite_eq_right h2] at e
  refine .inr ?_
  rw [e]
  unfold Fn1D.runM
  dsimp only
  rcases kerIR_evalM fixIR undIR m (fun w => ExecFloat.Binary.ofNatBits w) x (ExecFloat.Binary.ofNatBits undW64.toNat)
    (fun Γ ρ => undIR_evalM m _ Γ ρ) with h | ⟨d, ρ, h⟩
  · exact .inl h
  refine .inr (.inr (.inr ⟨d, h.trans ?_⟩))
  simp only [fixIR, Exp.evalM, Env.get]
  rfl

private theorem far_int {x : Binary64} (fx : Fin64 x) (h : 0xc32fffffffffffff < ExecFloat.Binary.toNatBits x) :
    ∃ n : ℕ, 0 < n ∧ val x = -(n : ℝ) := by
  have hb := toNatBits_lt64 x
  have hs := (Mathri.F64.val_word_sign x fx).2.1 (by omega)
  have hc := F64.word_cmp fx (c := 0x4330000000000000) (by norm_num)
  have e : wordAbs 0x4330000000000000 = 2 ^ 52 := by unfold wordAbs; norm_num
  rw [e] at hc
  have h1 : (2 : ℝ) ^ (52 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast]
    rcases Nat.lt_or_ge 0x4330000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with h | h
    · exact (hc.2.2 h).le
    · exact (hc.2.1 (by omega)).ge
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 52 h1
  rw [sub_self, zpow_zero, mul_one] at hn
  have n0 : n < 0 := by
    have h2 : (n : ℝ) ≤ 0 := hn ▸ hs
    have h3 : n ≠ 0 := by rintro rfl; rw [hn] at h1; norm_num at h1
    have h4 : n ≤ 0 := by exact_mod_cast h2
    omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  refine ⟨k, by omega, ?_⟩
  rw [hn, show n = -(k : ℤ) by omega]
  push_cast; ring

theorem tryN_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TgammaSpec64 f.run p) (m : Mode)
    (hm : m.InC) : TgammaSpec64 (Kind.runTryN .f64 f pnFnN m) p := by
  have key : ∀ x, Kind.runTryN .f64 f pnFnN m x = f.run x ∨
      (0xc32fffffffffffff < ExecFloat.Binary.toNatBits x ∧ Kind.runTryN .f64 f pnFnN m x = altNaN64) ∨
      (Fin64 x ∧ Reg (val x) ∧
        Close64 (Kind.runTryN .f64 f pnFnN m x) (Real.Gamma (val x)) 0) := by
    intro x
    have e : Kind.runTryN .f64 f pnFnN m x =
        if m ≠ .nearest ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pnFnN.runM m x)) == undW64) = false
        then pnFnN.runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hu⟩ := h
    rcases pnFnN_runM m x with c | c | c
    · exact .inr (.inl c)
    · rw [c] at hu
      exact absurd hu (by decide +kernel)
    · exact .inr (.inr (pn_close m (hm.resolve_left hn) c))
  have nan : ExecFloat.Binary.isNaN altNaN64 = true := by decide +kernel
  obtain ⟨h1, a, b, c, d, e, k⟩ := hf
  obtain ⟨z, pi, -⟩ := special
  have same : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → ¬ 0xc32fffffffffffff < ExecFloat.Binary.toNatBits x →
      Kind.runTryN .f64 f pnFnN m x = f.run x := fun x h h' =>
    (key x).resolve_right fun c => c.elim (fun c => h' c.1) fun c => h ⟨c.1, c.2.1⟩
  have orNaN : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → ExecFloat.Binary.isNaN (f.run x) = true →
      ExecFloat.Binary.isNaN (Kind.runTryN .f64 f pnFnN m x) = true := fun x h h' => by
    rcases key x with e | ⟨-, e⟩ | e
    · rw [e]; exact h'
    · rw [e]; exact nan
    · exact absurd ⟨e.1, e.2.1⟩ h
  refine ⟨fun x hx hr => ?_, fun x hx => orNaN x (fun c => Mathri.F64.nan_not_fin hx c.1) (a x hx), ?_, ?_, ?_,
    orNaN _ (out _ (.inr (.inr (.inr rfl)))) e, fun x hx n hn hv => orNaN x (fun c => c.2 n hv) (k x hx n hn hv)⟩
  · rcases key x with e | ⟨w, -⟩ | ⟨-, -, c⟩
    · rw [e]; exact h1 x hx hr
    · obtain ⟨n, -, hv⟩ := far_int hx w
      exact absurd hv (hr n)
    exact c.mono hp
  · rw [same _ (out _ (.inl rfl)) (by decide +kernel)]; exact b
  · rw [same _ (out _ (.inr (.inl rfl))) (by decide +kernel)]; exact c
  · rw [same _ (out _ (.inr (.inr (.inl rfl)))) (by decide +kernel)]; exact d

/-- A `pN` entry, of `pnFnN`. -/
def altN (c : CertifiedTgamma) (hp : 0 ≤ c.p) (thm : String) : TryModeN :=
  ⟨tgamma64, fun g _ => fun
      | .cr => TgammaSpec64CR g
      | .p n => TgammaSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTgamma c, pnFnN,
    fun m hm => tryN_spec hp c.sound m hm, thm⟩

/-- `mathri_tgamma_p3` without FMA in the directed modes. -/
def altP3 : TryModeN := altN Tgamma.F64.P3.Gen.p3NoFma (by decide)
  "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.altP3"

/-- `mathri_tgamma_p0` without FMA in the directed modes. -/
def altP0 : TryModeN := altN Tgamma.F64.P0.Gen.p0NoFma (by decide)
  "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.altP0"

/-- `mathri_tgamma_p3` with FMA in the directed modes. -/
def altP3Fma : TryModeN := altN Tgamma.F64.P3.Gen.p3 (by decide)
  "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.altP3Fma"

/-- `mathri_tgamma_p0` with FMA in the directed modes. -/
def altP0Fma : TryModeN := altN Tgamma.F64.P0.Gen.p0 (by decide)
  "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.altP0Fma"

private theorem over_encl {G : ℝ} (hG : (2 : ℝ) ^ 1024 ≤ G) : EnclX max64w pinf G := by
  obtain ⟨fm, vm⟩ : Fin64 max64w ∧ val max64w = max64 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x7fefffffffffffff) (q := 9007199254740991 * 2 ^ 971)
      (by decide +kernel)
    refine ⟨f, ?_⟩
    unfold max64w
    rw [v, max64_def]
    push_cast
    rw [show (1024 : ℕ) = 53 + 971 from rfl, pow_add]
    ring
  have lt : max64 < (2 : ℝ) ^ 1024 := by
    rw [max64_def]; exact sub_lt_self _ (by positivity)
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have P : (0 : ℝ) < max64 := by
    rw [max64_def, show (1024 : ℕ) = 53 + 971 from rfl, pow_add, sub_pos]
    exact lt_mul_of_one_lt_left (by positivity) (by norm_num)
  have le : ∀ z : Binary64, Fin64 z → val z ≤ max64 := fun z fz => by
    have a := abs_val_le_max fz
    rw [posMax_eq] at a
    have e : max64 = 9007199254740991 * 2 ^ (971 : ℤ) := by
      rw [max64_def, show (1024 : ℕ) = 53 + 971 from rfl, pow_add,
        show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
      ring
    rw [e]; exact (le_abs_self _).trans a
  refine ⟨⟨.inr ⟨fm, by rw [vm]; exact (lt.trans_le hG).le⟩, .inl rfl, fun z fz a1 _ => ?_⟩,
    fun _ z fz c => ?_, fun _ _ c => ?_, fun c => absurd c (not_lt.2 G0.le)⟩
  · rcases a1 with c | ⟨-, c⟩
    · exact ninf_not_fin (c ▸ fm)
    rw [vm] at c
    exact absurd (le z fz) (not_le.2 c)
  · exact absurd (le z fz) (not_le.2 (c ▸ lt.trans_le hG))
  · rw [vm] at c; exact absurd c P.ne'

theorem in_orElse (m : Mode) (f : Binary64 → Binary64 × Binary64) (hf : TgammaSpec64In f) :
    TgammaSpec64In (InKind.orElse .f64 (inFn.runM m) f) := by
  have nan : ExecFloat.Binary.isNaN altNaN64 = true := by decide +kernel
  have key : ∀ x, InKind.orElse .f64 (inFn.runM m) f x = f x ∨
      (Fin64 x ∧ Reg (val x) ∧ EnclX (InKind.orElse .f64 (inFn.runM m) f x).1
        (InKind.orElse .f64 (inFn.runM m) f x).2 (Real.Gamma (val x))) := by
    intro x
    change (if ExecFloat.Binary.isNaN (inFn.runM m x).1 then f x else inFn.runM m x) = f x ∨
      (_ ∧ _ ∧ EnclX (if ExecFloat.Binary.isNaN (inFn.runM m x).1 then f x else inFn.runM m x).1
        (if ExecFloat.Binary.isNaN (inFn.runM m x).1 then f x else inFn.runM m x).2 _)
    split_ifs with h
    · exact .inl rfl
    rw [inFn_runM] at h ⊢
    by_cases t : Tiny x
    · rw [ite_eq_left t] at h ⊢
      have fx := tiny_fin t
      rcases tiny_ends m t (nan := (altNaN64, altNaN64)) with c | c
      · rw [c] at h; exact absurd nan h
      exact .inr ⟨fx, (tiny_val_spec fx t).2.1, c⟩
    by_cases o : Over x
    · rw [ite_eq_right t, ite_eq_left o] at h ⊢
      obtain ⟨reg, hG⟩ := over_val_spec (over_fin o) o
      exact .inr ⟨over_fin o, reg, over_encl hG⟩
    rw [ite_eq_right t, ite_eq_right o] at h ⊢
    rcases inCore_runM m x with c | ⟨d, c⟩
    · rw [c] at h; exact absurd nan h
    obtain ⟨fx, hreg, e, B, -, H⟩ := kM_spec m d
    rw [c] at h ⊢
    unfold endsDD at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with hc
    · exact .inr ⟨fx, hreg, enclX_ends (endsDD_ok H hc)⟩
    · exact absurd nan h
  have same : ∀ x, ¬ (Fin64 x ∧ Reg (val x)) → InKind.orElse .f64 (inFn.runM m) f x = f x :=
    fun x h => (key x).resolve_right fun c => h ⟨c.1, c.2.1⟩
  obtain ⟨h1, h2⟩ := hf
  refine ⟨fun x hx hr => ?_, tgInEnds_congr h2 same⟩
  rcases key x with e | ⟨-, -, c⟩
  · rw [e]; exact h1 x hx hr
  · exact c

/-- `mathri_tgamma_in` without FMA tries `inFn` in the directed modes. -/
def tryIn : TryIn where
  F := tgammaIn
  onRun f := TgammaSpec64In f
  promise_iff f := by
    show TgammaSpec64In f.run ↔ TgammaSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  anyMode := in_orElse
  theorem_ := "Mathri.Tgamma.F64.AnyMode.NoFma.Inst.in_orElse"

end Mathri.Tgamma.F64.AnyMode.NoFma.Inst
