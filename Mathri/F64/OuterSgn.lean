/-
The ends of an enclosure for the inputs of trivial results in binary64 (`Mathri.F64.quickCond`), of a function
with the sign of `x`: for a tiny `x` they are `x` and the next number to one side, and for a huge one a constant
`±c`, which truncates the value toward zero, and its neighbour away from zero (`Mathri.F64.endsSF`). Selects choose
what the ends start from and their side, so that inputs of every magnitude, which are mostly tiny or huge, meet no
branch that no predictor learns. (`Mathri.F64.outerIR` is the same for a positive function.)
-/
module

public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ
public import Mathri.F64.Quick
public import Mathri.Promise.Far
import Mathri.F64.EndsW
import Mathri.F64.Ops
import Mathri.F64.Sign
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- What the ends of a function start from: the words `p` and `n` of the truncations for a huge `x > 0` and
`x < 0`, and, for a tiny `x`, the sign word of the value less `x`, that of `x` if `none`. -/
structure OuterS where
  p : ℕ
  n : ℕ
  near : Option (Exp [.f64] .u64)

/-- `±c`, the truncation for a huge `x`. -/
noncomputable def OuterS.far (o : OuterS) (x : Binary64) : Binary64 := if val x < 0 then d64 o.n else d64 o.p

/-- The sign word for a tiny `x`. -/
def OuterS.side (o : OuterS) (x : Binary64) : BitVec 64 :=
  (o.near.getD (.bits64 (v# 0))).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The ends for the inputs of `quickCond S B`. -/
def outerSIR (o : OuterS) (S : ℕ) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "far" (.ite (.lt64 (v# 0) (.f64 0)) (.f64 o.n) (.f64 o.p)) <|
  .let_ "c" (.ite ((F64.smallE S).rename Var.succ) (v# 1) (v# 0)) <|
  match o.near with
  | none => .let_ "e" (.bits64 (v# 0)) endsSIR
  | some e =>
    .let_ "near" (e.rename fun v => .succ (.succ v)) <|
    .let_ "uc" (.bits64 (v# 1)) <|
    .let_ "c" (v# 2) <|
    .let_ "e" (.ite ((F64.smallE S).rename fun v => .succ (.succ (.succ (.succ (.succ v))))) (v# 2) (v# 1)) endsSIR

private theorem rename_run {Γ : List Ty} {t : Ty} (e : Exp [.f64] t) (r : Ren [.f64] Γ) (x : Binary64) (σ : Env Γ)
    (h : σ.get (r .zero) = x) :
    (e.rename r).evalP (fun w => ExecFloat.Binary.ofNatBits w) σ =
      e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  have := Exp.rename_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) e r (.cons x .nil) σ
    fun v => by cases v with | zero => exact h | succ v => cases v
  rwa [Exp.evalM_nearest, Exp.evalM_nearest] at this

theorem outerSIR_eval (o : OuterS) {S : ℕ} (hS : S < 2 ^ 63) {x : Binary64} (hx : Fin64 x) :
    let r := if ExecFloat.Binary.toNatBits x % 2 ^ 63 < S then endsSF x (o.side x)
      else endsSF (o.far x) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (o.far x)))
    (outerSIR o S).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ()) := by
  have hs := F64.smallE_iff .nearest (fun w => ExecFloat.Binary.ofNatBits w) x hS
  rw [Exp.evalM_nearest] at hs
  have hn : x < (ExecFloat.Binary.ofNatBits 0 : Binary64) ↔ val x < 0 := by
    obtain ⟨f0, v0⟩ := val_w0
    exact (lt_iff hx f0).trans (by rw [v0])
  have hsm : (F64.smallE S).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 < S) := Bool.eq_iff_iff.2 (hs.trans decide_eq_true_iff.symm)
  have hfar : (if decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary64)) = true then
      (ExecFloat.Binary.ofNatBits o.n : Binary64) else ExecFloat.Binary.ofNatBits o.p) = o.far x := by
    unfold OuterS.far
    simp only [decide_eq_true_eq, hn]
  unfold outerSIR
  cases hne : o.near with
  | none =>
    simp only [Exp.evalP, Env.get, endsSIR_eval]
    rw [rename_run _ _ x _ (by rfl), hsm, hfar]
    simp only [decide_eq_true_eq]
    have hside : o.side x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := by
      unfold OuterS.side; rw [hne]; rfl
    rw [hside]
    split_ifs <;> rfl
  | some e =>
    simp only [Exp.evalP, Env.get, endsSIR_eval]
    rw [rename_run (F64.smallE S) _ x _ (by rfl), rename_run (F64.smallE S) _ x _ (by rfl),
      rename_run e _ x _ (by rfl), hsm, hfar]
    simp only [decide_eq_true_eq]
    have hside : o.side x = e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
      unfold OuterS.side; rw [hne]; rfl
    rw [hside]
    split_ifs <;> rfl

/-- `slow` with the ends for the tiny and the huge `x` in front. -/
def outerSFn (o : OuterS) (S B : ℕ) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, .ite (F64.quickCond S B)
    (.note (.rem "Tiny or huge |x|: the ends are c and its neighbour toward the value.") (outerSIR o S))
    (slow.far slowName (v# 0))⟩

/-- **`outerSFn` returns what `slow` does, or strict ends of `F x`** for a finite `x`, from those for a tiny
`x` and the truncations for a huge one; `[x, x]` at the zeros. -/
theorem outerSFn_or {o : OuterS} {S B : ℕ} (hS : 2 ^ 52 ≤ S) (hSB : S < B) (hB : B < 0x7ff0000000000000)
    {F : ℝ → ℝ} (hz : ∀ x, Fin64 x → val x = 0 → o.side x &&& 0x7fffffffffffffff#64 = 0)
    (ht : ∀ x, Fin64 x → |val x| < wordAbs S → EnclX (endsSF x (o.side x)).1 (endsSF x (o.side x)).2 (F (val x)))
    (hf : ∀ x, Fin64 x → wordAbs B ≤ |val x| → TruncOK (o.far x) (F (val x)))
    (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (outerSFn o S B slow slowName name).run x = slow.run x ∨ Fin64 x ∧
      EnclX ((outerSFn o S B slow slowName name).run x).1 ((outerSFn o S B slow slowName name).run x).2 (F (val x)) ∧
      (val x = 0 → (outerSFn o S B slow slowName name).run x = (x, x)) := by
  have hrun : (outerSFn o S B slow slowName name).run x =
      if (F64.quickCond S B).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true then
        (((outerSIR o S).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
          ((outerSIR o S).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1)
      else slow.run x := by
    unfold outerSFn Fn1DI.run Exp.eval
    simp only [Exp.evalP]
    split_ifs <;> rfl
  rw [hrun]
  split_ifs with h
  · rw [← Exp.evalM_nearest] at h
    obtain ⟨hx, h⟩ := F64.quickCond_spec hS hSB hB h
    rw [outerSIR_eval o (hSB.trans (hB.trans (by norm_num))) hx]
    refine .inr ⟨hx, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1]
      exact ⟨ht x hx h2, fun h0 => endsSF_zero_mag x (hz x hx h0)⟩
    · rw [ite_eq_right (by omega)]
      refine ⟨enclX_trunc (hf x hx h2), fun h0 => ?_⟩
      have hB0 : 0 < wordAbs B := by unfold wordAbs; positivity
      rw [h0, abs_zero] at h2
      exact absurd h2 (not_le.2 hB0)
  · exact .inl rfl

end Mathri.F64
