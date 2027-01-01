/-
The ends of an enclosure for the inputs of trivial results in binary64 (`Mathri.F64.quickCond`): the finite `x`
of a tiny magnitude and those of a huge one. The ends are a word `L`, one of four constants by the size and the
sign of `x`, and the next word, or `L` itself for `x = 0`:

    x tiny:  1 or its neighbour below       x huge:  the largest finite, +0, or 1's neighbour below

Selects choose them, so that inputs of every magnitude, which are mostly tiny or huge, meet no branch that no
predictor learns. `Mathri.F64.outerIn` puts them in front of a program `slow`.
-/
module

public import Mathri.F64.Quick
public import Mathri.F64.EndsW
import Mathri.F64.Exact
import Mathri.F64.Ops
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- `x < 0`, in numbers. -/
private theorem neg_iff {x : Binary64} (hx : Fin64 x) : x < d64 0 ↔ val x < 0 := by
  obtain ⟨f0, v0⟩ := val_w0
  exact (lt_iff hx f0).trans (by rw [show val (d64 0) = 0 from v0])

/-- The four words below the ends: for a tiny `x ≥ 0` and `x < 0`, for a huge `x > 0` and `x < 0`. -/
structure Outer where
  tp : BitVec 64
  tn : BitVec 64
  hp : BitVec 64
  hn : BitVec 64

/-- The ends for the inputs of `quickCond S B`. -/
def outerIR (o : Outer) (S : ℕ) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "near" (.ite (.lt64 (v# 0) (.f64 0)) (.word o.tn) (.word o.tp)) <|
  .let_ "far" (.ite (.lt64 (v# 1) (.f64 0)) (.word o.hn) (.word o.hp)) <|
  .let_ "lo" (.ite ((F64.smallE S).rename fun v => .succ (.succ v)) (v# 1) (v# 0)) <|
  .let_ "step" (.ite (.ult (.word 0#64) (F64.axE.rename fun v => .succ (.succ (.succ v)))) (.word 1#64) (.word 0#64)) <|
  .tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (.iadd (v# 1) (v# 0))) .tnil)

/-- The lower word. -/
def Outer.low (o : Outer) (small neg : Bool) : BitVec 64 :=
  if small then (if neg then o.tn else o.tp) else (if neg then o.hn else o.hp)

theorem outerIR_eval (o : Outer) {S : ℕ} (hS : S < 2 ^ 63) (pool : ℕ → Binary32) (x : Binary64) :
    let w := ExecFloat.Binary.toNatBits x % 2 ^ 63
    let L := o.low (decide (w < S)) (decide (x < d64 0))
    (outerIR o S).evalP pool (.cons x .nil) =
      (ExecFloat.Binary.ofNatBits L.toNat,
        ExecFloat.Binary.ofNatBits (L + (if 0 < w then 1#64 else 0#64)).toNat, ()) := by
  have hs := F64.smallE_iff .nearest pool x hS
  have ha := F64.axE_toNat .nearest pool x
  rw [Exp.evalM_nearest] at hs ha
  have hs' : (F64.smallE S).evalP pool (.cons x .nil) = decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 < S) :=
    Bool.eq_iff_iff.2 (hs.trans decide_eq_true_iff.symm)
  have hr (Γ : List Ty) (t : Ty) (e : Exp [.f64] t) (r : Ren [.f64] Γ) (σ : Env Γ)
      (h : Ren.Agree r (.cons x .nil) σ) : (e.rename r).evalP pool σ = e.evalP pool (.cons x .nil) := by
    have := Exp.rename_evalM .nearest pool e r (.cons x .nil) σ h
    rwa [Exp.evalM_nearest, Exp.evalM_nearest] at this
  unfold outerIR
  simp only [Exp.evalP, Env.get]
  rw [hr _ _ (F64.smallE S) _ _ (fun v => by cases v with | zero => rfl | succ v => cases v),
    hr _ _ F64.axE _ _ (fun v => by cases v with | zero => rfl | succ v => cases v), hs', ha]
  simp only [Outer.low, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod]

/-- `Y` lies strictly between the word `L` and the next, or above `L`, the largest finite. -/
def Step (L : BitVec 64) (Y : ℝ) : Prop :=
  L.toNat < 0x7ff0000000000000 ∧ val (ExecFloat.Binary.ofNatBits L.toNat : Binary64) < Y ∧
    (L.toNat + 1 = 0x7ff0000000000000 ∨ Y < val (ExecFloat.Binary.ofNatBits (L.toNat + 1) : Binary64))

/-- **What `outerIR` gives** on the inputs of `quickCond S B`: the ends around `Y`, if `Y` lies in the step of
the word for each size and sign of `x`, and is the value of the word for `x = 0`. -/
theorem outerIR_encl {o : Outer} {S B : ℕ} (hS : 2 ^ 52 ≤ S) (hSB : S < B) (hB : B < 0x7ff0000000000000)
    {pool : ℕ → Binary32} {x : Binary64} {Y : ℝ} (h : (F64.quickCond S B).evalP pool (.cons x .nil) = true)
    (h0 : val x = 0 → EnclX (ExecFloat.Binary.ofNatBits o.tp.toNat) (ExecFloat.Binary.ofNatBits o.tp.toNat) Y)
    (htp : |val x| < wordAbs S → 0 < val x → Step o.tp Y) (htn : |val x| < wordAbs S → val x < 0 → Step o.tn Y)
    (hhp : wordAbs B ≤ val x → Step o.hp Y) (hhn : val x ≤ -wordAbs B → Step o.hn Y) :
    Fin64 x ∧ EnclX ((outerIR o S).evalP pool (.cons x .nil)).1
      ((outerIR o S).evalP pool (.cons x .nil)).2.1 Y := by
  rw [← Exp.evalM_nearest] at h
  obtain ⟨hx, h⟩ := F64.quickCond_spec hS hSB hB h
  refine ⟨hx, ?_⟩
  rw [outerIR_eval o (hSB.trans (hB.trans (by norm_num)))]
  obtain ⟨-, -, hw1, hw⟩ := val_word_sign x hx
  have hsgn := neg_iff hx
  set w := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwd
  have step {L : BitVec 64} (hs : Step L Y) (hv : val x ≠ 0) :
      EnclX (ExecFloat.Binary.ofNatBits L.toNat)
        (ExecFloat.Binary.ofNatBits (L + (if 0 < w then 1#64 else 0#64)).toNat) Y := by
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => hv (hw h)
    obtain ⟨h1, h2, h3⟩ := hs
    rw [ite_eq_left hw0, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact enclX_step64 h1 h2 h3
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases lt_trichotomy (val x) 0 with hv | hv | hv
    · simp only [Outer.low, h1, hsgn.2 hv, decide_true, ite_true]
      exact step (htn h2 hv) hv.ne
    · have hn : ¬ x < d64 0 := fun h => (hsgn.1 h).ne hv
      have hw0 : ¬ 0 < w := fun h => hw1 h.ne' hv
      simp only [Outer.low, h1, hn, hw0, decide_true, decide_false, ite_true, ite_false, BitVec.add_zero,
        Bool.false_eq_true]
      exact h0 hv
    · have hn : ¬ x < d64 0 := fun h => (hsgn.1 h).not_gt hv
      simp only [Outer.low, h1, hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      exact step (htp h2 hv) hv.ne'
  · have hns : ¬ w < S := by omega
    have hB0 : 0 < wordAbs B := by unfold wordAbs; positivity
    rcases le_total 0 (val x) with hv | hv
    · have hn : ¬ x < d64 0 := fun h => (hsgn.1 h).not_ge hv
      rw [abs_of_nonneg hv] at h2
      simp only [Outer.low, hns, hn, decide_false, ite_false, Bool.false_eq_true]
      exact step (hhp h2) (hB0.trans_le h2).ne'
    · rw [abs_of_nonpos hv] at h2
      have hv' : val x < 0 := by linarith only [h2, hB0]
      simp only [Outer.low, hns, hsgn.2 hv', decide_false, decide_true, ite_false, ite_true, Bool.false_eq_true]
      exact step (hhn (by linarith only [h2])) hv'.ne

/-! ## The four words of the exponentials -/

set_option maxRecDepth 100000 in
/-- Above `1` by less than its step. -/
theorem step_one {Y : ℝ} (h1 : 1 < Y) (h2 : Y < 1 + 1 / 2 ^ 52) : Step 0x3ff0000000000000#64 Y := by
  obtain ⟨-, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨-, v2⟩ := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
  push_cast at v1 v2
  exact ⟨by decide, v1.trans_lt h1, .inr (h2.trans_eq v2.symm)⟩

set_option maxRecDepth 100000 in
/-- Below `1` by less than its step. -/
theorem step_pred_one {Y : ℝ} (h1 : 1 - 1 / 2 ^ 53 < Y) (h2 : Y < 1) : Step 0x3fefffffffffffff#64 Y := by
  obtain ⟨-, v1⟩ := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  obtain ⟨-, v2⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1 v2
  exact ⟨by decide, v1.trans_lt h1, .inr (h2.trans_eq v2.symm)⟩

/-- An overflow. -/
theorem step_top {Y : ℝ} (h : 2 ^ 1024 - 2 ^ 971 < Y) : Step 0x7fefffffffffffff#64 Y :=
  ⟨by decide, val_wMaxF.2.trans_lt h, .inl rfl⟩

/-- An underflow. -/
theorem step_zero {Y : ℝ} (h0 : 0 < Y) (h1 : Y < 2 ^ (-1074 : ℤ)) : Step 0#64 Y :=
  ⟨by decide, val_w0.2.trans_lt h0, .inr (h1.trans_eq val_w1.2.symm)⟩

/-- `1` itself. -/
theorem encl_one : EnclX (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64).toNat)
    (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64).toNat) 1 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at v1
  exact (congrArg _ v1).mp (enclX_self f1)

end Mathri.F64
