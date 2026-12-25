/-
The certified binary64 `compoundn` with a fast path of `Mathri.Pow.F64.CR.FastRed` on the reduction
`cnRed` in front of a whole certified program, called cold: `compoundnCR`, `compoundnPN`, `compoundnIn`.
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.FsRed
public import Mathri.Pow.F64.CR.FastFns
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.CR.DdStage

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK rpow_lt_ovf)

/-- What the guard gives the specification. -/
theorem cnG'_dom {x : Binary64} {n : BitVec 64} (h : cnG.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 := by
  obtain ⟨fx, h1, h2, -, h4, -⟩ := cnG_dom h
  refine ⟨fx, ?_, fun h0 => ?_, h4⟩
  · linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  · rw [h0, abs_zero] at h2; exact absurd h2 (by norm_num)

theorem compoundnEnds_patch {f f' : Binary64 → BitVec 64 → Binary64} (h : CompoundnEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ cnG.evalP P0 (.cons n (.cons x .nil)) = true) : CompoundnEnds64 f' :=
  CompoundnEnds.patch h nan_fin64 fun x n => (H x n).imp_right cnG'_dom

/-- `2^X` is the power. -/
theorem cnRed_X {x : Binary64} {n : BitVec 64} (hx : cnG.evalP P0 (.cons n (.cons x .nil)) = true) :
    (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
  have h : 0 < 1 + val x := by linarith only [(cnG'_dom hx).2.1]
  have h : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = powR (1 + val x) n.toInt :=
    (pd_rpow h).symm
  exact h.trans (powR_int _ _)

variable {T E : List (BitVec 64)}

/-- What a fast path of `compoundn` promises. -/
def CompoundnKOK (k : Exp [.u64, .f64] (.tup [.f64, .u64])) (p : ℤ) : Prop :=
  k.hasFail = false ∧ ∀ (x : Binary64) (n : BitVec 64),
  cnG.evalP P0 (.cons n (.cons x .nil)) = true → (k.evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64 →
    Close64 (k.evalP P0 (.cons n (.cons x .nil))).1 ((1 + val x) ^ n.toInt) p

theorem compoundnP0_ok (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {p : ℤ}
    (hp : 0 ≤ p) : CompoundnKOK ((cnRed T).p0 E) p :=
  ⟨(cnRed T).p0_nf E, fun x n hg h => by
    have := Red.p0_spec (cnRed_ok hT) hE hE' hg h
    rw [cnRed_X hg] at this
    exact close_of_ulp hp this⟩

def compoundnPN {k : Exp [.u64, .f64] (.tup [.f64, .u64])} {p : ℤ} (hk : CompoundnKOK k p)
    (name slowName thm : String) (C : CertifiedCompoundn) (hC : C.p = p) : CertifiedCompoundn where
  fn := ⟨name, front1 cnG k slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1 cnG k slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_eval cnG slowName k C.fn.body _
    subst hC
    refine ⟨fun x n hd => ?_, compoundnEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · exact hk.2 x n h.1 h.2
      · exact C.sound.1 x n hd
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
  noFail x n := by
    refine (front1_fails cnG slowName rfl k hk.1 C.fn.body _).trans ?_
    split_ifs
    · rfl
    · exact C.noFail x n

variable (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

def compoundnCR (name slowName thm : String) (C : CertifiedCompoundnCR) : CertifiedCompoundnCR where
  fn := ⟨name, front1 cnG ((cnRed T).cr E) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1 cnG ((cnRed T).cr E) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_eval cnG slowName _ C.fn.body _
    have hf : ∀ x n, Fn2ND.fails ⟨name, front1 cnG ((cnRed T).cr E) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_fails cnG slowName rfl _ ((cnRed T).cr_nf E) C.fn.body _
    refine ⟨fun x n hd hF => ?_, compoundnEnds_patch C.sound.2.1 fun x n => ?_, fun x n h1 => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · obtain ⟨a, b, c⟩ := Red.cr_spec (cnRed_ok hT) hE hE' h.1 h.2
        have o := rpow_lt_ovf c
        rw [cnRed_X h.1] at b o
        exact ⟨fun _ => ⟨a, b⟩, fun g => absurd g (not_le.2 o)⟩
      · exact C.sound.1 x n hd hF
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x n h1

def compoundnIn (name slowName thm : String) (C : CertifiedCompoundnIn) : CertifiedCompoundnIn where
  fn := ⟨name, front2 cnG ((cnRed T).enc E) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Exp.evalP P0 (front2 cnG ((cnRed T).enc E) slowName C.fn.body)
        (.cons n (.cons x .nil)) = _ := fun x n => front2_eval cnG slowName _ C.fn.body _
    have hf : ∀ x n, Fn2NDI.fails ⟨name, front2 cnG ((cnRed T).enc E) slowName C.fn.body⟩ x n = _ :=
      fun x n => front2_fails cnG slowName rfl _ ((cnRed T).enc_nf E) C.fn.body _
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    refine ⟨fun x n hd hF => ?_, compoundnEnds_patch c2 fun x n => ?_, compoundnEnds_patch c3 fun x n => ?_,
      fun x n h1 => ?_⟩
    · rw [hf] at hF
      unfold Fn2NDI.run Exp.eval
      simp only [e]
      split_ifs at hF ⊢ with h
      · have := Red.enc_spec (cnRed_ok hT) hE hE' h.1 h.2
        rwa [cnRed_X h.1] at this
      · exact c1 x n hd hF
    · unfold Fn2NDI.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · unfold Fn2NDI.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact c4 x n h1

end Mathri.Compoundn.F64
