/-
`mathri_erfc_cr` with FMA in two stages (docs/erfc.md, `Mathri.Erfc.erfcRowFn`): to nearest the
first stage of `Mathri.Erfc.F64.CR.Row.Fn`, whose accepted results are `erfc x` rounded
(`erfcRow_acc`), from the checks of its rows (`ErfcRowOK`) alone; a rejected `x`, the ends and the other
modes take the program of every mode, correctly rounded on `Mathri.TMD.erfc_tmd` and `erf_tmd`.
-/
module

public import Mathri.Erfc.F64.CR.Row.Fn
public import Mathri.Erfc.F64.Row.Spec
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erfc.Spec
public import Mathri.F64.Directed
import Mathri.Erf.F64.CR.Row.Spec
import Mathri.Erf.F64.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-- **What the first stage accepts is `erfc x` rounded.** -/
theorem erfcRow_acc (f : Bool) {T : List (BitVec 64)} (h : ErfcRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 rcLo).toNat <
      (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat)
    (hacc : rowAcc f (erfcRowK f T x (f64w (absW x).toNat))
      (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12)) :
    Fin64 x ∧ val x ≠ 0 ∧
      Fin64 (ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2) ∧
      val (ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2) =
        Model.roundAt fmt (erfc (val x)) ∧
      val (ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2) ≠ 0 ∧
      |val (ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2)| ≤ 8 := by
  obtain ⟨hx, hx0, hv⟩ := erfcRow_val f h hr
  exact ⟨hx, hx0, hv.round f hacc⟩

/-- The program: to nearest two stages, in the other modes `g`. -/
def erfcRowFn (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) : Fn1D :=
  rowRn name dir (erfcRowIR f T g cold dir) g

theorem erfcRowFn_run (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) :
    (erfcRowFn f T cold dir g name).run = erfcRowF f T g.run := by
  funext x
  unfold erfcRowFn
  rw [rowRn_run, erfcRowIR_eval]

private theorem erfcRowF_cases (f : Bool) {T : List (BitVec 64)} (h : ErfcRowOK T) (g : Binary64 → Binary64)
    (x : Binary64) : erfcRowF f T g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧ Fin64 (erfcRowF f T g x) ∧
      val (erfcRowF f T g x) = Model.roundAt fmt (erfc (val x)) ∧ val (erfcRowF f T g x) ≠ 0 ∧
      |val (erfcRowF f T g x)| ≤ 8) := by
  unfold erfcRowF
  split_ifs with h1 h2
  · exact .inr (erfcRow_acc f h h1 h2)
  · exact .inl rfl
  · exact .inl rfl

/-- **`mathri_erfc_cr` in round-to-nearest.** -/
theorem erfcRow_spec (f : Bool) {T : List (BitVec 64)} (h : ErfcRowOK T) {g : Fn1D} (hg : ErfcSpec64CR g.run)
    (cold dir name : String) : ErfcSpec64CR (erfcRowFn f T cold dir g name).run := by
  rw [erfcRowFn_run]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfcRowF f T g.run x = g.run x := fun x hx => by
    rcases erfcRowF_cases f h g.run x with e | ⟨e1, e2, -⟩
    · exact e
    · exact absurd ⟨e1, e2⟩ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases erfcRowF_cases f h g.run x with e | ⟨-, -, e1, e2, -⟩
    · rw [e]; exact g1 x hx
    · exact ⟨e1, e2⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

/-- **`mathri_erfc_cr` in every mode.** -/
theorem erfcRow_isRound (f : Bool) {T : List (BitVec 64)} (h : ErfcRowOK T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → IsRound m (erfc (val x)) (g.runM m x))
    (cold dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) :
    IsRound m (erfc (val x)) ((erfcRowFn f T cold dir g name).runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1D.runM_nearest, erfcRowFn_run]
    have g0 := hg .nearest hx
    rw [Fn1D.runM_nearest] at g0
    rcases erfcRowF_cases f h g.run x with e | ⟨-, -, e1, e2, e3, e4⟩
    · rw [e]; exact g0
    · unfold IsRound
      rw [ite_eq_left (by
        rw [← e2]; refine e4.trans ?_
        rw [maxR, posMax_eq]; norm_num)]
      exact ⟨e1, e2, fun h => absurd (e2.trans h) e3⟩
  · unfold erfcRowFn
    rw [rowRn_runM name dir hm]; exact hg m hx

/-- No run fails if none of `g` does. -/
theorem erfcRowFn_noFail (f : Bool) (T : List (BitVec 64)) (cold dir : String) {g : Fn1D} (name : String)
    (hg : ∀ x, g.fails x = false) (x : Binary64) : (erfcRowFn f T cold dir g name).fails x = false := by
  unfold Fn1D.fails erfcRowFn rowRn erfcRowIR
  refine noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_note <| noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_let rfl fun _ => noFail_note <| noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  refine noFail_unpack (by cases f <;> rfl) fun _ => noFail_note <| noFail_let rfl fun _ =>
    noFail_let rfl fun _ => ?_
  exact noFail_ite (by cases f <;> rfl) (Exp.failsP_of_hasFail _ _ rfl _) (noFail_cold hg _ rfl)

end Mathri.Erfc
