/-
`mathri_erf_cr` with FMA in two stages (docs/erf.md, `Mathri.Erf.erfRowFn`): to nearest the first
stage of `Mathri.Erf.F64.CR.Row.Fn`, whose accepted results are `erf x` rounded (`erfRow_acc`), from
the checks of its rows (`Mathri.Erf.ErfRowOK`) alone; a rejected `x`, the ends and the other modes take the program
of every mode, correctly rounded on the axiom `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erf.F64.CR.Row.Fn
public import Mathri.Erf.F64.Row.Spec
public import Mathri.Erf.Spec
public import Mathri.F64.Directed
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-- `RN` is odd. -/
theorem rn_neg (v : ℝ) : Model.roundAt fmt (-v) = -Model.roundAt fmt v := by
  have := Model.roundAt_neg fmt v
  exact this

/-- **What the first stage accepts is `erf x` rounded.** -/
theorem erfRow_acc (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 erLo).toNat < erN)
    (hacc : rowAcc f (erfRowK f T (f64w (absW x).toNat)) (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12)) :
    Fin64 x ∧ val x ≠ 0 ∧
    Fin64 (a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x) ∧
      val (a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x) =
        Model.roundAt fmt (erf (val x)) ∧
      val (a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x) ≠ 0 ∧
      |val (a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x)| ≤
        8 := by
  obtain ⟨hx, hx0, hv⟩ := erfRow_val f h hr
  refine ⟨hx, hx0, ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := hv.round f hacc
  generalize ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2 = y at *
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at k2
    exact ⟨k1, k2, k3, k4⟩
  · rw [abs_of_nonpos (s2 (by omega)), erf_neg, rn_neg] at k2
    exact ⟨neg_fin k1, by rw [val_neg k1, k2, neg_neg], by rw [val_neg k1]; exact neg_ne_zero.2 k3,
      by rw [val_neg k1, abs_neg]; exact k4⟩

/-- The program: to nearest two stages, in the other modes `g`. -/
def erfRowFn (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) : Fn1D :=
  rowRn name dir (erfRowIR f T g cold dir) g

theorem erfRowFn_run (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) :
    (erfRowFn f T cold dir g name).run = erfRowF f T g.run := by
  funext x
  unfold erfRowFn
  rw [rowRn_run, erfRowIR_eval]

private theorem erfRowF_cases (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) (g : Binary64 → Binary64)
    (x : Binary64) : erfRowF f T g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧ Fin64 (erfRowF f T g x) ∧
      val (erfRowF f T g x) = Model.roundAt fmt (erf (val x)) ∧ val (erfRowF f T g x) ≠ 0 ∧
      |val (erfRowF f T g x)| ≤ 8) := by
  unfold erfRowF
  split_ifs with h1 h2
  · exact .inr (erfRow_acc f h h1 h2)
  · exact .inl rfl
  · exact .inl rfl

/-- **`mathri_erf_cr` in round-to-nearest.** -/
theorem erfRow_spec (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D} (hg : ErfSpec64CR g.run)
    (cold dir name : String) : ErfSpec64CR (erfRowFn f T cold dir g name).run := by
  rw [erfRowFn_run]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfRowF f T g.run x = g.run x := fun x hx => by
    rcases erfRowF_cases f h g.run x with e | ⟨e1, e2, -⟩
    · exact e
    · exact absurd ⟨e1, e2⟩ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases erfRowF_cases f h g.run x with e | ⟨-, -, e1, e2, -⟩
    · rw [e]; exact g1 x hx
    · exact ⟨e1, e2⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

/-- **`mathri_erf_cr` in every mode.** -/
theorem erfRow_isRound (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → erf (val x) ≠ 0 → IsRound m (erf (val x)) (g.runM m x))
    (cold dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) ((erfRowFn f T cold dir g name).runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1D.runM_nearest, erfRowFn_run]
    have g0 := hg .nearest hx h0
    rw [Fn1D.runM_nearest] at g0
    rcases erfRowF_cases f h g.run x with e | ⟨-, -, e1, e2, e3, e4⟩
    · rw [e]; exact g0
    · unfold IsRound
      rw [ite_eq_left (by
        rw [← e2]; refine e4.trans ?_
        rw [maxR, posMax_eq]; norm_num)]
      exact ⟨e1, e2, fun h => absurd (e2.trans h) e3⟩
  · unfold erfRowFn
    rw [rowRn_runM name dir hm]; exact hg m hx h0

/-! ## No run fails -/

section
variable {Γ : List Ty} {t : Ty} {ρ : Env Γ}

theorem noFail_let {nm : String} {s : Ty} {e : Exp Γ s} {b : Exp (s :: Γ) t}
    (he : e.hasFail = false) (hb : ∀ v, b.failsP rwPool (.cons v ρ) = false) :
    (Exp.let_ nm e b).failsP rwPool ρ = false := by
  show (e.failsP rwPool ρ || b.failsP rwPool _) = false
  rw [Exp.failsP_of_hasFail rwPool e he, hb]; rfl

theorem noFail_note {n : Note} {e : Exp Γ t} (he : e.failsP rwPool ρ = false) :
    (Exp.note n e).failsP rwPool ρ = false := he

theorem noFail_unpack {nms : List String} {ts : List Ty} {e : Exp Γ (.tup ts)}
    {b : Exp (ts.reverseAux Γ) t}
    (he : e.hasFail = false) (hb : ∀ v, b.failsP rwPool (Env.pushT v ρ) = false) :
    (Exp.unpack e b nms).failsP rwPool ρ = false := by
  show (e.failsP rwPool ρ || b.failsP rwPool _) = false
  rw [Exp.failsP_of_hasFail rwPool e he, hb]; rfl

theorem noFail_ite {c : Exp Γ .bool} {a b : Exp Γ t} (hc : c.hasFail = false)
    (ha : a.failsP rwPool ρ = false) (hb : b.failsP rwPool ρ = false) :
    (Exp.ite c a b).failsP rwPool ρ = false := by
  show (c.failsP rwPool ρ || if c.evalP rwPool ρ then a.failsP rwPool ρ else b.failsP rwPool ρ) = false
  rw [Exp.failsP_of_hasFail rwPool c hc, ha, hb, ite_self]; rfl

theorem noFail_cold {g : Fn1D} (hg : ∀ x, g.fails x = false) (cold : String) {x : Exp Γ .f64}
    (hx : x.hasFail = false) : (g.cold cold x).failsP rwPool ρ = false := by
  show ((x.failsP rwPool ρ || false) || g.fails (x.evalP rwPool ρ)) = false
  rw [Exp.failsP_of_hasFail rwPool x hx, hg]; rfl

theorem noFail_dir {g : Fn1D} (hg : ∀ x, g.fails x = false) (dir : String) {x : Exp Γ .f64}
    (hx : x.hasFail = false) : (dirCall g dir x).failsP rwPool ρ = false := by
  show ((x.failsP rwPool ρ || false) || g.fails (x.evalP rwPool ρ)) = false
  rw [Exp.failsP_of_hasFail rwPool x hx, hg]; rfl

end

/-- No run fails if none of `g` does. -/
theorem erfRowFn_noFail (f : Bool) (T : List (BitVec 64)) (cold dir : String) {g : Fn1D} (name : String)
    (hg : ∀ x, g.fails x = false) (x : Binary64) : (erfRowFn f T cold dir g name).fails x = false := by
  unfold Fn1D.fails erfRowFn rowRn erfRowIR
  refine noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_note <| noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_let rfl fun _ => noFail_note <| noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  refine noFail_unpack (by cases f <;> rfl) fun _ => noFail_note <| noFail_let rfl fun _ =>
    noFail_let rfl fun _ => ?_
  exact noFail_ite (by cases f <;> rfl) (Exp.failsP_of_hasFail _ _ rfl _) (noFail_cold hg _ rfl)

end Mathri.Erf
