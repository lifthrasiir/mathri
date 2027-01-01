/-
The program `anyFn` is its model `anyF`, in every mode.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log Mathri.Log.LFN FloatLib.Floats
open Mathri.Lgamma.F64.AnyMode.NoFma (P N)

section
variable {Γ : List Ty} (m : Mode) (pool : Nat → Binary32)

private theorem ite_ev {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ else b.evalM m pool ρ := by rw [Exp.evalM]

private theorem let_evalM' {s t : Ty} (n : String) (e : Exp Γ s) (a : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ n e a).evalM m pool ρ = a.evalM m pool (.cons (e.evalM m pool ρ) ρ) := by rw [Exp.evalM]

private theorem note_evalM' {t : Ty} (n : Note) (a : Exp Γ t) (ρ : Env Γ) :
    (Exp.note n a).evalM m pool ρ = a.evalM m pool ρ := by rw [Exp.evalM]

private theorem ite_dec {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} {p : Prop} [Decidable p] {A B : t.denote}
    (hc : (c.evalM m pool ρ : Bool) = decide p) (ha : a.evalM m pool ρ = A) (hb : b.evalM m pool ρ = B) :
    (Exp.ite c a b).evalM m pool ρ = if p then A else B := by
  rw [ite_ev, hc, ha, hb]
  by_cases h : p
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem resMIR_evalM (b : Bool) (q a : Exp Γ .f64) (ρ : Env Γ) :
    (resMIR b q a).evalM m pool ρ = resM m b (q.evalM m pool ρ) (a.evalM m pool ρ) := by
  cases b
  · simp only [resMIR, resM, Bool.false_eq_true, ite_false, dkPCall_evalM, Exp.evalM]
  · simp only [resMIR, resM, ite_true, Exp.evalM]

private theorem rowCallM_evalM (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCallM T z r).evalM m pool ρ =
      ((rowKerM false m (rowW T (r.evalM m pool ρ) (r.evalM m pool ρ)) (z.evalM m pool ρ) (z.evalM m pool ρ)).1,
        (rowKerM false m (rowW T (r.evalM m pool ρ) (r.evalM m pool ρ)) (z.evalM m pool ρ) (z.evalM m pool ρ)).2, ()) := by
  unfold rowCallM rowBodyM
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rowKerMIR_evalM]

private theorem polesBody_evalM (b : Bool) (x : Binary64) :
    (polesBody b).evalM m pool (.cons x .nil) = ((polesM m b x).1, (polesM m b x).2, ()) := by
  unfold polesBody
  simp only [Exp.evalM, resMIR_evalM, Env.get]
  rfl
end

/-- `if` on a `decide`. -/
theorem if_dec {α : Type} (p : Prop) [Decidable p] (a b : α) : (if decide p = true then a else b) = if p then a else b := by
  simp only [decide_eq_true_eq]

private theorem mainIR_evalM (m : Mode) (pool : Nat → Binary32) (b : Bool) (T : List (BitVec 64)) (x : Binary64) (ax : BitVec 64) :
    (mainIR b T).evalM m pool (.cons ax (.cons (bits64 x) (.cons x .nil))) =
      if rowR (ad m x (if geOne x then d64 0 else d64 w3)) = 0x70#32 then und
      else if (absW (sumM m b T x).1).toNat < wS.toNat then und
      else fixDD m (sumM m b T x).1 (sumM m b T x).2 := by
  unfold mainIR
  simp only [Exp.evalM, rowCallM_evalM, polesBody_evalM, fixDDIR_evalM, Env.get, Env.pushT, List.reverseAux, rowRMIR, rwIR]
  unfold sumM rowM geOne
  exact (if_dec _ _ _).trans (if_congr Iff.rfl rfl ((if_dec _ _ _).trans (if_congr Iff.rfl rfl rfl)))

private theorem logIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (lfCoreNIR true P N (.let_ "h" (v# 2) <| .let_ "l" (v# 1) fixDDIR)).evalM m pool (.cons x ρ) = logM m x := by
  rw [lnaCore_evalM]
  simp only [Exp.evalM, fixDDIR_evalM, Env.get]
  rfl

/-- **The program is the model.** -/
theorem anyFn_runM (m : Mode) (b : Bool) (T : List (BitVec 64)) (x : Binary64) : (anyFn b T).runM m x = anyF m b T x := by
  unfold anyFn anyF Fn1D.runM
  simp only [let_evalM', note_evalM']
  refine ite_dec m _ ?_ (ite_dec m _ rfl rfl (mainIR_evalM m _ b T x _)) (ite_dec m _ rfl ?_ (ite_dec m _ rfl rfl rfl))
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  · exact logIR_evalM m _ x _

end Mathri.Special.Digamma.F64.AnyMode
