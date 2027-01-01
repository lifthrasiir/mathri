/-
`anyI` is its model `iM` in every mode (`anyI_runM`), and the parts that the other programs of the Bessel functions share.
-/
module

public import Mathri.Special.BesselIn.F64.AnyMode.Fn
import Mathri.Special.BesselIn.F64.Range

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI.F64
  Mathri.Special.BesselIn.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm wOne rowBody)
open Mathri.Special.Shi.F64 (rowCall)

section
variable {Γ : List Ty} (m : Mode)

theorem ite_evalM {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} {P : Prop} [Decidable P] {A B : t.denote}
    (hc : c.evalM m rwPool ρ = decide P) (ha : a.evalM m rwPool ρ = A) (hb : b.evalM m rwPool ρ = B) :
    (Exp.ite c a b).evalM m rwPool ρ = if P then A else B := by
  show (if c.evalM m rwPool ρ = true then _ else _) = _
  rw [hc, ha, hb]
  by_cases h : P <;> simp [h]

theorem unpack_evalM {nms : List String} {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts)) (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalM m rwPool ρ = b.evalM m rwPool (Env.pushT (c.evalM m rwPool ρ) ρ) := rfl

theorem let_evalM {nm : String} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalM m rwPool ρ = b.evalM m rwPool (.cons (e.evalM m rwPool ρ) ρ) := rfl

theorem note_evalM {t : Ty} (n : Note) (e : Exp Γ t) (ρ : Env Γ) : (Exp.note n e).evalM m rwPool ρ = e.evalM m rwPool ρ := rfl

private theorem ker_evalM (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (SL.compile ops n (.tcons (SL.varIR (SL.after ops n) i) (.tcons (SL.varIR (SL.after ops n) 0) .tnil))).evalM m rwPool ρ =
      ((SL.runM m ops (SL.vals n ρ)).getD i (SL.word 0), (SL.runM m ops (SL.vals n ρ)).getD 0 (SL.word 0), ()) := by
  rw [SL.compile_evalM]
  simp only [Exp.evalM, SL.varIR_runM]

private theorem rowKerIR_evalM (T : List (BitVec 64)) (z : Binary64) (r : BitVec 32) (ρ : Env Γ) :
    (rowKerIR true T).evalM m rwPool (.cons z (.cons z (.cons (t := .u32) r (.cons (t := .u32) r ρ)))) =
      ((rowKerM m (rowW T r r) z).1, (rowKerM m (rowW T r r) z).2, ()) := by
  simp only [rowKerIR, rwIR, ↓reduceIte, Exp.evalM, Env.get]
  exact ker_evalM (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) m rowOps 14 5 _

/-- The row's kernel, called. -/
theorem rowCall_evalM (pre : String) (T : List (BitVec 64)) (a : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (rowCall pre true T a r).evalM m rwPool ρ =
      ((dirPM m T (r.evalM m rwPool ρ) (a.evalM m rwPool ρ)).1, (dirPM m T (r.evalM m rwPool ρ) (a.evalM m rwPool ρ)).2, ()) := by
  show (rowBody true T).evalM m rwPool (.cons (r.evalM m rwPool ρ) (.cons (a.evalM m rwPool ρ) .nil)) = _
  unfold rowBody
  rw [note_evalM, let_evalM, let_evalM, let_evalM]
  exact rowKerIR_evalM m T _ _ _

theorem expTQIR_evalM (E : List (BitVec 64)) (x : Binary64) (ρ : Env Γ) :
    (expTQIR E).evalM m rwPool (.cons x ρ) = ((expTQ false E m x).1, (expTQ false E m x).2, ()) := by
  unfold expTQIR expTQ expSB expZ expK expS anyTF anyTrF expQF expIdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, Bool.false_eq_true, ↓reduceIte, d64]
  rfl

theorem expEndIR_evalM (E : List (BitVec 64)) (c p l x : Binary64) (ρ : Env Γ) :
    (expEndIR E).evalM m rwPool (.cons x (.cons l (.cons p (.cons c ρ)))) = expEndM E m c p l x := by
  unfold expEndIR
  rw [unpack_evalM, expTQIR_evalM]
  rfl

theorem rowAMIR_evalM (pre : String) (T : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (rowAMIR pre T).evalM m rwPool (.cons a ρ) =
      ((dirPM m T (ixY 47 0x8010#32 (ExecFloat.Binary.add (d64 w3) a m)) a).1,
        (dirPM m T (ixY 47 0x8010#32 (ExecFloat.Binary.add (d64 w3) a m)) a).2, ()) := by
  unfold rowAMIR
  rw [let_evalM, rowCall_evalM]; rfl

private theorem nearMIR_evalM (pre : String) (T : List (BitVec 64)) (n : ℕ) (a : Binary64) (ρ : Env Γ) :
    (nearMIR pre T n).evalM m rwPool (.cons a ρ) = ((nearPM m T n a).1, (nearPM m T n a).2, ()) := by
  unfold nearMIR nearPM
  by_cases h0 : n = 0
  · simp only [h0, ite_true]; exact rowAMIR_evalM m pre T a ρ
  by_cases h1 : n = 1
  · simp only [h1, one_ne_zero, ite_true, ite_false]
    rw [unpack_evalM, rowAMIR_evalM]; rfl
  · simp only [h0, h1, ite_false]
    rw [unpack_evalM, rowAMIR_evalM]; rfl

theorem farVMIR_evalM (pre : String) (T : List (BitVec 64)) (j : ℕ) (u ra A : Binary64) (ρ : Env Γ) :
    (farVMIR pre T j).evalM m rwPool (.cons u (.cons ra (.cons A ρ))) = ((farVM m T j A ra u).1, (farVM m T j A ra u).2, ()) := by
  have hr : ∀ ub : BitVec 64, (Exp.ite (.ult (v# 0) (.word wF1)) (.word (rowS j)) (.ite (.ult (v# 0) (.word wF3)) (.word (rowS (j + 1)))
      (.word (rowS (j + 2)))) : Exp (.u64 :: .f64 :: .f64 :: .f64 :: Γ) .u32).evalM m rwPool
        (.cons (t := .u64) ub (.cons u (.cons ra (.cons A ρ)))) =
      if ub.toNat < wF1.toNat then rowS j else if ub.toNat < wF3.toNat then rowS (j + 1) else rowS (j + 2) := fun ub =>
    ite_evalM m rfl rfl (ite_evalM m rfl rfl rfl)
  unfold farVMIR
  rw [let_evalM, let_evalM, hr, unpack_evalM, rowCall_evalM]
  rfl

private theorem mainMIR_evalM (pre : String) (T E : List (BitVec 64)) (n : ℕ) (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (mainMIR pre T E n).evalM m rwPool (.cons a (.cons (t := .u64) u ρ)) = mainM m T E n u a := by
  have hA : (argMIR pre T n).evalM m rwPool (.cons a (.cons (t := .u64) u ρ)) =
      if u.toNat < w31.toNat then (d64 (wS n), (nearPM m T n a).1, (nearPM m T n a).2, a, ())
      else (d64 wF, (farVM m T 115 a (ExecFloat.Binary.div (d64 wOne) a m) (ExecFloat.Binary.div (d64 wOne) a m)).1,
        (farVM m T 115 a (ExecFloat.Binary.div (d64 wOne) a m) (ExecFloat.Binary.div (d64 wOne) a m)).2, a, ()) := by
    unfold argMIR
    refine ite_evalM m rfl ?_ ?_
    · rw [note_evalM, unpack_evalM, nearMIR_evalM]; rfl
    · rw [note_evalM, let_evalM, unpack_evalM, let_evalM, let_evalM, let_evalM]
      erw [farVMIR_evalM]; rfl
  unfold mainMIR mainM
  show (expEndIR E).evalM m rwPool (Env.pushT ((argMIR pre T n).evalM m rwPool (.cons a (.cons (t := .u64) u ρ)))
    (Env.cons (t := .f64) a (Env.cons (t := .u64) u ρ))) = _
  rw [hA]
  split_ifs <;> exact expEndIR_evalM m E _ _ _ _ _

theorem topIR_evalM (u : Exp Γ .u64) (ρ : Env Γ) : (topIR u).evalM m rwPool ρ = topW (u.evalM m rwPool ρ) :=
  ite_evalM m rfl rfl rfl

end

/-- The selection between `a²/8` and the words of the other results, for `i2`. -/
private theorem sel2 (u : BitVec 64) (v : Binary64) :
    (if (u - wm480).toNat < (wT - wm480).toNat then v else ofW (if u.toNat < wT.toNat then (if u.toNat < wm540.toNat then 0#64 else wNaN) else topW u)) =
      ofW (if u.toNat < wT.toNat then (if u.toNat < wm540.toNat then 0#64 else if u.toNat < wm480.toNat then wNaN else bw v) else topW u) := by
  have h5 : wm540.toNat ≤ wm480.toNat := by decide
  have h4 : wm480.toNat ≤ wT.toNat := by decide
  by_cases h : (u - wm480).toNat < (wT - wm480).toNat
  · have h' := h
    rw [win h4] at h'
    rw [ite_eq_left h, ite_eq_left h'.2, ite_eq_right (by omega), ite_eq_right (by omega), ofW_bw]
  · rw [ite_eq_right h]
    rw [win h4] at h
    by_cases ht : u.toNat < wT.toNat
    · have h3 : u.toNat < wm480.toNat := by omega
      simp only [ite_eq_left ht, ite_eq_left h3]
    · simp only [ite_eq_right ht]

private theorem edgeMIR_evalM (m : Mode) (n : ℕ) (x : Binary64) :
    (edgeMIR n).evalM m rwPool (.cons (t := .u64) (bw x &&& 0x7fffffffffffffff#64) (.cons (t := .u64) (bw x) (.cons x .nil))) = edgeM m n x := by
  unfold edgeMIR edgeM ovFlag
  dsimp only
  rw [Exp.evalM]
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    exact congrArg ofW (ite_evalM m rfl rfl (topIR_evalM m _ _))
  by_cases h1 : n = 1
  · simp only [h1, one_ne_zero, ite_true, ite_false]
    rw [note_evalM, let_evalM, let_evalM]
    refine congrArg ofW (ite_evalM m rfl rfl ?_)
    exact congrArg (· ||| (bw x &&& wSgn)) (topIR_evalM m (v# 1) _)
  · simp only [h0, h1, ite_false]
    rw [note_evalM, let_evalM, let_evalM, let_evalM, let_evalM, let_evalM, let_evalM, let_evalM, let_evalM, let_evalM]
    generalize bw x &&& 0x7fffffffffffffff#64 = u
    refine Eq.trans (ite_evalM m (P := (u - wm480).toNat < (wT - wm480).toNat) rfl rfl
      (congrArg ofW (ite_evalM m (P := u.toNat < wT.toNat) rfl (ite_evalM m (P := u.toNat < wm540.toNat) rfl rfl rfl) (topIR_evalM m (v# 7) _)))) ?_
    exact sel2 u _

/-- **The program is its model.** -/
theorem anyI_runM (pre : String) (T E : List (BitVec 64)) (n : ℕ) (name : String) (m : Mode) (x : Binary64) :
    (anyI pre T E n name).runM m x = iM m T E n x := by
  unfold anyI iM Fn1D.runM
  dsimp only
  rw [let_evalM, let_evalM]
  refine ite_evalM m rfl ?_ (edgeMIR_evalM m n x)
  rw [let_evalM, let_evalM, mainMIR_evalM]
  split_ifs <;> rfl

end Mathri.Special.BesselIn.F64.AnyMode
