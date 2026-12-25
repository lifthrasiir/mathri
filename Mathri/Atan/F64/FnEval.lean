/-
The binary64 `atan`, `asin` and `acos` programs of `Mathri.Atan.F64.Fn` compute the
Lean models of `Mathri.Atan.F64.Kernel`.
-/
module

public import Mathri.Atan.F64.Fn

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

private theorem a64ProdIR_eval (a b : Exp Γ .f64) (ρ : Env Γ) :
    (a64ProdIR a b).evalP pool ρ =
      ((a64Prod (a.evalP pool ρ) (b.evalP pool ρ)).1, (a64Prod (a.evalP pool ρ) (b.evalP pool ρ)).2, ()) := by
  unfold a64ProdIR a64Prod; rfl

private theorem a64F2SIR_eval (a b : Exp Γ .f64) (ρ : Env Γ) :
    (a64F2SIR a b).evalP pool ρ =
      ((a64F2S (a.evalP pool ρ) (b.evalP pool ρ)).1, (a64F2S (a.evalP pool ρ) (b.evalP pool ρ)).2, ()) := by
  unfold a64F2SIR a64F2S; rfl

theorem a64DivSIR_eval (sh sl a : Exp Γ .f64) (ρ : Env Γ) :
    (a64DivSIR fm sh sl a).evalP pool ρ =
      ((a64DivS fm (sh.evalP pool ρ) (sl.evalP pool ρ) (a.evalP pool ρ)).1,
        (a64DivS fm (sh.evalP pool ρ) (sl.evalP pool ρ) (a.evalP pool ρ)).2, ()) := by
  unfold a64DivSIR a64DivS; cases fm <;> rfl

theorem a64DivAIR_eval (a sh sl : Exp Γ .f64) (ρ : Env Γ) :
    (a64DivAIR fm a sh sl).evalP pool ρ =
      ((a64DivA fm (a.evalP pool ρ) (sh.evalP pool ρ) (sl.evalP pool ρ)).1,
        (a64DivA fm (a.evalP pool ρ) (sh.evalP pool ρ) (sl.evalP pool ρ)).2, ()) := by
  unfold a64DivAIR a64DivA; cases fm <;> rfl

theorem a64SqrtIR_eval (wh wl : Exp Γ .f64) (ρ : Env Γ) :
    (a64SqrtIR fm wh wl).evalP pool ρ =
      ((a64Sqrt fm (wh.evalP pool ρ) (wl.evalP pool ρ)).1,
        (a64Sqrt fm (wh.evalP pool ρ) (wl.evalP pool ρ)).2, ()) := by
  unfold a64SqrtIR a64Sqrt; cases fm <;> rfl

theorem a64WLoIR_eval (a : Exp Γ .f64) (ρ : Env Γ) :
    (a64WLoIR fm a).evalP pool ρ = ((a64WLo fm (a.evalP pool ρ)).1, (a64WLo fm (a.evalP pool ρ)).2, ()) := by
  unfold a64WLoIR a64WLo; cases fm <;> rfl

theorem a64WHiIR_eval (a : Exp Γ .f64) (ρ : Env Γ) :
    (a64WHiIR fm a).evalP pool ρ = ((a64WHi fm (a.evalP pool ρ)).1, (a64WHi fm (a.evalP pool ρ)).2, ()) := by
  unfold a64WHiIR a64WHi; cases fm <;> rfl

theorem a64ite_T {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} (h : c.evalP pool ρ = true) :
    (Exp.ite c a b).evalP pool ρ = a.evalP pool ρ := by
  show (if c.evalP pool ρ = true then _ else _) = _
  rw [ite_eq_left h]

theorem a64ite_F {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} (h : c.evalP pool ρ = false) :
    (Exp.ite c a b).evalP pool ρ = b.evalP pool ρ := by
  show (if c.evalP pool ρ = true then _ else _) = _
  rw [ite_eq_right (by rw [h]; decide)]

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

/-- A note does not change the value. -/
theorem a64note_eval {t : Ty} (n : Note) (e : Exp Γ t) (ρ : Env Γ) :
    (Exp.note n e).evalP pool ρ = e.evalP pool ρ := rfl

theorem a64let_eval {s t : Ty} {n : String} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ n e b).evalP pool ρ = b.evalP pool (.cons (e.evalP pool ρ) ρ) := rfl

theorem a64unpack_eval {nms : List String} {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts))
    (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalP pool ρ = b.evalP pool (Env.pushT (c.evalP pool ρ) ρ) := rfl

theorem a64KerIR_eval (W : A64Words) (qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (a64KerIR W qh ql).evalP pool ρ =
      ((a64Ker W (qh.evalP pool ρ) (ql.evalP pool ρ)).1,
        (a64Ker W (qh.evalP pool ρ) (ql.evalP pool ρ)).2, ()) := by
  change (a64KerBody W).evalP pool (.cons (ql.evalP pool ρ) (.cons (qh.evalP pool ρ) .nil)) = _
  unfold a64KerBody a64Ker
  by_cases h : (bits64 (qh.evalP pool ρ)).toNat < wTay
  · iteT h; rw [ite_eq_left h]; rfl
  · iteF h; rw [ite_eq_right h]; rfl

theorem a64CombSubIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64CombSubIR ch cl k).evalP pool ρ = a64CombSub (d64 ch) (d64 cl) (H, L) := by
  change (Exp.let_ _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64CombAddIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64CombAddIR ch cl k).evalP pool ρ = a64CombAdd (d64 ch) (d64 cl) (H, L) := by
  change (Exp.let_ _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64SumIR_eval (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64SumIR k).evalP pool ρ = a64Sum (H, L) := by
  change (Exp.add64 _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

/-- The reduction below `1/√2`: `a64DivA` on `√(1 - a²)` from `a64WLo`. -/
theorem a64RedIR_lo (a : Binary64) (ρ : Env Γ) (h : (bits64 a).toNat < wISq2) :
    (a64RedIR fm (Γ := Γ)).evalP pool (.cons a ρ) =
      ((a64DivA fm a (a64Sqrt fm (a64WLo fm a).1 (a64WLo fm a).2).1 (a64Sqrt fm (a64WLo fm a).1 (a64WLo fm a).2).2).1,
        (a64DivA fm a (a64Sqrt fm (a64WLo fm a).1 (a64WLo fm a).2).1 (a64Sqrt fm (a64WLo fm a).1 (a64WLo fm a).2).2).2,
        ()) := by
  unfold a64RedIR
  have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word (BitVec.ofNat 64 wISq2))).evalP pool (Env.cons a ρ) = true := decide_eq_true h
  rw [a64note_eval, a64let_eval, hc,
    a64unpack_eval, a64WLoIR_eval (fm := fm), a64unpack_eval, a64WHiIR_eval (fm := fm), a64unpack_eval, a64SqrtIR_eval (fm := fm)]
  cases fm <;> rfl

/-- The reduction above `1/√2`: `a64DivS` on `√(1 - a²)` from `a64WHi`. -/
theorem a64RedIR_hi (a : Binary64) (ρ : Env Γ) (h : ¬(bits64 a).toNat < wISq2) :
    (a64RedIR fm (Γ := Γ)).evalP pool (.cons a ρ) =
      ((a64DivS fm (a64Sqrt fm (a64WHi fm a).1 (a64WHi fm a).2).1 (a64Sqrt fm (a64WHi fm a).1 (a64WHi fm a).2).2 a).1,
        (a64DivS fm (a64Sqrt fm (a64WHi fm a).1 (a64WHi fm a).2).1 (a64Sqrt fm (a64WHi fm a).1 (a64WHi fm a).2).2 a).2,
        ()) := by
  unfold a64RedIR
  have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word (BitVec.ofNat 64 wISq2))).evalP pool (Env.cons a ρ) = false := decide_eq_false h
  rw [a64note_eval, a64let_eval, hc,
    a64unpack_eval, a64WLoIR_eval (fm := fm), a64unpack_eval, a64WHiIR_eval (fm := fm), a64unpack_eval, a64SqrtIR_eval (fm := fm)]
  cases fm <;> rfl

end

end Mathri.Atan
