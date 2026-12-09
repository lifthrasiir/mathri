/-
The steps of the core `K2` of the binary64 `atan_cr`, `asin_cr` and `acos_cr` fast paths
(`Mathri.Atan.a64K2DIR`, `a64K2HIR`) compute their models.
-/
import Mathri.Atan.F64.CR.Fn
import Mathri.Atan.F64.FnEval

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem a64K2DIR_eval (qh ql t : Exp Γ .f64) (ρ : Env Γ) :
    (a64K2DIR qh ql t).evalP pool ρ =
      ((a64K2D (qh.evalP pool ρ) (ql.evalP pool ρ) (t.evalP pool ρ)).1,
        (a64K2D (qh.evalP pool ρ) (ql.evalP pool ρ) (t.evalP pool ρ)).2, ()) := by
  unfold a64K2DIR a64K2D; rfl

theorem a64K2HIR_eval (n ql dh dl : Exp Γ .f64) (ρ : Env Γ) :
    (a64K2HIR n ql dh dl).evalP pool ρ =
      ((a64K2H (n.evalP pool ρ) (ql.evalP pool ρ) (dh.evalP pool ρ) (dl.evalP pool ρ)).1,
        (a64K2H (n.evalP pool ρ) (ql.evalP pool ρ) (dh.evalP pool ρ) (dl.evalP pool ρ)).2, ()) := by
  unfold a64K2HIR a64K2H; rfl

theorem a64unpack_eval {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts)) (b : Exp (ts.reverseAux Γ) t)
    (ρ : Env Γ) : (Exp.unpack c b).evalP pool ρ = b.evalP pool (Env.pushT (c.evalP pool ρ) ρ) := rfl

end

end Mathri.Atan
