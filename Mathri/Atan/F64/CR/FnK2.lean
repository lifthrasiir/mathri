/-
The core `K2` of the binary64 `atan_cr`, `asin_cr` and `acos_cr` fast paths, as MathriIR
(`Mathri.Atan.a64K2IR`), computes its model.
-/
module

public import Mathri.Atan.F64.CR.FnK2D
import Mathri.Atan.F64.FnEval

@[expose] public section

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

theorem a64K2IR_eval (W : A64CRWords) (qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (a64K2IR W qh ql).evalP pool ρ =
      ((a64K2 W (qh.evalP pool ρ) (ql.evalP pool ρ)).1,
        (a64K2 W (qh.evalP pool ρ) (ql.evalP pool ρ)).2, ()) := by
  change (a64K2Body W).evalP pool (.cons (ql.evalP pool ρ) (.cons (qh.evalP pool ρ) .nil)) = _
  unfold a64K2Body a64K2
  by_cases h : (bits64 (qh.evalP pool ρ)).toNat < wTay2
  · iteT h; rw [ite_eq_left h]; rfl
  · iteF h; rw [ite_eq_right h]
    rw [a64note_eval, a64let_eval, a64let_eval, a64let_eval, a64note_eval, a64unpack_eval, a64K2DIR_eval, a64unpack_eval,
      a64K2HIR_eval]
    rfl

end

end Mathri.Atan
