/-
The faithful binary64 `acsc` as a MathriIR program on the `atan` core, `a = |x|`, `S = √(a² - 1)`
(`Mathri.Special.Acsc.F64.P0.Red`):

    a = 1:                   π/2
    1 < a < 2^27, S < 1:     π/2 - arctan S
    1 < a < 2^27, S ≥ 1:     arctan(1/S)
    2^27 ≤ a:                1/a

and the sign of `x`. No FMA.
-/
module

public import Mathri.Special.Acsc.F64.P0.Red
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Special.Acsc.P0

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `acsc a` for `a ≥ 1`. -/
def acscK (W : A64Words) (a : Binary64) : Binary64 :=
  if a < d64 0x41a0000000000000 then
    if d64 0x3ff0000000000000 < a then
      if (rt a).1 < d64 0x3ff0000000000000 then a64CombSub (d64 wPI2h) (d64 wPI2l) (redK W (rt a))
      else a64Sum (redK W (rt a))
    else d64 wPI2h
  else d64 0x3ff0000000000000 / a

/-- `acsc`. -/
def acscF (W : A64Words) (x : Binary64) : Binary64 :=
  if d64 0x3fefffffffffffff < d64 (absW x).toNat then a64Sgn (acscK W (d64 (absW x).toNat)) x
  else d64 0x7ff8000000000000

/-- `acsc`. -/
def acscIR (W : A64Words) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3fefffffffffffff) (v# 0))
    (sgn64 (.ite (.lt64 (v# 0) (.f64 0x41a0000000000000))
        (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 0))
          -- [sl, s, a, x], [L, H, sl, s, a, x]
          (.unpack (names := ["s", "sl"]) rtIR (.unpack (redKIR W)
            (.ite (.lt64 (v# 3) (.f64 0x3ff0000000000000))
              (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
              (a64SumIR (a64PairIR (v# 1) (v# 0))))))
          (.f64 wPI2h))
        (.div64 (.f64 0x3ff0000000000000) (v# 0))) (v# 1))
    (nan64 (v# 1)))

/-- The program on the data `W`. -/
def acscFn (W : A64Words) (name : String) : Fn1D := ⟨name, acscIR W⟩

theorem acscFn_run (W : A64Words) (name : String) (x : Binary64) :
    (acscFn W name).run x = acscF W x := by
  unfold Fn1D.run acscFn Exp.eval acscIR sgn64 acscF acscK
  have c1 : ∀ (Γ : List Ty) (H L : Binary64) (ρ : Env Γ),
      (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons L (.cons H ρ)) =
          a64CombSub (d64 wPI2h) (d64 wPI2l) (H, L) := fun _ _ _ _ => a64CombSubIR_eval _ _ _ _ _ rfl
  have c2 : ∀ (Γ : List Ty) (H L : Binary64) (ρ : Env Γ),
      (a64SumIR (a64PairIR (v# 1) (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons L (.cons H ρ)) = a64Sum (H, L) :=
    fun _ _ _ _ => a64SumIR_eval _ _ _ rfl
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, rtIR_eval, Env.pushT, List.reverseAux, redKIR_eval,
    c1, c2]
  rfl

end Mathri.Special.Acsc.P0
