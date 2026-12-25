/-
The faithful binary64 `asec` as a MathriIR program on the `atan` core, `a = |x|`, `S = √(a² - 1)`
(`Mathri.Special.Acsc.F64.P0.Red`):

                          x > 0                   x < 0
    a = 1:                0                       π
    1 < a < 2^54, S < 1:  arctan S                π - arctan S
    1 < a < 2^54, S ≥ 1:  π/2 - arctan(1/S)       π/2 + arctan(1/S)
    2^54 ≤ a:             π/2                     π/2

No FMA.
-/
module

public import Mathri.Special.Acsc.F64.P0.Red
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Special.Asec.P0

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.Special.Acsc.P0 (rt rtIR rtIR_eval redK redKIR redKIR_eval)

/-- `asec x` for `a = |x| ≥ 1`. -/
def asecK (W : A64Words) (a x : Binary64) : Binary64 :=
  if a < d64 0x4350000000000000 then
    if d64 0x3ff0000000000000 < a then
      if d64 0 < x then
        if (rt a).1 < d64 0x3ff0000000000000 then a64Sum (redK W (rt a))
        else a64CombSub (d64 wPI2h) (d64 wPI2l) (redK W (rt a))
      else
        if (rt a).1 < d64 0x3ff0000000000000 then a64CombSub (d64 wPIh) (d64 wPIl) (redK W (rt a))
        else a64CombAdd (d64 wPI2h) (d64 wPI2l) (redK W (rt a))
    else if d64 0 < x then d64 0 else d64 wPIh
  else d64 wPI2h

/-- `asec`. -/
def asecF (W : A64Words) (x : Binary64) : Binary64 :=
  if d64 0x3fefffffffffffff < d64 (absW x).toNat then asecK W (d64 (absW x).toNat) x
  else d64 0x7ff8000000000000

/-- `asec`. -/
def asecIR (W : A64Words) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3fefffffffffffff) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 0x4350000000000000))
      (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 0))
        -- [sl, s, a, x], [L, H, sl, s, a, x]
        (.unpack (names := ["s", "sl"]) rtIR (.unpack (redKIR W)
          (.ite (.lt64 (.f64 0) (v# 5))
            (.ite (.lt64 (v# 3) (.f64 0x3ff0000000000000))
              (a64SumIR (a64PairIR (v# 1) (v# 0)))
              (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0))))
            (.ite (.lt64 (v# 3) (.f64 0x3ff0000000000000))
              (a64CombSubIR wPIh wPIl (a64PairIR (v# 1) (v# 0)))
              (a64CombAddIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))))))
        (.ite (.lt64 (.f64 0) (v# 1)) (.f64 0) (.f64 wPIh)))
      (.f64 wPI2h))
    (nan64 (v# 1)))

/-- The program on the data `W`. -/
def asecFn (W : A64Words) (name : String) : Fn1D := ⟨name, asecIR W⟩

theorem asecFn_run (W : A64Words) (name : String) (x : Binary64) :
    (asecFn W name).run x = asecF W x := by
  unfold Fn1D.run asecFn Exp.eval asecIR asecF asecK
  have c1 : ∀ (Γ : List Ty) (ch cl : Nat) (H L : Binary64) (ρ : Env Γ),
      (a64CombSubIR ch cl (a64PairIR (v# 1) (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons L (.cons H ρ)) =
          a64CombSub (d64 ch) (d64 cl) (H, L) := fun _ _ _ _ _ _ => a64CombSubIR_eval _ _ _ _ _ rfl
  have c3 : ∀ (Γ : List Ty) (ch cl : Nat) (H L : Binary64) (ρ : Env Γ),
      (a64CombAddIR ch cl (a64PairIR (v# 1) (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons L (.cons H ρ)) =
          a64CombAdd (d64 ch) (d64 cl) (H, L) := fun _ _ _ _ _ _ => a64CombAddIR_eval _ _ _ _ _ rfl
  have c2 : ∀ (Γ : List Ty) (H L : Binary64) (ρ : Env Γ),
      (a64SumIR (a64PairIR (v# 1) (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons L (.cons H ρ)) = a64Sum (H, L) :=
    fun _ _ _ _ => a64SumIR_eval _ _ _ rfl
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, rtIR_eval, Env.pushT, List.reverseAux, redKIR_eval,
    c1, c2, c3]
  rfl

end Mathri.Special.Asec.P0
