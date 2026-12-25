/-
The binary32 `agm` as a MathriIR program in binary64: nine steps of `Mathri.Special.Agm.itV` (with `√(ab)`,
which cannot leave binary64 there) and a tenth arithmetic mean, clamped to the larger argument and
rounded once.
-/
module

public import Mathri.Special.Agm.Loop
public import Mathri.Special.Agm.Shell

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel: positive finite arguments, in binary64. -/
def ker32 (x y : Binary64) : Binary64 := clampV (itV false 9 x y) x y

/-- `agmf`. -/
def agmfF (x y : Binary32) : Binary32 := rndF (shellV ker32 (extF x) (extF y))

/-- `agmf`. -/
def agmfIR : Exp [.f32, .f32] .f32 :=
  -- [y, x] in binary64
  .let_ "y" (.ext (v# 1)) (.let_ "" (.ext (v# 1))
    (.rnd (shellIR (clampIR (itIR false 9) (v# 2) (v# 1)))))

/-- The program. -/
def agmfFn (name : String) : Fn2 := ⟨name, agmfIR⟩

theorem agmfFn_run (name : String) (x y : Binary32) : (agmfFn name).run x y = agmfF x y := by
  refine congrArg rndF (shellIR_eval _ _ (extF x) (extF y) _ ker32 ?_)
  rw [clampIR_eval (a := extF x) (b := extF y) _ _ _ _ _ rfl rfl, itIR_eval]
  rfl

end Mathri.Special.Agm
