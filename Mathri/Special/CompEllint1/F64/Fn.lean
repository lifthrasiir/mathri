/-
The binary64 `comp_ellint_1` as a MathriIR program, for `|x| < 1`:

    K(x) = (π/2)/agm(1, √((1 - x)(1 + x)))

with seven steps of `Mathri.Special.Agm.itV` and a last arithmetic mean, and one division. No FMA.
-/
module

public import Mathri.Special.Agm.Loop

@[expose] public section

namespace Mathri.Special.CompEllint1

open Mathri.IR Mathri.F64 Mathri.Special.Agm FloatLib.Floats

/-- The complementary modulus `√((1 - x)(1 + x))`. -/
def compV (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x))

/-- `K(x)` for `|x| < 1`. -/
def kV (x : Binary64) : Binary64 :=
  d64 0x3ff921fb54442d18 / itV false 7 (d64 0x3ff0000000000000) (compV x)

/-- `comp_ellint_1`. -/
def kF (x : Binary64) : Binary64 :=
  if d64 (absW x).toNat < d64 0x3ff0000000000000 then kV x
  else if d64 (absW x).toNat < d64 0x3ff0000000000001 then d64 0x7ff0000000000000
  else d64 0x7ff8000000000000

/-- `compV` of the variable `x`. -/
def compIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .sqrt64 (.mul64 (.sub64 (.f64 0x3ff0000000000000) x) (.add64 (.f64 0x3ff0000000000000) x))

/-- `kV` on `[x, …]`. -/
def kIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .div64 (.f64 0x3ff921fb54442d18)
    (.let_ "" (.f64 0x3ff0000000000000) (.let_ "" (compIR (v# 1)) (itIR false 7)))

theorem kIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    kIR.evalP pool (.cons x ρ) = kV x := by
  unfold kIR kV compIR compV
  simp only [Exp.evalP, Env.get, itIR_eval]

/-- `comp_ellint_1`. -/
def kFnIR : Exp [.f64] .f64 :=
  .ite (.lt64 (abs64 (v# 0)) (.f64 0x3ff0000000000000)) kIR
    (.ite (.lt64 (abs64 (v# 0)) (.f64 0x3ff0000000000001))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))) (nan64 (v# 0)))

/-- The program. -/
def kFn (name : String) : Fn1D := ⟨name, kFnIR⟩

theorem kFn_run (name : String) (x : Binary64) : (kFn name).run x = kF x := by
  unfold Fn1D.run kFn Exp.eval kFnIR abs64 kF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, kIR_eval]
  rfl

end Mathri.Special.CompEllint1
