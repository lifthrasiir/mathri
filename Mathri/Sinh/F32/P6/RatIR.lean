/-
The rational kernel `Mathri.Sinh.ratF` as a MathriIR expression on `a` (variable 0).
-/
module

public import Mathri.Sinh.F32.Rat
public import Mathri.Sin.F32.OddPolyIR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Kernel FloatLib.Floats

/-- `s = a·a`, then `(a·P(s))/Q(s)`, `P` and `Q` by Horner's rule from `1`. -/
def ratIR {Γ : List Ty} (ps qs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  -- s: [a]
  .note (.rem "tanh a ~ a*P(s)/Q(s) with s = a*a.") <| .let_ "s" (.mul (v# 0) (v# 0))
  -- [s, a]
  (.div (.mul (v# 1) (hornerIR 0x3f800000 ps)) (hornerIR 0x3f800000 qs))

theorem ratIR_eval {Γ : List Ty} (ps qs : List Nat) (a : Binary32) (ρ : Env Γ) :
    (ratIR ps qs).eval (.cons a ρ) =
      ratF (ExecFloat.Binary.ofNatBits 0x3f800000) (ps.map ExecFloat.Binary.ofNatBits)
        (qs.map ExecFloat.Binary.ofNatBits) a := by
  unfold Exp.eval
  simp only [ratIR, Exp.evalP, Env.get]
  rw [hornerIR_eval, hornerIR_eval]
  rfl

end Mathri.Sinh
