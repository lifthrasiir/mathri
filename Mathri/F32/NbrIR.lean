/-
The binary32 neighbour test (`Mathri.F32.Nbr`) as MathriIR: `nbrF32IR` returns the ends of the
binary64 kernel value `y` when they pass it, and a slow path's otherwise. In round-to-nearest only:
another program takes the other modes (`Mathri.F32.dualInFn`).
-/
module

public import Mathri.F32.Nbr
public import Mathri.F64.NbrIR
public import Mathri.IR

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats
open Mathri.F64 (nbrHalfIR nbrHalf rndF)

/-- The ends `p` when they pass the neighbour test, `z` otherwise. -/
def nbrSel32 (p z : Binary32 × Binary32) : Binary32 × Binary32 := if nbrOK32 p.1 p.2 then p else z

theorem nbrSel32_enclX {p z : Binary32 × Binary32} {Y : ℝ} (hp : nbrOK32 p.1 p.2 → EnclX p.1 p.2 Y)
    (hz : EnclX z.1 z.2 Y) : EnclX (nbrSel32 p z).1 (nbrSel32 p z).2 Y := by
  unfold nbrSel32
  split_ifs with h
  · exact hp h
  · exact hz

/-- The ends of `y`, `slow` in the context `[hi, lo, w, …]`. -/
def nbrF32IR {Γ : List Ty} (K : BitVec 64) (y : Var Γ .f64)
    (slow : Exp (.f32 :: .f32 :: .f64 :: Γ) (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "w" (nbrHalfIR K (.var y))
  (.let_ "lo" (.rnd (.sub64 (.var y.succ) (v# 0)))
  (.let_ "hi" (.rnd (.add64 (.var y.succ.succ) (v# 1)))
  (.ite (.eq (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
      (.word 0xfffffffd#32))
      (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23)) (.word 0#32))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow)))

theorem nbrF32IR_eval {Γ : List Ty} (K : BitVec 64) (y : Var Γ .f64)
    {slow : Exp (.f32 :: .f32 :: .f64 :: Γ) (.tup [.f32, .f32])} (ρ : Env Γ)
    {z : Binary32 × Binary32}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrF32IR K y slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSel32 (nbrF32 K (ρ.get y)) z).1, (nbrSel32 (nbrF32 K (ρ.get y)) z).2, ()) := by
  simp only [nbrF32IR, nbrHalfIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSel32 nbrF32 nbrOK32 nbrHalf rndF
  dsimp only
  split_ifs <;> rfl

end Mathri.F32
