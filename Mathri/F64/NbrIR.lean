/-
The neighbour test (`Mathri.F64.Nbr`) as MathriIR: `nbrTQIR` returns the ends of `t + t·q` when
they pass it, and a slow path's otherwise.
-/
module

public import Mathri.F64.Nbr
public import Mathri.IR

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- The ends `p` when they pass the neighbour test, `z` otherwise. -/
def nbrSel (p z : Binary64 × Binary64) : Binary64 × Binary64 := if nbrOK p.1 p.2 then p else z

theorem nbrSel_enclX {p z : Binary64 × Binary64} {Y : ℝ} (hp : nbrOK p.1 p.2 → EnclX p.1 p.2 Y)
    (hz : EnclX z.1 z.2 Y) : EnclX (nbrSel p z).1 (nbrSel p z).2 Y := by
  unfold nbrSel
  split_ifs with h
  · exact hp h
  · exact hz

/-- `w` from the word of `a`. -/
def nbrHalfIR {Γ : List Ty} (K : BitVec 64) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.isub (.and (.bits64 a) (.word 0x7ff0000000000000#64)) (.word K))

/-- The test on `hi` (variable 0) and `lo` (variable 1), which it returns, or `slow`. -/
def nbrEndIR {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.eq (.or (.isub (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64))
      (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow

/-- The ends of `t + t·q`, `slow` in the context `[hi, lo, w, …]`. -/
def nbrTQIR {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- w: [w, …]
  .let_ (nbrHalfIR K (.var t))
  -- lo: [lo, w, …]
  (.let_ (.add64 (.var t.succ) (.fma64 (.var t.succ) (.var q.succ) (.neg64 (v# 0))))
  -- hi: [hi, lo, w, …]
  (.let_ (.add64 (.var t.succ.succ) (.fma64 (.var t.succ.succ) (.var q.succ.succ) (v# 1)))
    (nbrEndIR slow)))

theorem nbrTQIR_eval {Γ : List Ty} (K : BitVec 64) (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrTQIR K t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSel (nbrTQ K (ρ.get t) (ρ.get q)) z).1, (nbrSel (nbrTQ K (ρ.get t) (ρ.get q)) z).2, ()) := by
  simp only [nbrTQIR, nbrHalfIR, nbrEndIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSel nbrTQ nbrOK nbrHalf
  dsimp only
  split_ifs <;> rfl

end Mathri.F64
