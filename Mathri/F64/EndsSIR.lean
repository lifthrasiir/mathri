/-
The ends of a binary64 interval version around a finite `c` of either sign (`Mathri.F64.endsSF`)
as a MathriIR program, from `[e, c, …]`.
-/
module

public import Mathri.IR
public import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- The ends from `[e, c, …]` (`endsSF`). -/
def endsSIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- wc: [wc, e, c]
  .note (.rem "Ends [lo, hi] around c from the sign word e of h - c (h: the exact value): c and") <|
  .note (.rem "its neighbour toward h, both c if h = c.") <|
  .let_ "wc" (.bits64 (v# 1))
  -- nz: [nz, wc, e, c]
  (.let_ "nz" (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word 0x7fffffffffffffff#64)) 63)
  -- dn: [dn, nz, wc, e, c]
  (.let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 2) 63)) 1)
  -- m: [m, dn, nz, wc, e, c]
  (.let_ "m" (.isub (.word 0#64) (.shr (v# 2) 63))
    (.tcons (.ofBits64 (.isub (v# 3) (.isub (.xor (v# 1) (v# 0)) (v# 0))))
      (.tcons (.ofBits64 (.iadd (v# 3) (.isub (.xor (.isub (v# 2) (v# 1)) (v# 0)) (v# 0)))) .tnil)))))

theorem endsSIR_eval {Γ : List Ty} (c : Binary64) (e : BitVec 64) (ρ : Env Γ) :
    endsSIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons e (.cons c ρ)) =
      ((endsSF c e).1, (endsSF c e).2, ()) := by
  simp only [endsSIR, endsSF, Exp.evalP, Env.get]

end Mathri.F64
