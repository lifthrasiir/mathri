/-
The faithful kernel of the binary64 `sin` and `cos` for the shell of `Mathri.Sin.F64.Short`, as a Lean model
and as MathriIR. `Mathri.Sin.F64.P0.Short` proves it.
-/
module

public import Mathri.Sin.F64.ShortHigh
public import Mathri.Sin.F64.ShortRow

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 20000

/-- `(r, sn, z, q)`. -/
def sh0P (kf rh : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let r := (shRH kf rh).1
  let z := r * r
  (r, ExecFloat.Binary.fma (r * z) (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wsS5)
      (ExecFloat.Binary.ofNatBits wsS3)) (shRH kf rh).2, z,
    ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC6)
      (ExecFloat.Binary.ofNatBits wqC4)) (ExecFloat.Binary.ofNatBits wNH))

/-- One row. -/
def sh0Row (s sl c cl r sn z q : Binary64) : Binary64 :=
  s + ExecFloat.Binary.fma c r (ExecFloat.Binary.fma c sn
    (ExecFloat.Binary.fma (s * z) q (ExecFloat.Binary.fma cl r sl)))

/-- The kernel. -/
def sh0Ker (ws : List (BitVec 64)) (i : BitVec 32) (kf rh : Binary64) : Binary64 :=
  sh0Row (shWord ws i 0#32) (shWord ws i 1#32) (shWord ws i 2#32) (shWord ws i 3#32) (sh0P kf rh).1
    (sh0P kf rh).2.1 (sh0P kf rh).2.2.1 (sh0P kf rh).2.2.2

def sh0KerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Row i mod 256: s + sl ~ sin a and c + cl ~ cos a, a = i*pi/128.") <|
  .let_ "j" (.shl (v# 2) 2)
  (.let_ "s" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "c" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- p2: [p2, cl, c, sl, s, j, rh, kf, i]
  (.note (.rem "r = RN(rh - kf*P2), kf*P2 exact; sn holds its rounding error, kf*P3 and sin r - r.") <|
   .let_ "p2" (.mul64 (v# 6) (.f64 wP2H))
  -- r: [r, p2, cl, c, sl, s, j, rh, kf, i]
  (.let_ "r" (.sub64 (v# 6) (v# 0))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- sn: [sn, z, r, p2, cl, c, sl, s, j, rh, kf, i]
  (.let_ "sn" (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.f64 wsS5) (.f64 wsS3))
    (.fma64 (v# 9) (.f64 wNP3H) (.sub64 (.sub64 (v# 8) (v# 1)) (v# 2))))
  -- q: [q, sn, z, r, p2, cl, c, sl, s, …]
  (.note (.rem "q ~ (cos r - 1)/r^2; the result is s + (c*r + small terms), two roundings at its size.") <|
   .let_ "q" (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wqC6) (.f64 wqC4)) (.f64 wNH))
    (.add64 (v# 8) (.fma64 (v# 6) (v# 3) (.fma64 (v# 6) (v# 1) (.fma64 (.mul64 (v# 8) (v# 2)) (v# 0)
      (.fma64 (v# 5) (v# 3) (v# 7)))))))))))))))

theorem sh0KerIR_eval (ws : List (BitVec 64)) : D1KerIR (sh0KerIR ws) (sh0Ker ws) := by
  intro Γ i kf rh ρ
  simp only [sh0KerIR, Exp.evalP, Env.get, sh0Ker, sh0P, sh0Row, shWord, shRH, BitVec.add_zero]

end Mathri.Sin
