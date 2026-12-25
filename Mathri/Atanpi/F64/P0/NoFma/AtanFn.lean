/-
The core of the FMA-free binary64 `atanpi_p0`, as a Lean model and a MathriIR program, on `a = |x|`: the
reduction of the one with FMA (`Mathri.Atanpi.ap64U`) with one path,

    t the point of the table next to a, t = 254 (its last) from 255 on, t = 0 below the table
    z = (a - t)/(1 + a·t),  |z| < 1/127
    y = h + (l + z·(k + z²·Q(z²)))

where `k = RN(1/π)`, `h + l` the entry of `t`; below the table `k = 1/π - Kn` and `h + l = a·Kn`, `Kn` the 27
leading bits of `1/π`: `h` is the product with the 26 leading bits of `a`, exact. Every choice is a select.
-/
module

public import Mathri.Atanpi.F64.P0.ZFn
public import Mathri.Atanpi.F64.P0.NoFma.ArcFn
public import Mathri.Atanpi.F64.P0.NoFma.AsinPoly
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `z·(k + z²·Q(z²))`, `Q` of degree 2. -/
def atanNQ (z k : Binary64) : Binary64 :=
  z * (k + z * z * ((d64 F64.CR.ZData.wC3 + z * z * d64 F64.CR.ZData.wC5) +
    z * z * (z * z) * d64 F64.CR.ZData.wC7))

/-- The word of `t` from the table's start on. -/
def atanNW (a : Binary64) : BitVec 64 :=
  if (bits64 a).toNat < (0x406fe00000000000#64).toNat then a64TW a else 0x406fc00000000000#64

/-- The core. -/
def atanN (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < (0x3f70200000000000#64).toNat then
    hi26 a * d64 wIPn + ((a - hi26 a) * d64 wIPn + atanNQ (a / d64 wOne64) (d64 F64.P0.NoFma.AsinPoly.wD0))
  else
    let t := d64 (atanNW a).toNat
    let j := (atanNW a - BitVec.ofNat 64 wT02) >>> 46
    a64Tab Th j + (a64Tab Tl j + atanNQ ((a - t) / (a * t + d64 wOne64)) (d64 wIPh))

variable {Γ : List Ty}

/-- The program, on `[a, …]`. -/
def atanNIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a], [t, tw, a]
  .let_ "tw" (.note (.rem "t: the table point next to a, the last one from 255 on.") <| .ite (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64))
    (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    (.word 0x406fc00000000000#64))
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n0, j, t, tw, a], [d0, n0, …]
  (.let_ "n0" (.note (.rem "z = (a - t)/(1 + a*t), or a below the table.") (.sub64 (v# 3) (v# 1)))
  (.let_ "d0" (.add64 (.mul64 (v# 4) (v# 2)) (.f64 wOne64))
  -- [n, d0, n0, j, t, tw, a], [d, n, …]
  (.let_ "n" (.ite (.ult (.bits64 (v# 5)) (.word 0x3f70200000000000#64)) (v# 5) (v# 1))
  (.let_ "d" (.ite (.ult (.bits64 (v# 6)) (.word 0x3f70200000000000#64)) (.f64 wOne64) (v# 1))
  -- [z, d, n, d0, n0, j, t, tw, a], [w, z, …]
  (.let_ "z" (.div64 (v# 1) (v# 0))
  (.let_ "w" (.mul64 (v# 0) (v# 0))
  -- [ah, w, z, d, n, d0, n0, j, t, tw, a]
  (.let_ "ah" (.note (.rem "h + l: the table, or below it a times the leading 27 bits of 1/pi, exact in two parts.") <| .ofBits64 (.and (.bits64 (v# 9)) (.word 0xfffffffff8000000#64)))
  -- [h0, ah, …], [l0, h0, ah, …], [h1, l0, h0, ah, …], [l1, h1, l0, h0, ah, w, z, d, n, d0, n0, j, t, tw, a]
  (.let_ "h0" (.mul64 (v# 0) (.f64 wIPn))
  (.let_ "l0" (.mul64 (.sub64 (v# 11) (v# 1)) (.f64 wIPn))
  (.let_ "h1" (.ofBits64 (.table "" Th (v# 9)))
  (.let_ "l1" (.ofBits64 (.table "" Tl (v# 10)))
  -- [k, l1, …], [l, k, l1, …], [h, l, k, l1, h1, l0, h0, ah, w, z, d, n, d0, n0, j, t, tw, a]
  (.let_ "k" (.ite (.ult (.bits64 (v# 14)) (.word 0x3f70200000000000#64)) (.f64 F64.P0.NoFma.AsinPoly.wD0) (.f64 wIPh))
  (.let_ "l" (.ite (.ult (.bits64 (v# 15)) (.word 0x3f70200000000000#64)) (v# 3) (v# 1))
  (.let_ "h" (.ite (.ult (.bits64 (v# 16)) (.word 0x3f70200000000000#64)) (v# 5) (v# 3))
  (.add64 (v# 0) (.add64 (v# 1) (.mul64 (v# 9) (.add64 (v# 2) (.mul64 (v# 8)
    (.add64 (.add64 (.f64 F64.CR.ZData.wC3) (.mul64 (v# 8) (.f64 F64.CR.ZData.wC5)))
      (.mul64 (.mul64 (v# 8) (v# 8)) (.f64 F64.CR.ZData.wC7))))))))))))))))))))))))

theorem atanNIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (atanNIR Th Tl).evalP pool (.cons a ρ) = atanN Th Tl a := by
  unfold atanN atanNW atanNQ hi26 a64TW
  simp only [atanNIR, Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : (bits64 a).toNat < (0x3f70200000000000#64).toNat
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

end Mathri.Atanpi
