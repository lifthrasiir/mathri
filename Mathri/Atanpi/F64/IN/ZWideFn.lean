/-
The kernel of the binary64 `atanpi_in` with FMA beyond the table of `atanpi_cr`'s first stage
(`Mathri.Atanpi.ap64KZ`): from `a = 255` on the same steps with `t = ∞`, that is with `(a - t)/(1 + a·t) = -1/a`
over `1/2` (`ap64KY`), chosen by selects, since in SPMD code a call of the slow path runs once per lane.
-/
module

public import Mathri.Atanpi.F64.CR.ZFn
public import Mathri.Atanpi.F64.P0.ZFn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The steps of `ap64KZ` after the reduction: `h + l ≈ arctan(t)/π`, `(a - t)/(1 + a·t) = n/(dh + dl)`. -/
def ap64KK (h l n dh dl : Binary64) : Binary64 × Binary64 :=
  let zh := n / dh
  let S := zh * zh
  let P := ap64ZP S
  let res := ExecFloat.Binary.fma (-zh) dl (ExecFloat.Binary.fma (-zh) dh n)
  let ph := zh * d64 wIPh
  let pl := ExecFloat.Binary.fma zh (d64 wIPh) (-ph)
  let s := a64F2S h ph
  let low := ExecFloat.Binary.fma zh (d64 wIPl) l + pl
  (s.1, ExecFloat.Binary.fma (zh * S) P
    (ExecFloat.Binary.fma (d64 wOne64 / dh * d64 wIPh) res low) + s.2)

/-- The kernel from the table's start on. -/
def ap64KY (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a).toNat < 0x406fe00000000000 then ap64KZ Th Tl a
  else ap64KK (d64 wHalf64) (d64 wZero64) (d64 wMOneW) a (d64 wZero64)

variable {Γ : List Ty}

/-- The program of `ap64KY`, on `[a]`. -/
def ap64KYIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [tw, a, …]
  .let_ "tw" (.note (.rem "a < 255: t near a, z = (a - t)/(1 + a*t); from 255 on z = -1/a and 1/2 for the table.")
      (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n0, j, t, tw, a, …]
  (.let_ "n0" (.sub64 (v# 3) (v# 1))
  -- [dh0, n0, j, t, tw, a, …]
  (.let_ "dh0" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [dl0, dh0, n0, j, t, tw, a, …]
  (.let_ "dl0" (.fma64 (v# 5) (v# 3) (.sub64 (.f64 wOne64) (v# 0)))
  -- [l0, h0, dl0, dh0, n0, j, t, tw, a, …]
  (.let_ "h0" (.ofBits64 (.table "" Th (v# 3)))
  (.let_ "l0" (.ofBits64 (.table "" Tl (v# 4)))
  -- [dl, l0, h0, dl0, dh0, n0, j, t, tw, a, …] and so on
  (.let_ "dl" (.ite (.ult (.bits64 (v# 8)) (.word 0x406fe00000000000#64)) (v# 2) (.f64 wZero64))
  (.let_ "dh" (.ite (.ult (.bits64 (v# 9)) (.word 0x406fe00000000000#64)) (v# 4) (v# 9))
  (.let_ "n" (.ite (.ult (.bits64 (v# 10)) (.word 0x406fe00000000000#64)) (v# 6) (.f64 wMOneW))
  (.let_ "l" (.ite (.ult (.bits64 (v# 11)) (.word 0x406fe00000000000#64)) (v# 3) (.f64 wZero64))
  (.let_ "h" (.ite (.ult (.bits64 (v# 12)) (.word 0x406fe00000000000#64)) (v# 5) (.f64 wHalf64))
  -- [h, l, n, dh, dl, …]
  -- [zh, h, l, n, dh, dl, …]
  (.let_ "zh" (.div64 (v# 2) (v# 3))
  -- [S, zh, h, l, n, dh, dl, …]
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  -- [P, S, zh, h, l, n, dh, dl, …]
  (.let_ "P" ap64ZPIR
  -- [res, P, S, zh, h, l, n, dh, dl, …]
  (.let_ "res" (.fma64 (.neg64 (v# 2)) (v# 7) (.fma64 (.neg64 (v# 2)) (v# 6) (v# 5)))
  -- [ph, res, P, S, zh, h, l, n, dh, dl, …]
  (.let_ "ph" (.mul64 (v# 3) (.f64 wIPh))
  -- [pl, ph, res, P, S, zh, h, l, n, dh, dl, …]
  (.let_ "pl" (.fma64 (v# 4) (.f64 wIPh) (.neg64 (v# 0)))
  -- [e, s, pl, ph, res, P, S, zh, h, l, n, dh, dl, …]
  (.unpack (names := ["s", "e"]) (a64F2SIR (v# 6) (v# 1))
  -- [low, e, s, pl, ph, res, P, S, zh, h, l, n, dh, dl, …]
  (.let_ "low" (.add64 (.fma64 (v# 7) (.f64 wIPl) (v# 9)) (v# 2))
  (.tcons (v# 2) (.tcons (.add64
    (.fma64 (.mul64 (v# 8) (v# 7)) (v# 6)
      (.fma64 (.mul64 (.div64 (.f64 wOne64) (v# 12)) (.f64 wIPh)) (v# 5) (v# 0)))
    (v# 1)) .tnil))))))))))))))))))))))

theorem ap64KYIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (ap64KYIR Th Tl).evalP pool (.cons a ρ) = ((ap64KY Th Tl a).1, (ap64KY Th Tl a).2, ()) := by
  unfold ap64KY
  by_cases h : (bits64 a).toNat < 0x406fe00000000000
  · rw [ite_eq_left h]
    have hd : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = true := decide_eq_true h
    unfold ap64KYIR
    simp only [Exp.evalP, Env.get, hd]
    rfl
  · rw [ite_eq_right h]
    have hd : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = false := decide_eq_false h
    unfold ap64KYIR
    simp only [Exp.evalP, Env.get, hd]
    rfl

end Mathri.Atanpi
