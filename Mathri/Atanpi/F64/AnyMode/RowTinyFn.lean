/-
**`asinpi x` for `|x| < 2^-32` in the directed modes**, for `mathri_asinpi_cr` with FMA
(`Mathri.Atanpi.F64.AnyMode.asnRowFn`): the blocks of `Mathri.Atanpi.F64.CR.AsinTinyFn` in the caller's mode `m`,
NaN where they do not decide.

* `2^-1009 ≤ |x|`: the roundings `y` and `z` of a lower and an upper bound of `x/π`, `2^-64·|x|` away, where they
  are equal: rounding is monotone in every mode;
* `|x| < 2^-1021`: with `X = 2^600·x` and `B = ±2^-422` of the sign of `x`, whose last place is
  `2^600·2^-1074`, one rounding of `B + X/π` in the mode rounds `x/π` at the last place of the result. `y` and `z`
  do it for the two binary64 neighbours of `1/π`. The sign of `B` keeps the sense of the mode.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.Word
public import Mathri.IR.Mode
public import Mathri.Atan.F64.Fn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.RowTiny

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- `RN(1/π)`, the binary64 below it, and `1/π - RN(1/π) ∓ 2^-64`. -/
def wC : ℕ := 0x3fd45f306dc9c883
def wC0 : ℕ := 0x3fd45f306dc9c882
def wLo : ℕ := 0xbc76c01ec5417056
def wHi : ℕ := 0xbc76a01ec5417056

/-- `2^600`, and `2^-422`. -/
def wS : ℕ := 0x6570000000000000
def wB : BitVec 64 := 0x2590000000000000#64

/-- `x/π` between two bounds. -/
noncomputable def lin (m : Mode) (w : ℕ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (d64 wC) x (ExecFloat.Binary.mul x (d64 w) m) m

/-- `B + c·X`. -/
noncomputable def sub (m : Mode) (c : ℕ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (d64 c) (ExecFloat.Binary.mul x (d64 wS) m)
    (.ofNatBits (wB ||| (bits64 x &&& wSgn64)).toNat) m

noncomputable def tiny (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x - 0x00e0000000000000#64).toNat < 0x3d10000000000000 then
    if bits64 (lin m wLo x) = bits64 (lin m wHi x) then lin m wLo x else d64 0x7ff8000000000000
  else if (absW x).toNat < 0x0020000000000000 then
    if bits64 (sub m wC0 x) = bits64 (sub m wC x) then .ofNatBits (bits64 (sub m wC0 x) - wB).toNat
    else d64 0x7ff8000000000000
  else d64 0x7ff8000000000000

/-- The program, on `[x]`. -/
def tinyIR : Exp [.f64] .f64 :=
  .ite (.note (.rem "x/pi lies between y and z, and is right if these round alike; else NaN (undecided).") <|
      .expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x00e0000000000000#64))
        (.word 0x3d10000000000000#64)) true)
    (.let_ "y" (.fma64 (.f64 wC) (v# 0) (.mul64 (v# 0) (.f64 wLo)))
    (.let_ "z" (.fma64 (.f64 wC) (v# 1) (.mul64 (v# 1) (.f64 wHi)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))
  (.ite (.note (.rem "|x| < 2^-1021: the result is a multiple of 2^-1074, the last place of B = +-2^-422") <|
      .note (.rem "after a scaling by 2^600. y and z round B + X/pi for the two neighbours of 1/pi.") <|
      .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0020000000000000#64))
    -- [X, x], [B, X, x], [y, B, X, x], [z, y, B, X, x]
    (.let_ "X" (.mul64 (v# 0) (.f64 wS))
    (.let_ "B" (.ofBits64 (.or (.word wB) (.and (.bits64 (v# 1)) (.word wSgn64))))
    (.let_ "y" (.fma64 (.f64 wC0) (v# 1) (v# 0))
    (.let_ "z" (.fma64 (.f64 wC) (v# 2) (v# 1))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      -- the result is subnormal or 0, and no operation has underflowed: `x/π` does
      (.flag .underflow (.mul64 (v# 4) (.f64 wC0)) (.ofBits64 (.isub (.bits64 (v# 1)) (.word wB))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))
    (.ofBits64 (.word 0x7ff8000000000000#64)))

theorem tinyIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    tinyIR.evalM m pool (.cons x .nil) = tiny m x := by
  simp only [tinyIR, Exp.evalM, Env.get, tiny, decide_eq_true_eq]
  rfl

end Mathri.Atanpi.F64.AnyMode.RowTiny
