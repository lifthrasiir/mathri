/-
The tiny inputs of the correctly rounded binary64 `asinpi` with FMA (`Mathri.Atanpi.asinpiTiny`), in front of the
slow path and inline, so that it takes about 2% of the inputs below `2^-26`, not every one below `2^-950`:

* `2^-1010 ≤ |x| < 2^-32`: `x/π` by the rounding test of `Mathri.F64.linTinyIR`, with bounds `2^-64` away;
* `|x| < 2^-1021`, where the result is a multiple of `2^-1074`: with `X = 2^600·|x|` and `B = 2^-422`, whose
  unit in the last place is `2^600·2^-1074`, one rounding of `B + X/π` rounds `x/π` at the right place. `y` and `z`
  do it for the two binary64 neighbours of `1/π`; if they agree, the result's word is `y`'s minus `B`'s.
-/
module

public import Mathri.F64.QuickLin
public import Mathri.Atan.F64.CR.RowFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(1/π)`, and `1/π - RN(1/π) ∓ 2^-64`; `2^-1010` and `2^-32`. -/
def asinpiTinyQ : LinQ :=
  { ch := 0x3fd45f306dc9c883, lo := 0xbc76c01ec5417056, hi := 0xbc76a01ec5417056,
    hP := 0, uP := 0, hN := 0, uN := 0,
    L := 0x00d0000000000000, S := 0x3df0000000000000, B := 0x7ff0000000000000 }

/-- `x/π` for `|x| < 2^-1021`, in front of `b`. -/
def asinpiSubIR {Γ : List Ty} (x : Var Γ .f64) (b : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.note (.rem "|x| < 2^-1021: the result is a multiple of 2^-1074, the last place of B = 2^-422 after") <|
      .note (.rem "a scaling by 2^600. y and z round B + X/pi for the two neighbours of 1/pi.") <|
      .ult (.and (.bits64 (.var x)) (.word 0x7fffffffffffffff#64)) (.word 0x0020000000000000#64))
    (.let_ "X" (.mul64 (.ofBits64 (.and (.bits64 (.var x)) (.word 0x7fffffffffffffff#64))) (.f64 0x6570000000000000))
    (.let_ "y" (.fma64 (.f64 0x3fd45f306dc9c882) (v# 0) (.f64 0x2590000000000000))
    (.let_ "z" (.fma64 (.f64 0x3fd45f306dc9c883) (v# 1) (.f64 0x2590000000000000))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      -- the result is subnormal or 0, and no operation has underflowed: `x/π` does, but for `±0`
      (.flag .underflow (.mul64 (.var x.succ.succ.succ) (.f64 0x3fd45f306dc9c882))
        (a64SgnIR (.ofBits64 (.isub (.bits64 (v# 1)) (.word 0x2590000000000000#64)))
          (.bits64 (.var x.succ.succ.succ))))
      (b.rename fun v => .succ (.succ (.succ v)))))))
    b

/-- Both blocks in front of `b`. -/
def asinpiTinyIR {Γ : List Ty} (x : Var Γ .f64) (b : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "A tiny x: x/pi lies between y and z, and is right if these round alike.") <|
  .ite (.expect (linTinyE asinpiTinyQ x) true)
    (.let_ "y" (.fma64 (.f64 asinpiTinyQ.ch) (.var x) (.mul64 (.var x) (.f64 asinpiTinyQ.lo)))
    (.let_ "z" (.fma64 (.f64 asinpiTinyQ.ch) (.var x.succ) (.mul64 (.var x.succ) (.f64 asinpiTinyQ.hi)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (b.rename fun v => .succ (.succ v)))))
    (asinpiSubIR x b)

/-- The correctly rounded `asinpi`: the first stage of `Mathri.Atan.asinRkIR` on the wider range
`2^-32 ≤ |x| < 1`, the tiny inputs, and `rest` for the others and on a rejected input. -/
def asinpiQuickIR (W : RkW) (rest : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "a = |x|; first stage for 2^-32 <= a < 1.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3df0000000000000#64)) (.word 0x0200000000000000#64)) true)
    -- [a, ax, ux, x], then [L, s, a, ax, ux, x]
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (asinRkIRK W)
    -- [y, L, s, a, ax, ux, x], then [c, y, L, s, a, ax, ux, x]
    (.let_ "y" (.add64 (v# 1) (v# 0))
    (.note (.rem "Rounding test: y = s + L is taken if fma(L - (y - s), c, y) = y.") <|
    .let_ "c" (.ite (.lt64 (v# 3) (.f64 Atan.wHalf64)) (.f64 wCrA) (.f64 wCrB))
    (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
        (.bits64 (v# 1))) true)
      (a64SgnIR (v# 1) (v# 6))
      (.call (ps := [.f64]) (params := ["x"]) "asinpi_rest" .cold rest (.tcons (v# 7) .tnil)))))))
    (asinpiTinyIR (.succ (.succ .zero))
      (.call (ps := [.f64]) (params := ["x"]) "asinpi_rest" .cold rest (.tcons (v# 2) .tnil)))))

end Mathri.Atanpi
