/-
`sincpi` in binary64 with FMA (`rowSincFn`), within an ulp. On `2^-27 ≤ |x| < 2^43`, off the integers:

    h + l ≈ sin(πx)                                   the reduction and the kernel of `sinpi` (`Mathri.Pi.rowKer`)
    d = RN(πx);  d + d' ≈ πx
    R = RN(1/d);  R' = R·((1 - R·d) - R·d');  R + R' ≈ 1/(πx)
    fma(h, R, fma(h, R', l·R))                         one rounding of the size of an ulp

The reciprocal needs `x` alone, so that it is ready before the sine is: two FMAs follow the kernel, no division.
Elsewhere the value is 1 below `2^-27` and +0 from `2^52` on, chosen by a select, and the few `x` between `2^43` and
`2^52` go to the older program (`Mathri.Special.Sincpi.F64.pdFn`), cold.
-/
module

public import Mathri.Special.Sincpi.F64.Fn
public import Mathri.Pi.F64.RowFn

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F64

open Mathri.IR Mathri.F64 Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-27`. -/
def wSincLo : BitVec 64 := 0x3e40000000000000#64
/-- `2^43`. -/
def wSincHi : BitVec 64 := 0x42a0000000000000#64
/-- `2^52`. -/
def wSincInt : BitVec 64 := 0x4330000000000000#64

/-- The parts of `1/(πx)`: `(R, R')`. -/
def recPi (x : Binary64) : Binary64 × Binary64 :=
  let d := x * d64 wPI
  let d' := ExecFloat.Binary.fma x (d64 wPI2) (ExecFloat.Binary.fma x (d64 wPI) (-d))
  let R := d64 0x3ff0000000000000 / d
  (R, R * ExecFloat.Binary.fma (-R) d' (ExecFloat.Binary.fma (-R) d (d64 0x3ff0000000000000)))

/-- `(h + l)·(R + R')`. -/
def recMul (h l R R' : Binary64) : Binary64 := ExecFloat.Binary.fma h R (ExecFloat.Binary.fma h R' (l * R))

/-- The value on `2^-27 ≤ |x| < 2^43`. -/
def sincMain (W : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let t := (ppRed45 x).1
  let i := ppIdx (ppRed45 x).2
  if pdInt t i then d64 0
  else recMul (rowKer W i t).1 (rowKer W i t).2 (recPi x).1 (recPi x).2

/-- The word of `|x|`. -/
def sincAx {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 := .and (.bits64 x) (.word 0x7fffffffffffffff#64)

/-- The quotient, in the context `[R1, R, d1, d, i, t, kf, x]`. -/
def sincQuotIR (W : List (BitVec 64)) : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .f64] .f64 :=
  Mathri.Sin.unpack2 (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_row" .hot (rowKerIR W)
      (.tcons (v# 4) (.tcons (v# 5) .tnil)))
    (.fma64 (v# 1) (v# 3) (.fma64 (v# 1) (v# 2) (.mul64 (v# 0) (v# 3))))

/-- `sincMain`. -/
def sincMainIR (W : List (BitVec 64)) : Exp [.f64] .f64 :=
  .note (.rem "x = K/128 + t with |t| <= 1/256, computed exactly (i = K mod 2^32).") <|
  .let_ "kf" (.add64 (v# 0) (.f64 wC45)) <|
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC45))) <|
  .let_ "i" (.trunc (.bits64 (v# 1))) <|
  .note (.rem "\nAt an integer the value is 0.") <|
  .ite (.expect (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word 127#32)))) (.word 1#64)) false) (.f64 0) <|
  .note (.rem "\nR + R1 = 1/(pi*x), from d + d1 = pi*x and the error of R = 1/d.") <|
  .let_ "d" (.mul64 (v# 3) (.f64 wPI)) <|
  .let_ "d1" (.fma64 (v# 4) (.f64 wPI2) (.fma64 (v# 4) (.f64 wPI) (.neg64 (v# 0)))) <|
  .let_ "R" (.div64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .let_ "R1" (.mul64 (v# 0) (.fma64 (.neg64 (v# 0)) (v# 1) (.fma64 (.neg64 (v# 0)) (v# 2) (.f64 0x3ff0000000000000)))) <|
  .note (.rem "\nh + l = sin(pi*x), times R + R1.") <|
  sincQuotIR W

/-- The program, `slow` the older one. -/
def rowSincFn (W : List (BitVec 64)) (slow : Fn1D) (sname name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.isub (sincAx (v# 0)) (.word wSincLo)) (.word (wSincHi - wSincLo))) true)
    (sincMainIR W)
    (.note (.rem "1 below 2^-27, +0 at the integers from 2^52 on and at infinity; the rare rest is a cold call.") <|
     .ite (.expect (.ult (.isub (sincAx (v# 0)) (.word wSincHi)) (.word (wSincInt - wSincHi))) false)
       (.call (ps := [.f64]) (params := ["x"]) sname .cold slow.body (.tcons (v# 0) .tnil))
       (.ite (.expect (.ult (.word 0x7ff0000000000000#64) (sincAx (v# 0))) false)
         (.ofBits64 (.word 0x7ff8000000000000#64))
         (.ofBits64 (.ite (.ult (sincAx (v# 0)) (.word wSincLo)) (.word 0x3ff0000000000000#64) (.word 0#64)))))⟩

end Mathri.Special.Sincpi.F64
