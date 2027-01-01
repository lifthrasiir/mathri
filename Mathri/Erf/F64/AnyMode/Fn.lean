/-
The binary64 `erf` with FMA in the caller's mode (docs/erf.md), for the directed modes of `mathri_erf_cr`. On
`a = |x|`:

    2^-30 ≤ a < 95/16        the rows of the first stage (`Mathri.Erf.nfRowOf`), and a rounding test
    2^-950 ≤ a < 2^-30       c·x, c = 2/√π, by a rounding test: y = fma(ch, x, lo·x), z = fma(ch, x, hi·x) with
                             ch + lo and ch + hi on the two sides of erf x/x
    95/16 ≤ a < ∞            1 - 2^-56 in the mode, by the same operations

NaN where a test does not decide. On the other inputs the result is wrong: the caller leaves them out.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Fn
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of `RN(2/√π)`, of `2/√π` less that, moved down and up by `2^-61`, and of `2^-950`. -/
def naCh : ℕ := 0x3ff20dd750429b6d
def naLo : ℕ := 0x3c712e3a914fed80
def naHi : ℕ := 0x3c722e3a914fed80
def naL : ℕ := 0x0490000000000000

section
variable {Γ : List Ty}

/-- The words of `8 + 1/32`, `8`, `2^-53·3/2` and `2^-62.75` less that. -/
def naH : ℕ := 0x4020100000000000
def na8 : ℕ := 0x4020000000000000
def naE0 : ℕ := 0xbca7fb4000000000

/-- `body` on the rows' pair `(h, r)`, in `[r, h, z, z, n, n, z, S, am, …]`, `n` the index of the row, on
`[am, …]`, `am` the word of an `a` in `[2^-30, 95/16)`: `a` without its 9 lowest bits plus `8 + 1/32`, which is exact
from `2^-6` on, holds the integer `j` nearest to `16·a` in the bits from 45 on. -/
def naRowC {t : Ty} (T : List (BitVec 64))
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: .u64 :: .u64 :: Γ) t) : Exp (.u64 :: Γ) t :=
  .note (.rem "The rows: j is the integer nearest to 16*a, in the bits of S from 45 on, and z = a - j/16, exact.") <|
  .let_ "S" (.bits64 (.add64 (.ofBits64 (.and (v# 0) (.word 0xfffffffffffffe00#64))) (.f64 naH))) <|
  -- [z, S, am]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.sub64 (.ofBits64 (.and (v# 0) (.word 0xffffe00000000000#64)))
    (.f64 na8))) <|
  .let_ "r" (.and (.trunc (.shr (v# 1) 41)) (.word 0x7f0#32)) <|
  .let_ "rp" (v# 0) <|
  .let_ "zz" (v# 2) <|
  .let_ "zs" (v# 0) <|
  -- [l, h, zs, zz, rp, r, z, S, am]
  .unpack (names := ["h", "l"]) (rowKerMIR true T) body

/-- The rows' pair `(h, r)` and the width's factor `k`, on `[am, …]`. -/
def naRowIR (T : List (BitVec 64)) : Exp (.u64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  naRowC T <| .tcons (v# 1) (.tcons (v# 0) (.tcons (.fma64 (rwIR T (v# 5) 12) (.f64 nfEk) (.f64 naE0)) .tnil))

/-- The tiny and the huge `x`, on `[ax, ux, x]`. -/
def naTailIR : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Tiny: c*x, c = 2/sqrt(pi), lies between y and z, h*u plus two bounds of (c - h)*u, and is right if") <|
  .note (.rem "these round alike. Huge: 1 less a little, with the sign of x, by the same operations.") <|
  .let_ "u" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 naL))) (.word (BitVec.ofNat 64 (wTiny64 - naL)))) (v# 2)
    (.ofBits64 (.xor (.and (v# 1) (.word 0x8000000000000000#64)) (.word 0xbff0000000000000#64)))) <|
  .let_ "h" (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 naL))) (.word (BitVec.ofNat 64 (wTiny64 - naL))))
    (.f64 naCh) (.f64 0xbff0000000000000)) <|
  .let_ "y" (.fma64 (v# 0) (v# 1) (.mul64 (v# 1) (.f64 naLo))) <|
  .let_ "z" (.fma64 (v# 1) (v# 2) (.mul64 (v# 2) (.f64 naHi))) <|
  .tcons (v# 1) (.tcons (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) .tnil)

end

/-- The program, on `[ax, ux, x]`. -/
def erfAnyDirIR (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
      (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) true)
    -- [am, ax, ux, x]: in lanes outside the range, the word of 1
    (.let_ "am" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
        (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) (v# 0) (.word 0x3ff0000000000000#64)) <|
      -- [k, l, h, am, ax, ux, x]
      .unpack (names := ["h", "l", "k"]) (naRowIR T) <|
        -- the sign of x into both, before the rounding
        .let_ "sh" (.ofBits64 (.xor (.bits64 (v# 2)) (.and (v# 5) (.word 0x8000000000000000#64)))) <|
        .let_ "sl" (.ofBits64 (.xor (.bits64 (v# 2)) (.and (v# 6) (.word 0x8000000000000000#64)))) <|
        .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error.") <|
        .let_ "w" (.mul64 (v# 1) (v# 2)) <| .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
        .let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
        .tcons (v# 1) (.tcons (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) .tnil))
    naTailIR

/-- The directed modes of `mathri_erf_cr`, behind them the program `g` of every mode, as the function `cold`. -/
def erfAnyDirFn (T : List (BitVec 64)) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    .unpack (names := ["y", "t"]) (erfAnyDirIR T) <|
    -- [t, y, ax, ux, x]
    .note (.rem "y is the result if t = 0, unless |x| is below 2^-950, infinite or NaN.") <|
    .let_ "ok" (.ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 naL))) (.word (BitVec.ofNat 64 (0x7ff0000000000000 - naL))))
      (v# 0) (.word 1#64)) <|
    .ite (.expect (.eq (v# 0) (.word 0#64)) true) (v# 2) (g.cold cold (v# 5))⟩

end Mathri.Erf
