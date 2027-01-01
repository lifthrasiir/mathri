/-
The FMA-free binary64 `erfc_in` in the caller's mode (docs/erfc.md), a `Mathri.TryIn`: outside
round-to-nearest it is tried first; where it cannot decide, its ends are NaN. On `a = |x|`:

    2^-55 ≤ |x|, -95/16 < x < 65/32    the rows of `erfc_cr`'s first stage (`Mathri.Erf.rowKerM`):
                                       erfc x = 1 - σ·erf a as h + l, then the two-end test
    0 < |x| < 2^-55, 27.25 ≤ x,
    x ≤ -95/16                         the ends next to 1, 0 or 2 (`Mathri.Erfc.erfcInTail`)
    else                               NaN
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Fn
public import Mathri.Erfc.F64.IN.Row.Fn
public import Mathri.Erfc.F64.Row.Data

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- The words of `65/32 - 2^-55` and of `95/16 - 65/32`, lengths of the ranges of the rows. -/
def nfcP : ℕ := 0x4000400000000000 - 0x3c80000000000000
def nfcD : ℕ := 0x4017c00000000000 - 0x4000400000000000

section
variable {Γ : List Ty}

/-- The pair `(h, l)` of `erfc x` and the width's factor `k`, on `[am, m, ax, ux, x]`, `am` the word of an
`a` of the rows' range. -/
def nfcRowIR (T : List (BitVec 64)) : Exp (.u64 :: .u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "The rows: j is the integer nearest to 16*a, z = a - j/16, exact. erfc(x) is 1 - erf(a) or\n\
      1 + erf(a): zs is z with the sign that x has not, and the row has both h0, h1 (at r, rp).") <|
  .let_ "j" nfJIR <|
  -- [j, am, m, ax, ux, x]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.sub64 (.ofBits64 (.iadd (v# 0) (.word (BitVec.ofNat 64 rwM))))
    (.f64 rwM))) <|
  .let_ "r" (.shl (.trunc (v# 1)) 4) <|
  .let_ "rp" (.iadd (v# 0) (.and (.trunc (v# 4)) (.word 3#32))) <|
  -- [rp, r, z, j, am, m, ax, ux, x]
  .let_ "zz" (v# 2) <|
  .let_ "zs" (.ofBits64 (.xor (.bits64 (v# 0))
    (.xor (.and (v# 8) (.word 0x8000000000000000#64)) (.word 0x8000000000000000#64)))) <|
  -- [zs, z, rp, r, z, j, am, m, ax, ux, x]
  .unpack (names := ["h", "l"]) (rowKerMIR false T) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (.add64 (.mul64 (.sub64 (rwIR T (v# 4) 12) (.f64 0x3ff0000000000000))
    (.f64 nfEk)) (.f64 nfE0)) .tnil))

/-- NaN for both ends: undecided. -/
def nfcNanIR : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- `Mathri.Erfc.erfcInTail` with NaN for what it leaves, on `[m, ax, ux, x]`. -/
def nfcTailIR : Exp (.u64 :: .u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem
      "0 < |x| < 2^-55, finite x >= 27.25, finite x <= -95/16: the numbers next to 1, 0 or 2.\nElse NaN.") <|
  .ite (.ult (.isub (v# 1) (.word 1#64)) (.word (BitVec.ofNat 64 (riLo - 1))))
    (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.tcons (.f64 rtB1) (.tcons (.f64 wOne64) .tnil))
      (.tcons (.f64 wOne64) (.tcons (.f64 rtA1) .tnil))) <|
  .ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 wZero))) (.word (BitVec.ofNat 64 (0x7ff0000000000000 - wZero))))
    (.tcons (.f64 0) (.tcons (.f64 1) .tnil)) <|
  .ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 rtM))) (.word (BitVec.ofNat 64 (0xfff0000000000000 - rtM))))
    (.tcons (.f64 rtB2) (.tcons (.f64 wTwo) .tnil)) nfcNanIR

end

/-- The program, on `[x]`. -/
def nfcInIR (T : List (BitVec 64)) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Bounds lo, hi with erfc(x) between them, or NaN where undecided. ux = bits of x, ax = bits\n\
      of |x|, m = all ones for x < 0.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "m" (.isub (.word 0#64) (.shr (v# 1) 63)) <|
  -- [m, ax, ux, x]
  .ite (.expect (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 riLo)))
      (.iadd (.word (BitVec.ofNat 64 nfcP)) (.and (v# 0) (.word (BitVec.ofNat 64 nfcD))))) true)
    -- [am, m, ax, ux, x]: in lanes outside the range, the word of 1
    (.let_ "am" (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 riLo)))
        (.iadd (.word (BitVec.ofNat 64 nfcP)) (.and (v# 0) (.word (BitVec.ofNat 64 nfcD)))))
        (v# 1) (.word 0x3ff0000000000000#64)) <|
      .unpack (names := ["h", "l", "k"]) (nfcRowIR T) <|
      -- [k, l, h, am, m, ax, ux, x]
      endsVIR nfcNanIR)
    nfcTailIR

/-- `mathri_erfc_in` outside round-to-nearest, where it decides. -/
def nfcInFn (T : List (BitVec 64)) (name : String) : Fn1DI := ⟨name, nfcInIR T⟩

end Mathri.Erfc
