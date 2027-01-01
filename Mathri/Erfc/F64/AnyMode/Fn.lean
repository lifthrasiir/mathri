/-
The binary64 `erfc` with FMA in the caller's mode (docs/erfc.md), for the directed modes of `mathri_erfc_cr`, `_p0`
and `_p5`: on `2^-55 ≤ |x|`, `-95/16 < x < 65/32` the rows of `erfc_cr`'s first stage give `erfc x` as `h + r`
(`Mathri.Erfc.ncRowC`), then

* a rounding test (`Mathri.Erfc.erfcAnyDirFn`), behind it the program of every mode, or
* the faithful end `Mathri.F64.fixDD` (`Mathri.Erfc.erfcAnyPnFn`).

The other inputs run another program.
-/
module

public import Mathri.Erf.F64.AnyMode.Fn
public import Mathri.Erfc.F64.AnyMode.NoFma.Fn
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

section
variable {Γ : List Ty}

/-- `x` is in the range of the rows, on `[m, ax, …]`. -/
def ncCondIR : Exp (.u64 :: .u64 :: Γ) .bool :=
  .ult (.isub (v# 1) (.word (BitVec.ofNat 64 riLo)))
    (.iadd (.word (BitVec.ofNat 64 nfcP)) (.and (v# 0) (.word (BitVec.ofNat 64 nfcD))))

/-- `body` on the pair of the row, in `[r, h, zs, z, n', n, z, S, am, m, ax, ux, …]`, `n` and `n'` the indices of the
row and of its constants, on `[m, ax, ux, …]`. -/
def ncRowC {t : Ty} (T : List (BitVec 64))
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) t) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) t :=
  .note (.rem "The rows: j is the integer nearest to 16*a, in the bits of S from 45 on, and z = a - j/16, exact. \\
      erfc(x) is 1 - erf(a) or 1 + erf(a): zs is z with the sign that x has not, and the row has both h0, h1.") <|
  .let_ "am" (.ite ncCondIR (v# 1) (.word 0x3ff0000000000000#64)) <|
  .let_ "S" (.bits64 (.add64 (.ofBits64 (.and (v# 0) (.word 0xfffffffffffffe00#64))) (.f64 naH))) <|
  -- [S, am, m, ax, ux, …]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.sub64 (.ofBits64 (.and (v# 0) (.word 0xffffe00000000000#64)))
    (.f64 na8))) <|
  .let_ "r" (.and (.trunc (.shr (v# 1) 41)) (.word 0x7f0#32)) <|
  .let_ "rp" (.iadd (v# 0) (.and (.trunc (v# 4)) (.word 3#32))) <|
  -- [rp, r, z, S, am, m, ax, ux, …]
  .let_ "zz" (v# 2) <|
  .let_ "zs" (.ofBits64 (.xor (.bits64 (v# 0))
    (.xor (.and (v# 8) (.word 0x8000000000000000#64)) (.word 0x8000000000000000#64)))) <|
  .unpack (names := ["h", "l"]) (rowKerMIR true T) body

/-- `ux`, `ax` and `m`, all ones for `x < 0`. -/
def ncHeadIR {t : Ty} (b : Exp (.u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  .note (.rem "ux = bits of x, ax = bits of |x|, m = all ones for x < 0.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "m" (.isub (.word 0#64) (.shr (v# 1) 63)) b

end

/-- `mathri_erfc_cr` in the directed modes: `g`, the program of every mode, runs as the cold function `cold` where the
test fails, and as `far` outside the rows. -/
def erfcAnyDirFn (T : List (BitVec 64)) (g : Fn1D) (cold far name : String) : Fn1D :=
  ⟨name, ncHeadIR <|
    .ite (.expect ncCondIR true)
      (ncRowC T <|
        -- [l, h, zs, z, rp, r, z, S, am, m, ax, ux, x]
        .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error.") <|
        .let_ "w" (.mul64 (v# 1) (.fma64 (rwIR T (v# 4) 12) (.f64 nfEk) (.f64 naE0))) <|
        .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
        .let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
        .ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (g.cold cold (v# 15)))
      (dirCall g far (v# 3))⟩

/-- `mathri_erfc_pN` in the directed modes: `g` outside the rows. -/
def erfcAnyPnFn (T : List (BitVec 64)) (g : Fn1D) (far name : String) : Fn1D :=
  ⟨name, ncHeadIR <| .ite (.expect ncCondIR true) (ncRowC T fixDDIR) (dirCall g far (v# 3))⟩

end Mathri.Erfc
