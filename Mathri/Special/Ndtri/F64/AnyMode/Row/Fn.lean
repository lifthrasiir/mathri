/-
The binary64 `Φ⁻¹` with FMA in the caller's mode on the rows of `Mathri.Special.Erfinv.F64.Row.Fn` (docs/ndtri.md), for
the directed modes of `mathri_ndtri_p3`: the kernel `Mathri.Special.Erfinv.F64.Row.kerBody` with the row of `z²` taken from
the bits of `z² + 1 + 1/256`, whose bits from 45 on hold the multiple of `1/128` nearest to `z²` in every mode.
-/
module

public import Mathri.Special.Erfinv.F64.Row.Prog
public import Mathri.Special.Ndtri.F64.P3.Gen
public import Mathri.Erf.F64.CR.Row.Dir

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv.F64 Mathri.Special.Erfinv.F64.Row FloatLib.Floats
open Mathri.Special.Ndtri.F64.P3.Gen (wR2)

/-- The word of `1 + 1/256`. -/
def wB1 : ℕ := 0x3ff0100000000000

/-- The kernel, on `[z, u]`. -/
def kerBodyM (T H : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .note (.rem "u >= 1/2: the row of z^2 rounded to a multiple of 1/128, which 1 + 1/256 leaves in the bits") <|
  .note (.rem "of s from 45 on in every rounding mode; tc = z^2 minus that.") <|
  .let_ "tail" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64)) <|
  .let_ "zz" (.mul64 (v# 1) (v# 1)) <|
  .let_ "s" (.add64 (v# 0) (.f64 wB1)) <|
  -- [s, zz, tail, z, u]
  .let_ "ic" (.iadd (.and (.shr (.bits64 (v# 0)) 45) (.word 63#64)) (.word 168#64)) <|
  .let_ "tc" (.sub64 (v# 2) (.sub64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0xffffe00000000000#64))) (.f64 wOne64))) <|
  -- [tc, ic, s, zz, tail, z, u]
  .note (.rem "\nElse the row of q = u, or -log(u) for u < 2^-22, 8 to a binade; w is the word of q,") <|
  .note (.rem "tq = q minus the middle of the row.") <|
  .unpack (names := ["w", "tq"]) (.ite (.expect (.ult (.bits64 (v# 6)) (.word 0x3e90000000000000#64)) false)
    (.call (ps := [.f64]) (params := ["u"]) "erfinv_log_row" .dontCare lnBody (.tcons (v# 6) .tnil))
    (.tcons (.bits64 (v# 6)) (.tcons (.sub64 (v# 6) (midIR (.bits64 (v# 6)))) .tnil))) <|
  rowBody false T H

/-- `mathri_ndtri_p3` in the directed modes: `g` outside `[2^-1022, 1)`, as the function `rest`. -/
def ndRowFn (T H : List (BitVec 64)) (g : Fn1D) (rest name : String) : Fn1D :=
  ⟨name, .note (.rem "2^-1022 <= x < 1; X = 2*x, u = min(X, 2 - X), z = X - 1, which at X = 1 is +0 in every mode.") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x0010000000000000#64)) (.word 0x3fe0000000000000#64)) true)
      (.let_ "X" (.add64 (v# 0) (v# 0)) <|
        sideIR "X" <|
        .let_ "zd" (.sub64 (v# 2) (.f64 wOne64)) <|
        .let_ "z0" (.f64 0) <|
        .let_ "z" (.ite (.eq (.bits64 (v# 4)) (.word 0x3ff0000000000000#64)) (v# 0) (v# 1)) <|
        .mul64 (.f64 wR2) (.call (ps := [.f64, .f64]) (params := ["u", "z"]) "ndtri_row_any" .hot
          (kerBodyM T H) (.tcons (v# 3) (.tcons (v# 0) .tnil))))
      (Mathri.Erf.dirCall g rest (v# 0))⟩

end Mathri.Special.Ndtri.F64.AnyMode.Row
