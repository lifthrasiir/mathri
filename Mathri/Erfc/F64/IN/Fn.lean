/-
The binary64 `erfc_in` as a MathriIR program (`ecfcInIR`) and what it computes in round-to-nearest
(`ecfcInMT`), on `ux` the word of `x` and `ax` the word of `|x|`, as `erfc_cr`
(`Mathri.Erfc.ecfcGG`):

    |x| < 2^-55:           [1, 1] at 0, else the cell `(1 - 2^-54, 1)` (x > 0) or `(1, 1 + 2^-53)`
    2^-55 ≤ |x| < 2^-30:   `c64Tiny` (`1 - c1h·x` as a pair `(H, L)`), the step toward zero `z`
    2^-30 ≤ |x|, x < 7/16 or -95/16 < x < 0:
                           `c64Small` (`1 - erf x` from erf's kernel), the step toward zero `z`
    7/16 ≤ x < 26.5:       `cfBigM` (`erfc x = 2^-K·(H + Lo)`), the step toward zero `z`, scaled
    26.5 ≤ x < 27.25:      the accurate path
    27.25 ≤ x:             the cell `(0, 2^-1075)`: `[+0, 2^-1074]`
    x ≤ -95/16:            the cell `(2 - 2^-53, 2)`
    +∞ → [+0, +0], -∞ → [2, 2], NaN → [NaN, NaN]

The step `z` is that of `sin_in` (`Mathri.Sin.zStep`, the hot C function `erfc_in_step`): the test
`|H·E| < |d|` on `y = H + L`, `d = (H - y) + L`, then `y` moved one step toward zero by the sign of
`d`, or NaN. The width `E` is `2^-75` (tiny), twice `erfc_cr`'s bound of the test (small and big
paths). A finite `z` gives the ends `endsSF z (bits z)` (scaled by `2^-K` on the big path); a NaN
`z` sends to the accurate path, the cold C function `erfc_accurate_in`, which returns the cell `n`
of the 54-bit grid holding `erfc x` (`eacNIR`; never undecided, by the axiom), then `cellInIR`.
-/
module

public import Mathri.Erfc.F64.CR.Fn
public import Mathri.Erfc.F64.IN.Tiny
public import Mathri.Erfc.F64.IN.Small
public import Mathri.Erfc.F64.IN.Big
public import Mathri.F64.CellIn
public import Mathri.F64.EndsSIR
public import Mathri.IR.ModeIn
public import Mathri.Sin.F64.IN.Near

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Sin (zStep)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64IdxIR zivLb zivUb ecrE wTiny64 wSmall64 wBig64 erfTab)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)

/-- The cells of the ends of the range: `(1 - 2^-54, 1)`, `(1, 1 + 2^-53)`, `(2 - 2^-53, 2)`. -/
def nBelow1 : Nat := 0x7fdfffffffffffff
def nAbove1 : Nat := 0x7fe0000000000000
def nBelow2 : Nat := 0x7fffffffffffffff

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The test and the step toward zero, on `[E, l, h, …]`: `Mathri.Sin.zStep E h l`. -/
def zStepEIR : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, E, l, h]
  .note (.rem "y = h + l, d = (h - y) + l its error. If |h*E| < |d|, the side of the true value is\nknown: y moved one step toward zero by the sign of d. Else NaN.") <|
  .let_ "y" (.add64 (v# 2) (v# 1)) <|
  -- d: [d, y, E, l, h]
  .let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) <|
  -- [bits d, d, y, E, l, h]
  .let_ "db" (.bits64 (v# 0)) <|
  -- [bits y, bits d, d, y, E, l, h]
  .let_ "yb" (.bits64 (v# 2)) <|
  .ite (.ult (.and (.bits64 (.mul64 (v# 6) (v# 4))) (.word 0x7fffffffffffffff#64))
      (.and (v# 1) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The finiteness test on `[z, …]`. -/
def finIRe : Exp (.f64 :: Γ) .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64)

/-- The body of the accurate path: the cell word `n` (`2^64 - 1` when undecided, which the axiom
rules out), on `[x]`. -/
def eacN0 : Exp [.f64] .u64 :=
  .let_ "ux" (.bits64 (v# 0)) eacNIR

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `erfc_accurate_in`. -/
def accNCallE (B : Exp [.f64] .u64) (x : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.f64]) (params := ["x"]) "erfc_accurate_in" .cold B (.tcons x .tnil)

/-- The ends of the accurate path on `x`, for the cell it returns. -/
def accPairIR (B : Exp [.f64] .u64) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "n" (accNCallE B x) (.let_ "sg" (.word 0#64) cellInIR)

/-- The ends of a constant cell word, with the sign `+`. -/
def cellConstIR (n : ℕ) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "n" (.word (BitVec.ofNat 64 n)) (.let_ "sg" (.word 0#64) cellInIR)

/-- The step `z` on `H`, `L`, `E` in the context with `x` at position `p` after `z`: the ends
of `z` or those of the accurate path. -/
def stepCallE (H L E : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["h", "l", "E"]) "erfc_in_step" .hot zStepEIR
    (.tcons H (.tcons L (.tcons E .tnil)))

/-- `2^-55 ≤ |x| < 2^-30`, in the context `[ax, ux, x]`. -/
def ctInIR (B : Exp [.f64] .u64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- p: [p, ax, ux, x], H: [H, p, …], L: [L, H, p, …]
  .note (.rem "2^-55 <= |x| < 2^-30: erfc(x) ~ H + L = 1 - c1h*x. z = y stepped toward zero (or\nNaN if undecided: accurate path); the ends come from z.") <|
  .let_ "p" (.mul64 (.f64 wC1H) (v# 2)) <| .let_ "H" (.sub64 (.f64 wOne64) (v# 0)) <|
  .let_ "L" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 1)) <|
  -- z: [z, L, H, p, ax, ux, x]
  .let_ "z" (stepCallE (v# 1) (v# 0) (.f64 wInT)) <|
  .ite finIRe (.let_ "bz" (.bits64 (v# 0)) endsSIR) (accPairIR B (v# 6))

/-- The step of the small path after `csPre`: `E = 2e`, `z`, and its ends or the accurate path's. -/
def csInTail (B : Exp [.f64] .u64) : Exp csCtx (.tup [.f64, .f64]) :=
  -- E: [E, e, ec, ek, L, H, …]; z: [z, E, e, ec, ek, L, H, l, s, ax, ux, x]
  .note (.rem "E = twice the error bound of erfc_cr; z = the step toward zero of H + L.\nThe ends come from z, or from the accurate path if z is NaN.") <|
  .let_ "E" (.mul64 (v# 0) (.f64 wTwo)) <|
  .let_ "z" (stepCallE (v# 5) (v# 4) (v# 0)) <|
  .ite finIRe (.let_ "bz" (.bits64 (v# 0)) endsSIR) (accPairIR B (v# 11))

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, in the context `[ax, ux, x]`. -/
def csInIR (B : Exp [.f64] .u64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  csPre (e64KerIR Erf.F64.Data.words) (csInTail B)

/-- The step of the big path after `cfPre`: `E`, `z`, and its ends or the accurate path's. -/
def cfInTail (B : Exp [.f64] .u64) (zE : List (BitVec 64)) :
    Exp cfCtx (.tup [.f64, .f64]) :=
  -- E: [E, Lo, f, d, c, e, H, …]; z: [z, E, Lo, f, d, c, e, H, …, n (27), …, x (36)]
  .note (.rem "E = twice the relative bound of the cell; z = the step toward zero of H + Lo.\nThe ends come from z scaled by 2^-K, or from the accurate path if z is NaN.") <|
  .let_ "E" (.mul64 (.ofBits64 (.table "" zE (.trunc (.isub (.shr (v# 32) 48) (.word 0x3fdc#64)))))
    (.f64 wTwo)) <|
  .let_ "z" (stepCallE (v# 6) (v# 1) (v# 0)) <|
  .ite finIRe
    (.let_ "zs" (.mul64 (.mul64 (v# 0) (.ofBits64 (.shl (.isub (.word 1623#64) (.shr
      (v# 27) 8)) 52)))
      (.f64 wM600)) (.let_ "bz" (.bits64 (v# 0)) endsSIR))
    (accPairIR B (v# 36))

/-- `7/16 ≤ x < 26.5`, in the context `[ax, ux, x]`. -/
def cfInIR (B : Exp [.f64] .u64) (W : C64Words) (zE : List (BitVec 64)) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  cfPre W (cfInTail B zE)

end

/-- The program, on the accurate path `B` and the paths `CT`, `CS`, `CF`. -/
def ecfcInGG (B : Exp [.f64] .u64) (CT CS CF : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Bounds lo, hi with erfc(x) between them. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 crW55)))
      (.note (.rem "|x| < 2^-55: [1, 1] at 0, else the cell just below or above 1") <|
      (.ite (.eq (v# 0) (.word 0#64)) (.tcons (.f64 wOne64) (.tcons (.f64 wOne64) .tnil))
        (.let_ "n" (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
            (.word (BitVec.ofNat 64 nBelow1)) (.word (BitVec.ofNat 64 nAbove1)))
          (.let_ "sg" (.word 0#64) cellInIR))))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64))) CT
        (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 crWNeg)))
          (.ite (.ult (.iadd (v# 1) (.word 0x8000000000000000#64)) (.word (BitVec.ofNat 64 crWSm)))
            CS
            (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wFast))) CF
              (.note (.rem "26.5 <= x < 27.25: accurate path. Above, erfc(x) is in (0, 2^-1075).")
              (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero))) (accPairIR B (v# 2))
                (cellConstIR 0)))))
          (.note (.rem "x <= -95/16: erfc(x) is in (2 - 2^-53, 2)") (cellConstIR nBelow2)))))
    (.note (.rem "+inf gives [+0, +0], -inf gives [2, 2], NaN gives [NaN, NaN]")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.tcons (.f64 0) (.tcons (.f64 0) .tnil))
        (.tcons (.f64 wTwo) (.tcons (.f64 wTwo) .tnil)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (v# 0) (.tcons
        (v# 0) .tnil)))))

/-- The program. -/
def ecfcInIR : Exp [.f64] (.tup [.f64, .f64]) :=
  ecfcInGG eacN0 (ctInIR eacN0) (csInIR eacN0)
    (cfInIR eacN0 F64.CR.FastData.words F64.CR.FastData.zE)

/-- `mathri_erfc_in`. -/
def ecfcInFn : Fn1DI := ⟨"mathri_erfc_in", ecfcInIR⟩

end Mathri.Erfc
