/-
The binary64 `rerf` with FMA in the caller's mode (docs/rerf.md), for the directed modes of `mathri_rerf_p0`. On
`a = |x|`, with a quotient `q = RM(n/d)` and its correction `p`, near `q + p = n/d` up to `2^-90`:

    2^-30 ≤ a < 95/16       h + r near erf a (`Mathri.Erf.naRowC`);  q = 1/h,  p = q·((1 - q·h) - q·r)
    N₀·2^-1074 < a < 2^-30  D = a·2^64;  q = C/D,  p = (q·K)·(C - q·D),  C ≈ √π/2, K ≈ 2/√π;  the result times 2^64
    a ≤ N₀·2^-1074          ∞
    95/16 ≤ a               1

and the end `Mathri.F64.fixDD`, which is faithful in every directed mode.
-/
module

public import Mathri.Erf.F64.AnyMode.Fn
public import Mathri.Special.Rerf.F64.Fn
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- The largest `n` for which `1/erf (n·2^-1074)` is past the largest finite value. -/
def raN0 : ℕ := 997802812808685

/-- The words of `2^-1020`, and of a little less than `4/√π`. -/
def raLo : ℕ := 0x0030000000000000
def raK : ℕ := 0x40020dd750429b68

/-- The rows, on `[ax, ux, x]`. -/
def raRowIR (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .let_ "am" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
      (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) (v# 0) (.word 0x3ff0000000000000#64)) <|
  naRowC T <|
  -- [r, h, …]
  .note (.rem "1/(h + r) = q + q*((1 - q*h) - q*r), q = 1/h.") <|
  .let_ "q" (.div64 (.f64 w1) (v# 1)) <|
  .let_ "t" (.fma64 (.neg64 (v# 0)) (v# 1) (.fma64 (.neg64 (v# 0)) (v# 2) (.f64 w1))) <|
  .let_ "p" (.mul64 (v# 1) (v# 0)) <|
  .let_ "h" (v# 2) <| .let_ "l" (v# 1) fixDDIR

/-- `C/D` with the corrected last rounding, on `[D, …]`. -/
def raQuotIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "q" (.div64 (.f64 wC) (v# 0)) <|
  .let_ "t" (.fma64 (.neg64 (v# 0)) (v# 1) (.f64 wC)) <|
  .let_ "w" (.mul64 (v# 1) (.f64 raK)) <|
  .fma64 (v# 1) (v# 0) (v# 2)

/-- The rest, on `[ax, ux, x]`. -/
def raTailIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "Tiny x: C/|x|, C = sqrt(pi)/2; 95/16 <= |x|: C/C = 1. q is the quotient in the mode, t its exact \
      remainder; q + 2*(t/D) is within an ulp of the result in every directed mode.") <|
  .ite (.expect (.ult (.word (BitVec.ofNat 64 (raLo - 1))) (v# 0)) true)
    (.let_ "D" (.ofBits64 (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64))) (v# 0) (.word (BitVec.ofNat 64 wC))))
      raQuotIR)
    (.note (.rem "|x| < 2^-1020: through |x|*2^64. Infinite for |x| below about 0.886*2^-1024.") <|
      .let_ "D" (.mul64 (.ite (.ult (.word (BitVec.ofNat 64 raN0)) (v# 0)) (.ofBits64 (v# 0)) (.f64 w1)) (.f64 wS)) <|
      .let_ "y" raQuotIR <|
      .mul64 (v# 0) (.ofBits64 (.ite (.ult (.word (BitVec.ofNat 64 raN0)) (v# 2)) (.word (BitVec.ofNat 64 wS))
        (.word 0x7ff0000000000000#64))))

/-- The program, on every finite `x`. -/
def rerfAnyFn (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    .let_ "y" (.ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
      (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) true) (raRowIR T) raTailIR) <|
    rowSgnIR .zero (v# 2)⟩

end Mathri.Special.Rerf.F64
