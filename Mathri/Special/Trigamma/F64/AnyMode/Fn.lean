/-
`trigamma` in binary64 in the caller's rounding mode, for the directed modes (docs/trigamma.md), without FMA:

    2^-480 ≤ x < 1     ψ₁(1 + x) by the row of 1 + x, plus 1/x² as a pair
    1 ≤ x < 16         ψ₁(x) by the row of x
    otherwise          NaN: undecided

One path for both, as in `Mathri.Special.Digamma.F64.AnyMode.Fn`.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats
open Mathri.Special.Digamma.F64 (rowR dW)
open Mathri.Special.Digamma.F64.AnyMode (ad sb ml dv resM resMIR t2sM geOne w1 wN1 rowRMIR)

/-- The words of `2^-480` and `16`. -/
def wLo : BitVec 64 := 0x21f0000000000000#64
def wHi : BitVec 64 := 0x4030000000000000#64

/-! ## The model -/

section
variable (m : Mode)

/-- `1/x²` as a pair. -/
def invSqM (x : Binary64) : Binary64 × Binary64 :=
  let q := dv m (d64 wN1) x
  let r := resM m false q x
  let h := ml m q q
  (h, ad m (dkPM m q q h) (ml m (ad m r r) h))

/-- The row: `ψ₁(x + o)`, on the words of the row of `x + o`. -/
def rowM (T : List (BitVec 64)) (x o : Binary64) : Binary64 × Binary64 :=
  rowKerM m (rowW T (rowR (ad m x o)) (rowR (ad m x o))) (sb m x (sb m (dW T (ad m x o) 12) o))
    (sb m x (sb m (dW T (ad m x o) 12) o))

/-- The pair of `ψ₁(x)`. -/
def sumM (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let g := geOne x
  let r := rowM m T x (if g then d64 0 else d64 w1)
  let p := invSqM m x
  let t := t2sM m (if g then d64 0 else p.1) r.1
  (t.1, ad m t.2 (ad m (if g then d64 0 else p.2) r.2))

/-- The model. -/
noncomputable def anyF (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (bits64 x - wLo).toNat < (wHi - wLo).toNat then fixDD m (sumM m T x).1 (sumM m T x).2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

end

/-! ## The program -/

/-- The kernel on the row at `r`, on `[r, z]`. -/
def rowBodyM (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "psi1(c + z) for the row at r, c its center, in the caller's rounding mode.") <|
  .let_ "rp" (v# 0) <| .let_ "z1" (v# 2) <| .let_ "zs" (v# 0) <| rowKerMIR T

section
variable {Γ : List Ty}

/-- Its call. -/
def rowCallM (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) "trigamma_row_any" .hot (rowBodyM T) (.tcons z (.tcons r .tnil))
end

/-- The main range, on `[ux, x]`. -/
def mainIR (T : List (BitVec 64)) : Exp [.u64, .f64] .f64 :=
  .note (.rem "x >= 1: psi1(x); below, psi1(x + 1) + 1/x^2. The row of y = x + o has the center c, z = x - (c - o).") <|
  .let_ "zero" (.f64 0) <|
  .let_ "one" (.f64 w1) <|
  .let_ "o" (.ite (.ult (.isub (v# 2) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 1) (v# 0)) <|
  .let_ "y" (.add64 (v# 4) (v# 0)) <|
  .let_ "r" (rowRMIR (.bits64 (v# 0))) <|
  -- [r, y, o, one, zero, ux, x]
  .unpack (names := ["s", "l"]) (rowCallM T (.sub64 (v# 6) (.sub64 (rwIR T (v# 0) 12) (v# 2))) (v# 0)) <|
  -- [l, s, r, y, o, one, zero, ux, x]
  .note (.rem "1/x^2 as p + pl: q = -1/x rounded, rq = 1 + q*x, 1/x^2 = q^2*(1 + 2*rq + ...).") <|
  .let_ "q" (.div64 (.f64 wN1) (v# 8)) <|
  .let_ "rq" (resMIR false (v# 0) (v# 9)) <|
  .let_ "p" (.mul64 (v# 1) (v# 1)) <|
  .let_ "pl" (.add64 (dkPCall (v# 2) (v# 2) (v# 0)) (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) <|
  -- [pl, p, rq, q, l, s, r, y, o, one, zero, ux, x]
  .let_ "P" (.ite (.ult (.isub (v# 11) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 10) (v# 1)) <|
  .let_ "Pl" (.ite (.ult (.isub (v# 12) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 11) (v# 1)) <|
  -- [Pl, P, pl, p, rq, q, l, s, …]
  .note (.rem "The sum, by a TwoSum.") <|
  .let_ "h" (.add64 (v# 1) (v# 7)) <|
  .let_ "d" (.sub64 (v# 0) (v# 2)) <|
  .let_ "e" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 9) (v# 0))) <|
  -- [e, d, h, Pl, P, pl, p, rq, q, l, s, …]
  .let_ "H" (v# 2) <|
  .let_ "L" (.add64 (v# 1) (.add64 (v# 4) (v# 10))) fixDDIR

/-- The program. -/
def anyFn (T : List (BitVec 64)) : Fn1D := ⟨"mathri_trigamma_p0_any",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (.isub (v# 0) (.word wLo)) (.word (wHi - wLo))) (mainIR T) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

end Mathri.Special.Trigamma.F64.AnyMode
