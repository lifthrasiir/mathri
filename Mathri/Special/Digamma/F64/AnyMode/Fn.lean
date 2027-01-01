/-
`digamma` in binary64 in the caller's rounding mode, for the directed modes (docs/digamma.md), with FMA (`b`) or without:

    2^-990 ≤ |x|, -2 < x < 16     ψ(x + 3) - 1/x - 1/(x + 1) - 1/(x + 2) for x < 1, ψ(x) above, by the row of the argument;
                                    undecided for the row of the zero of ψ, and where the sum is below 2^-30
    2^70 ≤ x < ∞                  log x
    x = -1, x ≤ -2^52, -∞         NaN
    otherwise                     undecided (`Mathri.undW64`)

Without FMA the first line starts at `2^-480`, for the splitting of the products. The recurrence replaces the cotangent of the reflection: no table but the rows, and one path for both signs.
-/
module

public import Mathri.Special.Digamma.F64.Cells
public import Mathri.Special.F64.PairSum
public import Mathri.Erf.F64.AnyMode.NoFma.Ker
public import Mathri.F64.ModeOut
public import Mathri.F64.TwoProdM
public import Mathri.Lgamma.F64.AnyMode.NoFma.LogDD
public import Mathri.Promise.TryNaN

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log Mathri.Log.LFN FloatLib.Floats
open Mathri.Lgamma.F64.AnyMode.NoFma (P N)

/-- The words of `1`, `-1`, `2`, `3`, `16`, and of `2^-990` (with FMA) or `2^-480`, `2^-30`, `2^70`. -/
def w1 : ℕ := 0x3ff0000000000000
def wN1 : ℕ := 0xbff0000000000000
def w2 : ℕ := 0x4000000000000000
def w3 : ℕ := 0x4008000000000000
def wLo (b : Bool) : BitVec 64 := if b then 0x0210000000000000#64 else 0x21f0000000000000#64
def wHi : BitVec 64 := 0x4030000000000000#64
def wS : BitVec 64 := 0x3e10000000000000#64
def wL : BitVec 64 := 0x4450000000000000#64

/-! ## The model -/

section
variable (m : Mode)

/-- The operations. -/
abbrev ad (a b : Binary64) : Binary64 := ExecFloat.Binary.add a b m
abbrev sb (a b : Binary64) : Binary64 := ExecFloat.Binary.sub a b m
abbrev ml (a b : Binary64) : Binary64 := ExecFloat.Binary.mul a b m
abbrev dv (a b : Binary64) : Binary64 := ExecFloat.Binary.div a b m

/-- `q·a + 1`. -/
def resM (b : Bool) (q a : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma q a (d64 w1) m else dkPM m q a (d64 wN1)

/-- `-1/(u + e)` as a pair. -/
def recM (b : Bool) (u e : Binary64) : Binary64 × Binary64 :=
  let q := dv m (d64 wN1) u
  (q, ml m (ad m (resM m b q u) (ml m q e)) q)

/-- `c + x` as a pair, `|x| ≤ c`. -/
def shM (c x : Binary64) : Binary64 × Binary64 := (ad m c x, sb m x (sb m (ad m c x) c))

/-- `a + b` and its error. -/
def t2sM (a b : Binary64) : Binary64 × Binary64 :=
  let s := ad m a b
  let d := sb m s a
  (s, ad m (sb m a (sb m s d)) (sb m b d))

/-- `-1/x - 1/(x + 1) - 1/(x + 2)` as a pair. -/
def polesM (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let p0 := recM m b x (d64 0)
  let p1 := recM m b (shM m (d64 w1) x).1 (shM m (d64 w1) x).2
  let p2 := recM m b (shM m (d64 w2) x).1 (shM m (d64 w2) x).2
  let s := t2sM m p0.1 p1.1
  let t := t2sM m s.1 p2.1
  (t.1, ad m (ad m s.2 t.2) (ad m (ad m p0.2 p1.2) p2.2))

/-- `1 ≤ x`, for `x` in the range. -/
def geOne (x : Binary64) : Bool :=
  decide ((bits64 x - 0x3ff0000000000000#64).toNat < (0x4010000000000000#64).toNat)

/-- The row: `ψ(x + o)`, on the words of the row of `x + o`. -/
def rowM (T : List (BitVec 64)) (x o : Binary64) : Binary64 × Binary64 :=
  rowKerM false m (rowW T (rowR (ad m x o)) (rowR (ad m x o))) (sb m x (sb m (dW T (ad m x o) 12) o))
    (sb m x (sb m (dW T (ad m x o) 12) o))

/-- The pair of `ψ(x)`. -/
def sumM (b : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let g := geOne x
  let r := rowM m T x (if g then d64 0 else d64 w3)
  let p := polesM m b x
  let t := t2sM m (if g then d64 0 else p.1) r.1
  (t.1, ad m t.2 (ad m (if g then d64 0 else p.2) r.2))

/-- The logarithm. -/
noncomputable def logM (x : Binary64) : Binary64 :=
  fixDD m (lnaH m true P N x) (lnaL m true P N x)

/-- "Undecided", and the NaN of the results. -/
def und : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000001#64).toNat
def nan : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The model. -/
noncomputable def anyF (b : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - wLo b).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wHi - wLo b else 0x4000000000000000#64 - wLo b).toNat then
    if bits64 x = 0xbff0000000000000#64 then nan
    else if rowR (ad m x (if geOne x then d64 0 else d64 w3)) = 0x70#32 then und
    else if (absW (sumM m b T x).1).toNat < wS.toNat then und
    else fixDD m (sumM m b T x).1 (sumM m b T x).2
  else if (bits64 x - wL).toNat < (0x7ff0000000000000#64 - wL).toNat then logM m x
  else if (bits64 x - 0xc330000000000000#64).toNat < (0x3cc0000000000001#64).toNat then nan
  else und

end

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `resM`. -/
def resMIR (b : Bool) (q a : Exp Γ .f64) : Exp Γ .f64 :=
  if b then .fma64 q a (.f64 w1) else dkPCall q a (.f64 wN1)

/-- The kernel on the row at `r`, on `[r, z]`. -/
def rowBodyM (T : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "psi(c + z) for the row at r, c its center, in the caller's rounding mode.") <|
  .let_ "rp" (v# 0) <| .let_ "z1" (v# 2) <| .let_ "zs" (v# 0) <| rowKerMIR false T

/-- Its call. -/
def rowCallM (T : List (BitVec 64)) (z : Exp Γ .f64) (r : Exp Γ .u32) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) "digamma_row_any" .hot (rowBodyM T) (.tcons z (.tcons r .tnil))

/-- The start of the row of the double with the word `u`. -/
def rowRMIR (u : Exp Γ .u64) : Exp Γ .u32 := .shl (.isub (.trunc (.shr u 48)) (.word 0x3ff0#32)) 4
end

/-- `polesM`, on `[x]`. -/
def polesBody (b : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "-1/x - 1/(x + 1) - 1/(x + 2) as h + l: u + ue = x + 1 and t + te = x + 2,") <|
  .note (.rem "the quotients rounded, and what each lacks, (1 + q*u)*q.") <|
  .let_ "u" (.add64 (.f64 w1) (v# 0)) <|
  .let_ "ue" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 w1))) <|
  .let_ "t" (.add64 (.f64 w2) (v# 2)) <|
  .let_ "te" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 w2))) <|
  -- [te, t, ue, u, x]
  .let_ "q0" (.div64 (.f64 wN1) (v# 4)) <|
  .let_ "q1" (.div64 (.f64 wN1) (v# 4)) <|
  .let_ "q2" (.div64 (.f64 wN1) (v# 3)) <|
  -- [q2, q1, q0, te, t, ue, u, x]
  .let_ "l0" (.mul64 (.add64 (resMIR b (v# 2) (v# 7)) (.mul64 (v# 2) (.f64 0))) (v# 2)) <|
  .let_ "l1" (.mul64 (.add64 (resMIR b (v# 2) (v# 7)) (.mul64 (v# 2) (v# 6))) (v# 2)) <|
  .let_ "l2" (.mul64 (.add64 (resMIR b (v# 2) (v# 6)) (.mul64 (v# 2) (v# 5))) (v# 2)) <|
  -- [l2, l1, l0, q2, q1, q0, …]
  .note (.rem "Two TwoSums.") <|
  .let_ "s" (.add64 (v# 5) (v# 4)) <|
  .let_ "d" (.sub64 (v# 0) (v# 6)) <|
  .let_ "e" (.add64 (.sub64 (v# 7) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 6) (v# 0))) <|
  -- [e, d, s, l2, l1, l0, q2, q1, q0, …]
  .let_ "h" (.add64 (v# 2) (v# 6)) <|
  .let_ "d2" (.sub64 (v# 0) (v# 3)) <|
  .let_ "e2" (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 8) (v# 0))) <|
  -- [e2, d2, h, e, d, s, l2, l1, l0, …]
  .tcons (v# 2) (.tcons (.add64 (.add64 (v# 3) (v# 0)) (.add64 (.add64 (v# 8) (v# 7)) (v# 6))) .tnil)

/-- The main range, on `[ax, ux, x]`. -/
def mainIR (b : Bool) (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "x >= 1: psi(x); below, psi(x + 3) and the three poles. The row of y = x + o has the center c, z = x - (c - o).") <|
  .let_ "zero" (.f64 0) <|
  .let_ "three" (.f64 w3) <|
  .let_ "o" (.ite (.ult (.isub (v# 3) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 1) (v# 0)) <|
  .let_ "y" (.add64 (v# 5) (v# 0)) <|
  .let_ "r" (rowRMIR (.bits64 (v# 0))) <|
  -- [r, y, o, three, zero, ax, ux, x]
  .ite (.expect (.eq (v# 0) (.word 0x70#32)) false) (.ofBits64 (.word 0x7ff8000000000001#64)) <|
  .unpack (names := ["s", "l"]) (rowCallM T (.sub64 (v# 7) (.sub64 (rwIR T (v# 0) 12) (v# 2))) (v# 0)) <|
  -- [l, s, r, y, o, three, zero, ax, ux, x]
  .unpack (names := ["p", "pl"]) (.call (ps := [.f64]) (params := ["x"]) (if b then "digamma_poles" else "digamma_poles_nf") .hot (polesBody b) (.tcons (v# 9) .tnil)) <|
  -- [pl, p, l, s, r, y, o, three, zero, ax, ux, x]
  .let_ "P" (.ite (.ult (.isub (v# 10) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 8) (v# 1)) <|
  .let_ "Pl" (.ite (.ult (.isub (v# 11) (.word 0x3ff0000000000000#64)) (.word 0x4010000000000000#64)) (v# 9) (v# 1)) <|
  -- [Pl, P, pl, p, l, s, r, …]
  .note (.rem "The sum, by a TwoSum.") <|
  .let_ "h" (.add64 (v# 1) (v# 5)) <|
  .let_ "d" (.sub64 (v# 0) (v# 2)) <|
  .let_ "e" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0))) <|
  -- [e, d, h, Pl, P, pl, p, l, s, …]
  .let_ "H" (v# 2) <|
  .let_ "L" (.add64 (v# 1) (.add64 (v# 4) (v# 8))) <|
  .ite (.expect (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wS)) false)
    (.ofBits64 (.word 0x7ff8000000000001#64)) fixDDIR

/-- The program. -/
def anyFn (b : Bool) (T : List (BitVec 64)) : Fn1D := ⟨"mathri_digamma_p0a_any",
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "|x| not tiny, -2 < x < 16, but for the pole at -1.") <|
  .ite (.ult (.isub (v# 0) (.word (wLo b)))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word (wHi - wLo b)) (.word (0x4000000000000000#64 - wLo b))))
    (.ite (.expect (.eq (v# 1) (.word 0xbff0000000000000#64)) false) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
     mainIR b T) <|
  .ite (.ult (.isub (v# 1) (.word wL)) (.word (0x7ff0000000000000#64 - wL)))
    (.note (.rem "x >= 2^70: log x.") <|
     .let_ "a" (v# 2) <|
     lfCoreNIR true P N <| .let_ "h" (v# 2) <| .let_ "l" (v# 1) fixDDIR) <|
  .note (.rem "\nx <= -2^52, an integer, and -inf: NaN. Else undecided.") <|
  .ite (.ult (.isub (v# 1) (.word 0xc330000000000000#64)) (.word 0x3cc0000000000001#64))
    (.ofBits64 (.word 0x7ff8000000000000#64)) (.ofBits64 (.word 0x7ff8000000000001#64))⟩

end Mathri.Special.Digamma.F64.AnyMode
