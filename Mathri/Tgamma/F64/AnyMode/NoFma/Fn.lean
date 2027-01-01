/-
The quick kernel of the binary64 `tgamma` (`Mathri.Tgamma.F64.Quick`) without FMA in the caller's
rounding mode, on `-1.59 < x < 2.4`: the reduction rounds `x` to 1/32 with a shifter of unit `2^-40`,
so that `|z| ≤ 1/64` in every mode (else NaN), then the cell, the quotient and a Fast2Sum. From the
double-double `(q, o)` and the width `E` of the row, three ends: `zivIR` (`_cr`), `fixIR` (`_pN`) and
`endsIR` (`_in`), each NaN where undecided or out of the domain. Before the kernel, `armIR` answers the
two common classes outside it: `|x| < 2^-110` by `1/x`, and `x ≥ 256` by the overflow.
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Lgamma.F64.QuickData
public import Mathri.F64.ModeEnds
public import Mathri.F64.TwoProdM

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
open Mathri.Lgamma.F64.QuickData (tgT)

/-! ## The program -/

/-- `1.5·2^12`. -/
def wM12 : ℕ := 0x40b8000000000000

/-- The word of `x + 1.5·2^12` at which the index is `0`. -/
def wJ : ℕ := wM12 - 2 ^ 34 - 51 * 2 ^ 35

/-- The variables where the ends are taken: `E`, `o`, `q`, …, and `x` last. -/
abbrev ECtx : List Ty :=
  [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64,
    .f64, .f64]

/-- The kernel: `e` on `[E, o, q, …]` in the domain, `no` out of it. -/
def kerIR {τ : Ty} (e : Exp ECtx τ) (no : (Γ : List Ty) → Exp Γ τ) : Exp [.f64] τ :=
  .note (.rem "-1.59 < x < 2.4, without a change of the rounding mode: j numbers the cell from -51/32") <|
  .note (.rem "on, rounded in integers from x + 1.5*2^12 (unit 2^-40).") <|
  -- [s, x]; [j, s, x]
  .let_ "s" (.add64 (v# 0) (.f64 0x40b8000000000000)) <|
  .let_ "j" (.shr (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wJ))) 35) <|
  .ite (.ult (v# 0) (.word 128#64))
    -- [c, j, s, x]; [z, c, …]; [d1, z, …]; [x1, d1, …]; [d2, …]; [D, d2, x1, d1, z, c, j, s, x]
    (.let_ "c" (.sub64 (.ofBits64 (.iadd (v# 0) (.word (BitVec.ofNat 64 (wQ47 - 51)))))
        (.f64 wQ47)) <|
      .let_ "z" (.sub64 (v# 3) (v# 0)) <|
      .let_ "d1" (.ite (.ult (v# 2) (.word 64#64)) (v# 4) (.f64 0x3ff0000000000000)) <|
      .let_ "x1" (.add64 (v# 5) (.f64 0x3ff0000000000000)) <|
      .let_ "d2" (.ite (.ult (v# 4) (.word 32#64)) (v# 0) (.f64 0x3ff0000000000000)) <|
      .let_ "D" (.mul64 (v# 2) (v# 0)) <|
      .ite (.expect (.ite (.lt64 (absD (v# 4)) (.f64 0x3f90000000000000))
          (.ite (.lt64 (.f64 0x3c30000000000000) (absD (v# 0)))
              (.ult (.and (.bits64 (v# 8)) (.word 0x7fffffffffffffff#64))
                (.word 0x4010000000000000#64)) (.bconst false)) (.bconst false)) true)
        -- [r, D, …]; [Dl, r, …]; [l, h, …]; [o0, q0, …]; [o, q, …]; [E, o, q, …]
        (.note (.rem "r = the start of the cell's row, D + Dl = d1*d2 exactly, h + l the cell") <|
          .let_ "r" (.shl (.trunc (.iadd (v# 6) (.iadd
              (.ite (.ult (v# 6) (.word 64#64)) (.word 32#64) (.word 0#64))
              (.ite (.ult (v# 6) (.word 32#64)) (.word 32#64) (.word 0#64))))) 4) <|
          .let_ "Dl" (pdTPIR true (v# 4) (v# 2) (v# 1)) <|
          .unpack (names := ["h", "l"]) (qCellIR true "gam64_tg_qcell" tgT (v# 6) (v# 1)) <|
          .unpack (names := ["q0", "o0"]) (qDivIR true (v# 1) (v# 0) (v# 4) (v# 2)) <|
          .unpack (names := ["q", "o"]) (f2sIR (v# 1) (v# 0)) <|
          .let_ "E" (.mul64 (rowIR tgT (v# 7) 13) (.f64 0x4014000000000000)) <|
          e)
        (no _))
    (no _)

/-- NaN. -/
def nanIR (Γ : List Ty) : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)

def nan2IR (Γ : List Ty) : Exp Γ (.tup [.f64, .f64]) := .tcons (nanIR Γ) (.tcons (nanIR Γ) .tnil)

/-- The rounding test of `_cr`, on `[E, o, q]`. -/
def zivIR : Exp ECtx .f64 :=
  .note (.rem "\nRounding test: q + (o - w) and q + (o + w) are the same binary64, else undecided.") <|
  .let_ "w" (.mul64 (v# 2) (v# 0)) <|
  .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
  .let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
  .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1) (nanIR _)

/-- `fixDD`, on `[E, o, q]`. -/
def fixIR : Exp ECtx .f64 :=
  .note (.rem "\ny + 2*e with e the error of y = q + o: within an ulp in every rounding mode.") <|
  .let_ "y" (.add64 (v# 2) (v# 1)) <|
  .let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) <|
  .add64 (v# 1) (.add64 (v# 0) (v# 0))

/-- The ends of `_in`, on `[E, o, q]`. -/
def endsIR : Exp ECtx (.tup [.f64, .f64]) :=
  .note (.rem "\nRounding test, then on which side of lb the value lies, from d = what lb lacks of q + o.") <|
  .let_ "w" (.mul64 (v# 2) (v# 0)) <|
  .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
  .let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
  .let_ "d" (.add64 (.sub64 (v# 5) (v# 1)) (v# 4)) <|
  .ite (.expect (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
      (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.bconst false)) true)
    (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR))
    (nan2IR _)

/-! ## Outside the domain of the kernel

The two common classes of arguments spread evenly over their exponents. Below `2^-110`, but for a
power of two, `Γ(x)` lies between the two roundings of `1/x`, both at least `2` away from it. From
`256` on, `Γ(x)` overflows, as `MAX*MAX` does in every mode. -/

/-- A normal `|x| < 2^-110` that is no power of two, on `[x]`. -/
def tinyIR : Exp [.f64] .bool :=
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
        (.word 0x0010000000000000#64)) (.word 0x3900000000000000#64))
    (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
      (.bconst false) (.bconst true)) (.bconst false)

/-- `256 ≤ x < ∞`, on `[x]`. -/
def overIR : Exp [.f64] .bool :=
  .ult (.isub (.bits64 (v# 0)) (.word 0x4070000000000000#64)) (.word 0x3f80000000000000#64)

/-- `MAX*MAX`: the overflow of the mode. -/
def ovfIR : Exp [.f64] .f64 := .mul64 (.f64 0x7fefffffffffffff) (.f64 0x7fefffffffffffff)

def infIR : Exp [.f64] .f64 := .ofBits64 (.word 0x7ff0000000000000#64)

/-- `t` below `2^-110`, `o` from `256` on, else the kernel `k`. -/
def armIR {T : Ty} (t o k : Exp [.f64] T) : Exp [.f64] T :=
  .ite (.expect tinyIR false) t (.ite (.expect overIR false) o k)

/-- `x` where `armIR` takes `1/x`, else `1`: a lane of another class raises nothing here. -/
def denIR : Exp [.f64] .f64 := .ite tinyIR (v# 0) (.f64 0x3ff0000000000000)

/-- `1/x`. -/
def recIR : Exp [.f64] .f64 := .div64 (.f64 0x3ff0000000000000) denIR

/-- The `+∞` of `_pN`, which raises the overflow. -/
def pnOvIR : Exp [.f64] .f64 := .ite (.lt64 (.f64 0x3ff0000000000000) ovfIR) infIR (nanIR _)

/-- The two roundings of `1/x` in the mode, `a` and `0 - (-1/x)`, in order. (The C compiler may
fold a negation into the division, not a subtraction from zero.) -/
def recEndsIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "a" recIR <|
  .let_ "b" (.sub64 (.f64 0) (.div64 (.f64 0xbff0000000000000)
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
        (.word 0x0010000000000000#64)) (.word 0x3900000000000000#64)) (v# 1) (.f64 0x3ff0000000000000)))) <|
  .ite (.lt64 (v# 1) (v# 0)) (.tcons (v# 1) (.tcons (v# 0) .tnil))
    (.ite (.lt64 (v# 0) (v# 1)) (.tcons (v# 0) (.tcons (v# 1) .tnil)) (nan2IR _))

/-- `[MAX, ∞]`, which raises the overflow. -/
def ovEndsIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.lt64 (.f64 0x3ff0000000000000) ovfIR)
    (.tcons (.f64 0x7fefffffffffffff) (.tcons infIR .tnil)) (nan2IR _)

/-- `mathri_tgamma_cr` in the directed modes, without FMA. -/
def crFn : Fn1D := ⟨"mathri_tgamma_cr_any", armIR recIR ovfIR (kerIR zivIR nanIR)⟩

/-- `mathri_tgamma_pN` in the directed modes, without FMA. -/
def pnFn : Fn1D := ⟨"mathri_tgamma_pn_any", armIR recIR pnOvIR (kerIR fixIR nanIR)⟩

/-- "Undecided" where NaN is also a result (`Mathri.undW64`). -/
def undIR (Γ : List Ty) : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000001#64)

/-- `pnFn` with the arguments up to `-2^52`, all of them integers, `-∞` and NaN: NaN (`Mathri.TryModeN`). -/
def pnFnN : Fn1D := ⟨"mathri_tgamma_pn_any",
  .ite (.ult (.word 0xc32fffffffffffff#64) (.bits64 (v# 0)))
    (.note (.rem "x <= -2^52, an integer, or -inf.") (.flag .invalid (v# 0) (nanIR _)))
    (armIR recIR pnOvIR (kerIR fixIR undIR))⟩

/-- `mathri_tgamma_in` in the directed modes, without FMA. -/
def inFn : Fn1DI := ⟨"mathri_tgamma_in", armIR recEndsIR ovEndsIR (kerIR endsIR nan2IR)⟩

end Mathri.Tgamma.F64.AnyMode.NoFma
