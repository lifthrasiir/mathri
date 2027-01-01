/-
**The rounded binary64 `asin` and `acos` of every rounding mode, first on cells of `x²`**: the kernels of
`mathri_asin_cr` and `mathri_acos_cr` in round-to-nearest (`Mathri.Atan.Geo.crFn`, docs/atan.md, "asin and acos on
cells of x²"), on the same table, each operation in the caller's mode, and a rounding test for the errors of any
mode:

    e = fma(|L|, K1, |s|·K0)      (acos: fma(|L|, K1, K0))
    s + (L - e), if it is the same number as s + (L + e), else the double-double program (`asinCRFn`, `acosCRFn`)

Below the range of the table `asin` is `x + 2^-54·x`, and `acos` is `π/2 - x`, rounded.
-/
module

public import Mathri.Atan.F64.CR.GeoFn
public import Mathri.Atan.F64.CR.GeoAsinData
public import Mathri.Atan.F64.AnyMode.ArcSpec
public import Mathri.Atan.F64.AnyMode.AcosFn
public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn

@[expose] public section

namespace Mathri.Atan.Cell

open Mathri.IR Mathri.F64 Mathri.Atan.Geo Mathri.Atan.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- `K1 = 14.5·2^-53`, twice that of round-to-nearest. -/
def wK1 : ℕ := 0x3cdd000000000000

section
variable {Γ : List Ty}

/-- The test on `s` and `L`, around `x`. -/
def tryMIR (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String) : Exp Γ .f64 :=
  -- [e, …], [lb, e, …], [ub, lb, e, …]
  .note (.rem "\nRounding test: lb and ub are s + L moved down and up by more than its error, a multiple of |L|
      and a small part of |s| (acos: a constant). If they differ, take the slow path.") <|
  .let_ "e" (.fma64 (absIR (.var L)) (.f64 wK1)
      (if co then .f64 wK0c else .mul64 (absIR (.var s)) (.f64 wK0)))
  (.let_ "lb" (.add64 (.var s.succ) (.sub64 (.var L.succ) (v# 0)))
  (.let_ "ub" (.add64 (.var s.succ.succ) (.add64 (.var L.succ.succ) (v# 1)))
  (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
    (v# 1) (slow.cold cold (.var x.succ.succ.succ)))))

end

/-- The kernel and its test. -/
def kerMIR (co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  match co with
  | false => kerIR true (cols9 T U) ops9
    (tryMIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold)
  | true => kerIR true (cols9 T U) ops9c
    (tryMIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold)

/-- `e` for `|x| < lo'`, tested for first, the cells for `|x|` in `[lo, hi)`, and `slow`. -/
def cellFn (co : Bool) (lo hi lo' : BitVec 64) (e : Exp [.f64] .f64) (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "In any rounding mode, rounded, or NaN (undecided): a sum below the range of the table, the polynomial
      of the cell inside it, and elsewhere the slow path.") <|
   .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo')) e
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (hi - lo))) true) (kerMIR co CR.GeoAsinData.T CR.GeoAsinData.U slow cold) (slow.cold cold (v# 0)))⟩

/-- `2^-54`. -/
def wTiny54 : ℕ := 0x3c90000000000000

/-- `x + 2^-54·x` in one rounding: what `asin x` rounds to below `2^-27` in the directed modes, subnormal `x` and `±0`
included. -/
def tinyIR : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-27: asin x is beyond x by less than half an ulp: x or its neighbour, as the mode rounds (and x \
      for a zero).")
    (.fma64 (v# 0) (.f64 wTiny54) (v# 0))

/-- `asin`. -/
def asinCellFn (name : String) : Fn1D :=
  cellFn false wLoS wHiS wAmLo tinyIR (asinCRFn "mathri_asin_dd_any")
    "asin_dd_any" name

/-- `asin` for the SPMD versions, whose lanes would load a row each: the double-double program, and `tinyIR`. -/
def asinVFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAmLo)) false) tinyIR
    (asinCRFn name).body⟩

/-- `π/2` from its two parts in one rounding: what `acos x` rounds to below `2^-55` in the directed modes. -/
def acosTinyM : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-55: acos x lies between the same two neighbours as pi/2.") (.add64 (.f64 wPI2h) (.f64 wPI2l))

/-- `acos`. -/
def acosCellFn (name : String) : Fn1D :=
  cellFn true wLoC wHiS wLoC acosTinyM (acosCRFn "mathri_acos_dd_any") "acos_dd_any" name

end Mathri.Atan.Cell
