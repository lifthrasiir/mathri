/-
The first stage of `asinpi_cr` and `acospi_cr` (`Mathri.Atan.asinRkK`, `acosRkK` on the table over `π`)
for the interval versions. Its error is relative to the multiplier `M` of the row's polynomial (`a`
below `1/2`, `√(2·(1 - a))` from there on), not to the result, and so is the margin of the test: with
`h` half a unit of `s`, less a 2^12th part, and `mm ≈ M`,

    w = fma(mm, -c, h),  lo = s + (L - w),  hi = s + (L + w)

`RowNear s L mm f` (`Mathri.Atanpi.F64.IN.RowShell`) states the bounds (`asinpi_near`, `acospi_near`); `rowNear_encl`: the ends enclose
`f` strictly when they pass the neighbour test.
-/
module

public import Mathri.Atan.F64.CR.RowFn
public import Mathri.Atanpi.F64.CR.RowGen
public import Mathri.Atanpi.Spec64
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
public import Mathri.Atanpi.F64.IN.RowShell
import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.FnEval
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The kernels with their multipliers -/

/-- The multiplier, on `a = |x|`. -/
def rowM (a : Binary64) : Binary64 := if rkLo a = true then a else rkM a

section
variable {Γ : List Ty}

/-- `asinRkK` with the sign of `x` and the multiplier, on `[a, |x|'s word, x's word, …]`. -/
def asinRowIR (W : RkW) : Exp (.f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  rkSqrtIR
  -- [nm, ml0, m0, q, oma, a]
  (.let_ "nm" (.neg64 (v# 1))
  -- [nl, nm, ml0, m0, q, oma, a]
  (.let_ "nl" (.neg64 (v# 1))
  -- [u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "u" (.ite (.lt64 (v# 6) (.f64 Atan.wHalf64)) (v# 6) (v# 5))
  -- [v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "v" (.ite (.lt64 (v# 7) (.f64 Atan.wHalf64)) (v# 7) (.f64 Atan.wHalf64))
  -- [m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "m" (.ite (.lt64 (v# 8) (.f64 Atan.wHalf64)) (v# 8) (v# 3))
  -- [ml, m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ "ml" (.ite (.lt64 (v# 9) (.f64 Atan.wHalf64)) (.f64 wZero64) (v# 3))
  -- [C, ml, m, v, u, nl, nm, …, a]
  (.let_ "C" (.ite (.lt64 (v# 10) (.f64 Atan.wHalf64)) (.f64 wZero64) (.f64 W.wCh))
  -- [Cl, C, ml, m, v, u, nl, nm, …, a]
  (.let_ "Cl" (.ite (.lt64 (v# 11) (.f64 Atan.wHalf64)) (.f64 wZero64) (.f64 W.wCl))
  -- [L, s, Cl, C, ml, m, v, u, nl, nm, ml0, m0, q, oma, a, ax, ux]
  (.unpack (names := ["s", "L"]) (rkKerIR W.T)
    (.tcons (a64SgnIR (v# 1) (v# 16)) (.tcons (a64SgnIR (v# 0) (v# 16))
      (.tcons (.ite (.lt64 (v# 14) (.f64 Atan.wHalf64)) (v# 14) (v# 11)) .tnil))))))))))))

/-- `acosRkK` with the multiplier, on `[a, x, …]`. -/
def acosRowIR (W : RkW) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  rkSqrtIR
  -- [nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm0" (.neg64 (v# 1))
  -- [nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl0" (.neg64 (v# 1))
  -- [nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nx" (.neg64 (v# 7))
  -- [nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nm" (.ite (.lt64 (v# 8) (.f64 wZero64)) (v# 2) (v# 4))
  -- [nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "nl" (.ite (.lt64 (v# 9) (.f64 wZero64)) (v# 2) (v# 4))
  -- [hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "hC" (.ite (.lt64 (v# 10) (.f64 wZero64)) (.f64 W.wDh) (.f64 wZero64))
  -- [hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "hCl" (.ite (.lt64 (v# 11) (.f64 wZero64)) (.f64 W.wDl) (.f64 wZero64))
  -- [u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "u" (.ite (.lt64 (v# 11) (.f64 Atan.wHalf64)) (v# 11) (v# 10))
  -- [v, u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ "v" (.ite (.lt64 (v# 12) (.f64 Atan.wHalf64)) (v# 12) (.f64 Atan.wHalf64))
  -- [m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "m" (.ite (.lt64 (v# 13) (.f64 Atan.wHalf64)) (v# 6) (v# 5))
  -- [ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "ml" (.ite (.lt64 (v# 14) (.f64 Atan.wHalf64)) (.f64 wZero64) (v# 5))
  -- [C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "C" (.ite (.lt64 (v# 15) (.f64 Atan.wHalf64)) (.f64 W.wCh) (v# 5))
  -- [Cl, C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ "Cl" (.ite (.lt64 (v# 16) (.f64 Atan.wHalf64)) (.f64 W.wCl) (v# 5))
  -- [L, s, Cl, C, ml, m, v, u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.unpack (names := ["s", "L"]) (rkKerIR W.T)
    (.tcons (v# 1) (.tcons (v# 0)
      (.tcons (.ite (.lt64 (v# 19) (.f64 Atan.wHalf64)) (v# 19) (v# 16)) .tnil)))))))))))))))))

theorem asinRowIR_eval (W : RkW) (a x : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (asinRowIR W).evalP a64XPool (.cons a (.cons ax (.cons (bits64 x) ρ))) =
      (a64Sgn (asinRkK W a).1 x, a64Sgn (asinRkK W a).2 x, rowM a, ()) := by
  unfold asinRowIR asinRkK rowM rkLo
  rw [rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]
  rfl

theorem acosRowIR_eval (W : RkW) (a x : Binary64) (ρ : Env Γ) :
    (acosRowIR W).evalP a64XPool (.cons a (.cons x ρ)) =
      ((acosRkK W a x).1, (acosRkK W a x).2, rowM a, ()) := by
  unfold acosRowIR acosRkK rowM rkLo
  rw [rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]
  rfl

end

end Mathri.Atanpi
