/-
The checks on rationals behind the kernels of the binary32 `expint` (`Mathri.Special.Expint.posM`): the constants,
the series against the coefficients `S`, the constant `γ`, the zero of `Ei` and the residual of `R`, the
residual of `P` and its value at `12`, and the ends of the range.
-/
module

public import Mathri.Special.Expint.Real
public import Mathri.Special.Expint.F32.P0.Fn
public import Mathri.Special.Dawson.F32.Poly
public import FloatLib.Numerics.Enclosure.Elementary.LogAddExp

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerE)
open Mathri.Erf (dq isFinW)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson (pvQ)
open Mathri.Special.Shi (farOK farRes)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)

/-- `P` and `R` as rationals. -/
def Pq : List ℚ := P.map dq
def Rq : List ℚ := R.map dq

/-- The zero of `Ei`, as the program has it. -/
def zq : ℚ := dq wZH + dq wZL

/-- The series over `x`, in `x/32`, over `2^30`: 60 terms. -/
def serT : List ℚ := (List.range 60).map fun k => binC k * 32 ^ k / 2 ^ 30

theorem S_ok : S.all isFinW = true ∧ (S.map dq).all (fun q => decide (|q| ≤ 8)) = true ∧
    hornerE (3 / 8) (S.map dq) ≤ 1 / 2 ^ 61 ∧ pabs (S.map dq) (3 / 8) ≤ 1 / 2 ^ 19 ∧
    pabs (padd (S.map dq) (psmul (-1) serT)) (3 / 8) ≤ 1 / 2 ^ 61 := by decide +kernel

theorem P_ok : farOK w12 wC P = true := by decide +kernel

/-- **The residual of `P`.** -/
theorem P_res : pbnd (farRes Pq 1 (9 / 16)) (-(7 / 16)) (7 / (8 * (64 : ℕ))) 64 ≤
    11 * (1 / 2 ^ 28) := by decide +kernel

/-- `P` stays above `3/4`. -/
theorem P_low : pbnd (padd Pq [-1]) (-(7 / 16)) (7 / (8 * (8 : ℕ))) 8 ≤ 1 / 4 := by
  decide +kernel

/-- `Σ_{k<n} binC k·s^(k+1)`. -/
def binS (n : ℕ) (s : ℚ) : ℚ := s * pvQ ((List.range n).map binC) s

/-- Bounds of the constant `cR`, from `48`. -/
def cLo : ℚ := (Enclosure.log 48 90).lo + binS 220 (-48) - 1 / 2 ^ 66
def cHi : ℚ := (Enclosure.log 48 90).hi + binS 220 (-48) + 1 / 2 ^ 66

/-- `Γ` is close to `-cR`. -/
theorem G_ok : isFinW wG = true ∧ |dq wG| ≤ 1 ∧ dq wG - 1 / 2 ^ 50 ≤ -cHi ∧
    -cLo ≤ dq wG + 1 / 2 ^ 50 := by decide +kernel

/-- `Ei` at `zq`. -/
theorem Z_ok : isFinW wZH = true ∧ isFinW wZL = true ∧
    -(1 / 2 ^ 58) ≤ (Enclosure.log zq 90).lo + binS 30 zq - 1 / 2 ^ 60 - cHi ∧
    (Enclosure.log zq 90).hi + binS 30 zq + 1 / 2 ^ 60 - cLo ≤ 1 / 2 ^ 58 := by decide +kernel

/-- `e^x` in `t = 4x - 3/2`, `x = 3/8 + t/4`: `e^(3/8)` from the series of 20 terms. -/
def expT : List ℚ :=
  pshift ((List.range 20).map fun k => 1 / ((k.factorial : ℚ) * 4 ^ k)) (3 / 2)

/-- **The residual of `R`.** -/
theorem R_res : pbnd (zeroRes Rq expT zq) (-(1 / 2)) (1 / 16) 16 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 28 / 4 := by
  decide +kernel

theorem R_ok : R.all isFinW = true ∧ (R.map dq).all (fun q => decide (|q| ≤ 8)) = true ∧
    hornerE (1 / 2) (R.map dq) ≤ 1 / 2 ^ 48 ∧ pabs (R.map dq) (1 / 2) ≤ 8 := by decide +kernel

/-- The constants around the zero. -/
theorem Z_grid : dq wZH * 2 ^ 30 = 399976787 ∧ |dq wZL| ≤ 1 / 2 ^ 31 ∧
    12499274 / 2 ^ 25 + 1 / 2 ^ 27 ≤ zq ∧ zq ≤ 12499275 / 2 ^ 25 - 1 / 2 ^ 27 := by decide +kernel

/-- The value at `12`, against `e^-12`. -/
theorem P_base :
    pvQ Pq (7 / 16) / 12 ≤
      ((Enclosure.log 12 80).lo + binS 60 12 - cHi) * (Enclosure.expNeg 12 80).lo + 1 / 2 ^ 33 ∧
    ((Enclosure.log 12 80).hi + binS 60 12 - cLo) * (Enclosure.expNeg 12 80).hi ≤
      pvQ Pq (7 / 16) / 12 + 1 / 2 ^ 33 ∧
    0 ≤ (Enclosure.log 12 80).lo + binS 60 12 - cHi ∧
    12 / 2 ^ 40 * (Enclosure.expNeg 12 80).hi ≤ 1 / 2 ^ 40 := by decide +kernel

/-- `Ei ≥ 2^128` from `12222096/2^17` on. -/
theorem P_over : 2 ^ 128 * (Enclosure.expNeg (12222096 / 131072) 220).hi ≤
    (pvQ Pq (12 / (12222096 / 131072) - 9 / 16) - 1 / 2 ^ 28) / (12222096 / 131072) := by
  decide +kernel

/-- `Ei` stays below the largest binary32 up to `12222095/2^17`. -/
theorem P_under : (1 + 1 / 2 ^ 25) *
      ((pvQ Pq (12 / (12222095 / 131072) - 9 / 16) + 1 / 2 ^ 28) / (12222095 / 131072)) ≤
    16777215 * 2 ^ 104 * (Enclosure.expNeg (12222095 / 131072) 220).lo := by
  decide +kernel

end Mathri.Special.Expint
