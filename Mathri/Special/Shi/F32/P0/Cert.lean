/-
The checks on rationals behind the kernel of the binary32 `shi` (`Mathri.Special.Shi.valM`): the constants, the
series against the coefficients `S`, the residual of `P`, its value at `12`, and the ends of the range.
-/
module

public import Mathri.Special.Shi.Real
public import Mathri.Special.Shi.F32.P0.Fn
public import Mathri.Special.Dawson.F32.Poly
public import FloatLib.Numerics.Enclosure.Elementary.LogAddExp

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerE)
open Mathri.Erf (dq isFinW)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson (pvQ)
open Mathri.Special.Shi.F32.P0.Data (S P)

/-- `P` as rationals. -/
def Pq : List ℚ := P.map dq

/-- `Shi(x)/x` in `w = x²/512`, over `2^18`: 32 terms. -/
def serW : List ℚ := (List.range 32).map fun k => serC k * 512 ^ k / 2 ^ 18

theorem S_ok : S.all isFinW = true ∧ (S.map dq).all (fun q => decide (|q| ≤ 8)) = true ∧
    hornerE (19 / 64) (S.map dq) ≤ 1 / 2 ^ 50 ∧ pvL (19 / 64) (S.map dq) ≤ 1 ∧
    pabs (S.map dq) (19 / 64) ≤ 1 / 2 ∧
    pabs (padd (S.map dq) (psmul (-1) serW)) (19 / 64) ≤ 1 / 2 ^ 50 := by decide +kernel

theorem P_ok : farOK w12 wC P = true := by decide +kernel

/-- **The residual of `P`.** -/
theorem P_res : pbnd (farRes Pq (1 / 2) (9 / 16)) (-(7 / 16)) (7 / (8 * (64 : ℕ))) 64 ≤
    11 * (1 / 2 ^ 28) - 1 / 2 ^ 31 := by decide +kernel

/-- `12·Σ_k` of the series at `12`. -/
def ser12 : ℚ := pvQ ((List.range 40).map fun k => serC k * 12) 144

/-- The value at `12`, against `e^-12`. -/
theorem P_base :
    pvQ Pq (7 / 16) / 12 ≤ ser12 * (Enclosure.expNeg 12 80).lo + 1 / 2 ^ 33 ∧
    ser12 * (Enclosure.expNeg 12 80).hi ≤ pvQ Pq (7 / 16) / 12 + 1 / 2 ^ 33 ∧
    12 / 2 ^ 40 * (Enclosure.expNeg 12 80).hi ≤ 1 / 2 ^ 40 := by decide +kernel

/-- `Shi ≥ 2^128` from `12313941/2^17` on. -/
theorem P_over : 2 ^ 128 * (Enclosure.expNeg (12313941 / 131072) 220).hi ≤
    (pvQ Pq (12 / (12313941 / 131072) - 9 / 16) - 1 / 2 ^ 28) / (12313941 / 131072) := by
  decide +kernel

/-- `Shi` stays below the largest binary32 up to `12313940/2^17`. -/
theorem P_under : (1 + 1 / 2 ^ 25) *
      ((pvQ Pq (12 / (12313940 / 131072) - 9 / 16) + 1 / 2 ^ 28) / (12313940 / 131072)) ≤
    16777215 * 2 ^ 104 * (Enclosure.expNeg (12313940 / 131072) 220).lo := by
  decide +kernel

/-- `P` stays above `3/8` on the range. -/
theorem P_low : pbnd (padd Pq [-(1 / 2)]) (-(7 / 16)) (7 / (8 * (8 : ℕ))) 8 ≤ 1 / 8 := by
  decide +kernel

end Mathri.Special.Shi
