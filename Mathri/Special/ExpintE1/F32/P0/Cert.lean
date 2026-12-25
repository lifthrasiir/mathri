/-
The checks on rationals behind the kernel of the binary32 `expint_e1` (`Mathri.Special.ExpintE1.valF`): the
constants, the series against the coefficients `Q`, the value of `-γ`, and the residual of `P`.
-/
module

public import Mathri.Special.ExpintE1.Real
public import Mathri.Special.ExpintE1.F32.P0.Fn
public import Mathri.Special.Dawson.F32.Poly
public import FloatLib.Numerics.Enclosure.Elementary.Image

@[expose] public section

namespace Mathri.Special.ExpintE1

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerE)
open Mathri.Erf (dq isFinW)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson (pvQ)
open Mathri.Special.Shi (farOK)
open Mathri.Special.ExpintE1.F32.P0.Data (P Q wG)

/-- `P` as rationals. -/
def Pq : List ℚ := P.map dq

/-- The series over `x`, in `x/8`: 160 terms. -/
def serT : List ℚ := (List.range 160).map fun k => einC k * 8 ^ k

theorem Q_ok : Q.all isFinW = true ∧ (Q.map dq).all (fun q => decide (|q| ≤ 8)) = true ∧
    hornerE (1 / 2) (Q.map dq) ≤ 1 / 2 ^ 45 ∧ pvL (1 / 2) (Q.map dq) ≤ 64 ∧
    pabs (Q.map dq) (1 / 2) ≤ 16 ∧
    pabs (padd (Q.map dq) (psmul (-1) serT)) (1 / 2) ≤ 1 / 2 ^ 41 := by decide +kernel

theorem P_ok : farOK wK wC P = true := by decide +kernel

/-- **The residual of `P`.** -/
theorem P_res : pbnd (farRes Pq) (-(7 / 16)) (7 / (8 * (64 : ℕ))) 64 ≤ 7 / 2 * (1 / 2 ^ 30) := by
  decide +kernel

theorem P_abs : pabs Pq (7 / 16) ≤ 8 := by decide +kernel

/-- `P` stays above `3/4`. -/
theorem P_low : pbnd (padd Pq [-(7 / 8)]) (-(7 / 16)) (7 / (8 * (8 : ℕ))) 8 ≤ 1 / 8 := by
  decide +kernel

/-- `Σ_k` of the series at `32`. -/
def ser32 : ℚ := pvQ ((List.range 160).map fun k => einC k * 32) 32

/-- `Γ` against `ln 32` and the series at `32`. -/
theorem G_ok : isFinW wG = true ∧ |dq wG| ≤ 1 ∧
    dq wG - 1 / 2 ^ 48 ≤ 5 * (Enclosure.log 2 80).lo - ser32 ∧
    5 * (Enclosure.log 2 80).hi - ser32 ≤ dq wG + 1 / 2 ^ 48 := by decide +kernel

end Mathri.Special.ExpintE1
