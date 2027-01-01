/-
The checks of a row of `erfc` for the kernel in every mode, with FMA (`f`) or without (`Mathri.Erf.rowKerM`), as
`Mathri.Erf.nfRowOK` for `erf`: the function is `1 + σ·erf (j/16 + z)`, `σ = -1` for `x ≥ 0`, `σ = 1` for
`x < 0`.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Check
public import Mathri.Erfc.F64.Row.Spec

@[expose] public section

namespace Mathri.Erfc

open Mathri.Erf Mathri.Real Mathri.F64 Mathri.IR

/-- The check of a row of a cell of `1 + σ·erf`. -/
def nfcRowOK (f : Bool) (σ : ℚ) (ws : List ℕ) (wc : ℕ) (s0 eP : ℚ) : Bool :=
  decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) && isFinW wc &&
    decide (1 ≤ dq wc) && decide (dq wc ≤ 7 / 6) && decide (0 ≤ nfB wc) && decide (nfW wc ≤ 1 / 2 ^ 55) &&
    match nfKerB f rowCfg rowZ rowZ ws 0 with
    | none => false
    | some (Er, Lm) =>
      let lo := |1 + σ * s0| - pabs (rowPoly ws) (1 / 32) - eP
      decide (1 / 2 ^ 20 ≤ lo) &&
        decide ((Er : ℚ) / 2 ^ 256 + |dq (ws.getD 10 0) + dq (ws.getD 11 0) - (1 + σ * s0)| + eP ≤
          nfB wc * lo) &&
        decide ((Lm : ℚ) / 2 ^ 256 ≤ lo / 4000)

/-- The check of the rows, for `x ≥ 0` and for `x < 0`. -/
structure NfcRowsOK (f : Bool) (T : List (BitVec 64)) : Prop where
  pos : ∀ j : ℕ, j < 33 → ∃ C : RowC,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    nfcRowOK f (-1) (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP = true
  neg : ∀ j : ℕ, j < 96 → ∃ C : RowC,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32)) C = true ∧
    nfcRowOK f 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32))
      (rwAt T (BitVec.ofNat 32 j <<< 4 + 3#32) 12) C.s0 C.eP = true

end Mathri.Erfc
