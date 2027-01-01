/-
The checks of a row of `erf` for the kernel in every mode, with FMA (`f`) or without (`Mathri.Erf.rowKerM`): the bounds of
`Mathri.IR.SL.absRunM` against the width of the programs' test, `(C - 1)·nfEk + nfE0`.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Ker
public import Mathri.Erf.F64.AnyMode.NoFma.Fn
public import Mathri.Erf.F64.Row.Zero

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR

/-- The bounds of the second word of a kernel's result: its error and size. -/
def nfKerR (p : ℕ) : Option (List SL.AV) → Option (ℕ × ℕ)
  | some (l :: _ :: _) => if l.p = p then some (l.e, l.m + l.e) else none
  | _ => none

/-- The bounds `(Er, Lm)` of the kernel's error and second word, in units of `ρ^p·2^-256`. -/
def nfKerB (f : Bool) (c : SL.Cfg) (za zsa : SL.AV) (ws : List ℕ) (p : ℕ) : Option (ℕ × ℕ) :=
  match ws.reverse.mapM SL.cst with
  | none => none
  | some as => nfKerR p (SL.absRunM c (rowOpsB f) (zsa :: za :: as))

/-- The exact factor of the width of the row with the constant `wc`. -/
def nfW (wc : ℕ) : ℚ := (dq wc - 1) * dq nfEk + dq nfE0

/-- The error the test of that width allows. -/
def nfB (wc : ℕ) : ℚ := nfW wc * 997 / 1000 - 36 / 2 ^ 69

/-- The check of a row of a cell. -/
def nfRowOK (f : Bool) (ws : List ℕ) (wc : ℕ) (s0 eP : ℚ) : Bool :=
  decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) && isFinW wc &&
    decide (1 ≤ dq wc) && decide (dq wc ≤ 7 / 6) && decide (0 ≤ nfB wc) && decide (nfW wc ≤ 1 / 2 ^ 55) &&
    match nfKerB f rowCfg rowZ rowZ ws 0 with
    | none => false
    | some (Er, Lm) =>
      let lo := |s0| - pabs (rowPoly ws) (1 / 32) - eP
      decide (1 / 2 ^ 20 ≤ lo) &&
        decide ((Er : ℚ) / 2 ^ 256 + |dq (ws.getD 10 0) + dq (ws.getD 11 0) - s0| + eP ≤ nfB wc * lo) &&
        decide ((Lm : ℚ) / 2 ^ 256 ≤ lo / 2 ^ 48)

/-- The check of the row at zero. -/
def nfZeroOK (f : Bool) (ws : List ℕ) (wc N n m : ℕ) (e₁ : ℚ) : Bool :=
  decide (ws.length = 12) && rowFin ws && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) && isFinW wc &&
    decide (0 < m) && ([2, 4, 6, 8, 10, 11].all fun i => decide (dq (ws.getD i 0) = 0)) &&
    decide (1 ≤ dq wc) && decide (dq wc ≤ 7 / 6) && decide (0 ≤ nfB wc) && decide (nfW wc ≤ 1 / 2 ^ 55) &&
    decide (erfSmallErr (zeroPoly ws) (1 / 1024) N n m ≤ e₁) &&
    match nfKerB f zeroCfg zeroZ zeroZ ws 1 with
    | none => false
    | some (Er, Lm) =>
      let lo := (zeroPoly ws).headD 0 - pabs (0 :: (zeroPoly ws).tail) (1 / 1024) - e₁
      decide (1 ≤ lo) && decide ((Er : ℚ) / 2 ^ 256 + e₁ ≤ nfB wc * lo) &&
        decide ((Lm : ℚ) / 2 ^ 256 ≤ lo / 2 ^ 48)

end Mathri.Erf
