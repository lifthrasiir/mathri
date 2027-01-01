/-
The kernel for a parameter below 8 with its start, the table and fraction 1: `ker1_ok`.
-/
module

public import Mathri.Special.BetaincReg.F64.Ker1
public import Mathri.Special.BetaincReg.F64.Frac1P
import Mathri.Special.BetaincReg.F64.Frac1

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats

/-- The start of the recurrence: the table below `R = 6.95`, fraction 1 from there on. -/
def kSt (b : Bool) : StF := stK b fun β _ a _ yA x _ => fr1P b β a x yA

/-- **The kernel**, one parameter below 8, or both. -/
theorem ker1_ok (b : Bool) {bo : Bool} {a B : Binary64} {y x : Pair} {X : ℝ} (h : KRaw bo a B y x X) :
    KOK1 (!bo) (ker1 b bo (kSt b) a B y x) (kV bo (ker1 b bo (kSt b) a B y x).2.2.2 a B (val a + if bo then 8 else 0) X) :=
  (ker1_spec (stK_ok b (fr1_on b)) h).1

/-- What its paths give beyond that. -/
theorem ker1_ext (b : Bool) {bo : Bool} {a B : Binary64} {y x : Pair} {X : ℝ} (h : KRaw bo a B y x X) :
    KE (1 / 2 ^ 1490) (43 / 10) (1 / 2 ^ 29) bo (ker1 b bo (kSt b) a B y x) a B (val a + if bo then 8 else 0) X :=
  (ker1_spec (stK_ok b (fr1_on b)) h).2

end Mathri.Special.BetaincReg.F64
