/-
The binary64 `erf` kernel with FMA as MathriIR programs and models in the rounding mode `m`: the
FMA variant of `Mathri.Erf.e64KerM` (`e64KerMF`, `e64KerIRF`), with the head `hddF` and the tail
`tailF = fma(z, Q(z), c1l)`:

    cell path:   z = a - c_i (exact), then `hddF` with the tail `fma(z, Q_i(z), c1l)`, the sign of x
last     small path:  w = x·x, `hddF` with c0 = 0 and the tail `fma(w, S(w), c1l)`
-/
module

public import Mathri.Erf.F64.Fn
public import Mathri.Erf.F64.Fma.IR
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Exp10m1 (hornerFIR hornerFIR_evalM)

/-! ## The models -/

/-- The cell path on `ax`, before the sign, with FMA. -/
noncomputable def e64CellMF (m : Mode) (W : E64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  e64CellG hddF tailF m W ax

/-- The small path on `x`, with FMA. -/
noncomputable def e64SmallMF (m : Mode) (W : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  e64SmallG hddF tailF m W x

/-- The kernel on `2^-30 ≤ |x| < 95/16`, with the sign of `x`, with FMA. -/
noncomputable def e64KerMF (m : Mode) (W : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  e64KerG (e64SmallMF m W) (e64CellMF m W) x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The cell path with FMA, in the context `[ax, …]`. -/
def e64CellIRF (W : E64Words) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Cell path: z = |x| - center of the cell i") <|
  .let_ "i" e64IdxIR <|
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .note (.rem "erf x = c0 + c1h*z + z*T(z): the coefficients of cell i, with c0 = c0h + c0l") <|
  .let_ "c0h" (.ofBits64 (.table "" (W.T.getD 0 []) (v# 1))) <|
  .let_ "c0l" (.ofBits64 (.table "" (W.T.getD 1 []) (v# 2))) <|
  .let_ "c1h" (.ofBits64 (.table "" (W.T.getD 2 []) (v# 3))) <|
  .let_ "z" (v# 3) <|
  .let_ "r" (.fma64 (v# 0) (hornerFTIR (v# 0) (v# 5) (W.T.drop 4))
    (.ofBits64 (.table "" (W.T.getD 3 []) (v# 5)))) <|
  hddFIR

/-- The small path with FMA, in the context `[ax, ux, x, …]`. -/
def e64SmallIRF (W : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Small path: erf x = c1h*x + x*(c1l + w*S(w)) with w = x^2") <|
  .let_ "w" (.mul64 (v# 2) (v# 2)) <|
  .let_ "c0h" (.f64 0) <| .let_ "c0l" (.f64 0) <| .let_ "c1h" (.f64 (W.S.getD 0 0)) <|
  .let_ "z" (v# 6) <|
  .let_ "r" (.fma64 (v# 4) (hornerFIR (v# 4) (W.S.drop 2)) (.f64 (W.S.getD 1 0))) <|
  hddFIR

/-- The kernel with FMA, in the context `[ax, ux, x, …]`. -/
def e64KerIRF (W : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  e64KerIRG (e64SmallIRF W) (e64CellIRF W)

end

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}

theorem e64CellIRF_evalM (W : E64Words) (ax : BitVec 64) (ρ : Env Γ) :
    (e64CellIRF W).evalM m pool (.cons ax ρ) =
      ((e64CellMF m W ax).1, (e64CellMF m W ax).2, ()) := by
  simp only [e64CellIRF, e64IdxIR, Exp.evalM, Env.get, hornerFTIR_evalM, hddFIR_evalM]
  rfl

theorem e64SmallIRF_evalM (W : E64Words) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (e64SmallIRF W).evalM m pool (.cons ax (.cons ux (.cons x ρ))) =
      ((e64SmallMF m W x).1, (e64SmallMF m W x).2, ()) := by
  simp only [e64SmallIRF, Exp.evalM, Env.get, hornerFIR_evalM, hddFIR_evalM]
  rfl

theorem e64KerIRF_evalM (W : E64Words) (x : Binary64) :
    (e64KerIRF (Γ := []) W).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((e64KerMF m W x).1, (e64KerMF m W x).2, ()) :=
  e64KerIRG_evalM (sm := e64SmallMF m W) (ce := e64CellMF m W) m pool x
    (e64SmallIRF_evalM m pool W (bits64 x &&& 0x7fffffffffffffff#64) (bits64 x) x .nil)
    (e64CellIRF_evalM (Γ := [.u64, .f64]) m pool W (bits64 x &&& 0x7fffffffffffffff#64)
      (.cons (bits64 x) (.cons x .nil)))

end

end Mathri.Erf
