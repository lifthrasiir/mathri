/-
The kernels of `mathri_{sin,cos,tan}pif_p0_row`, `_p11` and `_p10`, which run in round-to-nearest alone
(`Mathri.Pi.RowLow`), for the shell of `Mathri.Pi.F32.AnyRow.Fn`.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Sin.Row (cf)
open Mathri.Tan.Row (ct)

/-- `Mathri.Pi.k2` and `k1T` in the mode `m`. -/
def k2M (m : Mode) (i : BitVec 32) (r : Binary64) : Binary64 :=
  fma64M m (fma64M m (cf i 2#32) r (cf i 1#32)) r (cf i 0#32)
def k1TM (m : Mode) (i : BitVec 32) (r : Binary64) : Binary64 :=
  div64M m (fma64M m (ct i 1#32) r (ct i 0#32)) (fma64M m (ct i 257#32) r (ct i 256#32))

def kSin3 : Ker := ⟨k3IR, k3M, fun _ _ _ _ => rfl⟩
def kTanQ : Ker := ⟨k0TIR, k0TM, fun _ _ _ _ => rfl⟩
def kSin2 : Ker := ⟨k2IR, k2M, fun _ _ _ _ => rfl⟩
def kTan1 : Ker := ⟨k1TIR, k1TM, fun _ _ _ _ => rfl⟩

/-- A program of the shell in round-to-nearest. -/
theorem lowRow_run (name : String) (fn : PiFn) (d : Rd) (k : Ker) (p0 : Bool) (exc : Option Exc) (hi : BitVec 32)
    (g : Fn1) (cold : String) :
    (Fn1.mk name (arIR fn d k p0 exc hi g cold)).run = arG fn d k p0 exc hi .nearest g.run := by
  funext x
  rw [← Fn1.runM_nearest, ← funext g.runM_nearest]
  exact arIR_evalM .nearest g cold fn d k p0 exc hi x

end Mathri.Pi.AnyRow
