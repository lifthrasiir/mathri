/-
The binary64 `atanpi_in` with FMA in every rounding mode (`atpInFn_spec`): the shell of
`Mathri.Atanpi.F64.AnyMode.NoFma.In` on the double-double `atpHL`. The FMA build runs it outside
round-to-nearest, where `mathri_atanpi_in` would change the mode.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.In
public import Mathri.Atanpi.Promise
public import Mathri.Promise.AnyModeIn
import all Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.Atanpi.F64.AnyMode.NoFma.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `atpHL`, on `[ax, ux, x]`. -/
def atpHLIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) := amHLCall (v# 2) ivMulIR

theorem atpHLIR_evalM (m : Mode) (x : Binary64) :
    atpHLIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((atpHL m x).1, (atpHL m x).2, ()) := by
  unfold atpHLIR env3
  rw [amHLCall_evalM]
  simp only [Exp.evalM, Env.get, ivMulIR_evalM, atpHL]

/-- The program. -/
def atpInFn (name : String) : Fn1DI := anpInFnOf atpHLIR name

/-- **`atanpi_in` with FMA in the mode `m`** (axiom `Mathri.TMD.atanpi_in_tmd`). -/
theorem atpInFn_spec (name : String) (m : Mode) : AtanpiSpec64In ((atpInFn name).runM m) := by
  refine anpInFnOf_spec m (H := atpHL m) (e := 5 / 2 ^ 64) (B := 122 / 2 ^ 69) (atpHLIR_evalM m)
    (fun x hx big h2 => ?_) name
  have c : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := fun h =>
    not_lt.2 big (by
      have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rwa [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at this)
  obtain ⟨p1, p2, er, el, v0, v1⟩ := atp_mid m hx (le_trans (by decide) (not_lt.1 c))
    (h2.trans (by decide))
  exact anp_dd p1 p2 er el v0 v1

/-- `mathri_atanpi_in` with FMA in every rounding mode. -/
def atanpiInFma : AnyModeIn where
  F := atanpiIn
  onRun f := AtanpiSpec64In f
  promise_iff f := by
    show AtanpiSpec64In f.run ↔ AtanpiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atpInFn "mathri_atanpi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.atpInFn_spec"
  anyMode := atpInFn_spec "mathri_atanpi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.atpInFn_spec"

end Mathri.Atanpi.F64.AnyMode
