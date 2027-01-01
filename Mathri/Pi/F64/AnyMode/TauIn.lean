/-
The binary64 `tanpi_in` with FMA in every rounding mode (`tanpiInFn_spec`): the shell of
`Mathri.Pi.F64.AnyMode.NoFma.In` on the double-double of `Mathri.Pi.F64.AnyMode.TauKernel`. The FMA build runs it outside
round-to-nearest, where `mathri_tanpi_in` would change the mode.
-/
module

public import Mathri.Pi.F64.AnyMode.TauSpec
public import Mathri.Pi.F64.AnyMode.NoFma.In
import all Mathri.Pi.F64.AnyMode.NoFma.In
import Mathri.Pi.F64.IN.Inst
import Mathri.Tan.F64.TableRot
public import Mathri.Promise.AnyModeIn
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Pi.F64.IN.Promise
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F64.AnyMode.TauIn

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.Tan Mathri.F64 Mathri.TMD Mathri.Pi.F64.IN.Inst
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The double-double `q + p` near `tan(πx)`, on `[ax, ux, x]`. -/
def tauHLIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "y" (piArgIR (v# 2)) <| tauArgCall (v# 0) <|
    tauKerCall ws (v# 3) (v# 2) (v# 1) (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil))

/-- Its value. -/
noncomputable def tauHL (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  tauKerM ws m (tauArg m (piArg m x)).1 (tauArg m (piArg m x)).2.1 (tauArg m (piArg m x)).2.2.1
    (tauArg m (piArg m x)).2.2.2

theorem tauHLIR_evalM (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (tauHLIR ws).evalM m pool (env3 x) = ((tauHL ws m x).1, (tauHL ws m x).2, ()) := by
  simp only [tauHLIR, env3, Exp.evalM, Env.get, tauArgCall_evalM, piArgIR_evalM, tauKerCall_evalM, tauHL]

theorem tauHL_near (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hne : ¬ pifExactPt .tan |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wTauE) (tauHL T.ws m x).1 (tauHL T.ws m x).2
      (pifR .tan (val x)) (144 / 2 ^ 69) (107 / 2 ^ 69) := by
  obtain ⟨fy, ⟨j, hj⟩, hy, hl, nq⟩ := pnf_arg m .tan hx hlo hne
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val (piArg m x)) := by
    rw [hj, show Real.pi * (val (piArg m x) + 2 * j) =
      Real.pi * val (piArg m x) + (2 * j : ℤ) * Real.pi by push_cast; ring,
      Real.tan_add_int_mul_pi]
  obtain ⟨-, -, -, val_⟩ := tau_near T_ok d1TabCR_ok T_rot m fy hl hy rfl
  change NearDD _ _ _ (Real.tan (Real.pi * val x)) _ _
  rw [es]
  exact (val_ fun n hn => nq (2 * n) (by simp only [piNfQ]; push_cast; linarith only [hn])).1

set_option compiler.extract_closed false in
/-- The program. -/
def tanpiInFn : Fn1DI := piInFnOf (tauHLIR T.ws) .tan wTauE
  "tanpi_in: the two neighboring doubles around tan(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_tanpi_in"

theorem tanpiInFn_spec (m : Mode) : PiSpec64In .tan (tanpiInFn.runM m) := by
  have S := (inTanFn_spec Mathri.Tan.T_rot kerP_ok "mathri_tanpi_in")
  have e : (inTanFn T.ws "mathri_tanpi_in").run = inFG .tan (inMainG .tan (inTanRest T.ws)) (inTiny .tan) :=
    funext (inIRG_run .tan (inTanRestIR_ok Mathri.Tan.T_rot) _)
  have key : ∀ x, tanpiInFn.runM m x = (inTanFn T.ws "mathri_tanpi_in").run x ∨
      (Fin64 x ∧ ¬ pifSpecial .tan (val x) ∧
        EnclX (tanpiInFn.runM m x).1 (tanpiInFn.runM m x).2 (pifR .tan (val x))) := fun x => by
    rw [e]
    exact piInFnOf_cases .tan wTauE _ "mathri_tanpi_in" m (tauHLIR_evalM T.ws m _) (inTanRest T.ws)
      (fun hx hlo hne => tauHL_near m hx hlo hne) x
  obtain ⟨h1, h2, h3, h4⟩ := S
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact h1 x hx hn
    · exact h
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h2 x hx n hn
    · exact absurd ⟨2 * n, by rw [hn]; push_cast; ring⟩ s
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h3 x hx n hn
    · exact absurd ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩ s
  · rcases key x with h | ⟨f, -, -⟩
    · rw [h]; exact h4 x hx
    · exact absurd f hx

/-- `mathri_tanpi_in` with FMA in every rounding mode. -/
def tanpiIn : AnyModeIn where
  F := pi64In .tan
  onRun f := PiSpec64In .tan f
  promise_iff f := by
    show PiSpec64In .tan f.run ↔ PiSpec64In .tan (f.runM .nearest)
    rw [f.runM_nearest]
  fn := tanpiInFn
  implThm := "Mathri.Pi.F64.AnyMode.TauIn.tanpiInFn_spec"
  anyMode := tanpiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.TauIn.tanpiInFn_spec"

end Mathri.Pi.F64.AnyMode.TauIn
