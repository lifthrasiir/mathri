/-
`mathri_sec_p0` with FMA outside round-to-nearest (`Mathri.AltMode64`): the shell of
`Mathri.Special.Sec.F64.AnyMode.scGFn` around `1/(h + l)` with FMA (`Mathri.Special.F64.ivF`), for the
double-double of `cos` with FMA on every finite input (`Mathri.Sin.ahHL`), within one ulp, without an axiom.
-/
module

public import Mathri.Special.Sec.F64.AnyMode.NoFma
public import Mathri.Special.F64.TrigInvF
public import Mathri.Cos.F64.AnyMode.FullSpec
import Mathri.Sin.F64.CR.FastTable
import Mathri.Cos.F64.Lower
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sec.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin Mathri.Sin.F64.TableData FloatLib.Floats

set_option maxRecDepth 20000

/-- `1/cos x` from `2^-27` up, with FMA. -/
noncomputable def scMF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  ivF m (ahHL ws m 64#32 x).1 (ahHL ws m 64#32 x).2

/-- The program of `scMF`. -/
def scMFIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (ahHLIR ws 64#32) ivIR

theorem scMFIR_evalM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (scMFIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = scMF ws m x := by
  have h := ahHLIR_evalM ws 64#32 m x
  simp only [scMFIR, scMF, Exp.evalM]
  rw [h]
  exact ivIR_evalM ..

/-- **The middle arm with FMA.** -/
theorem scMF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (scMF T.ws m x) ∧ |val (scMF T.ws m x) - Sec.secR (val x)| ≤ ulp (Sec.secR (val x)) :=
  iv_faithful hm (Mathri.Cos.ahCos_near T_ok d1TabCR_ok m hx hlo).1 (by norm_num)
    (Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)) (Real.abs_cos_le_one _)

set_option compiler.extract_closed false in
/-- The program of `mathri_sec_p0` with FMA outside round-to-nearest. -/
def anyFmaFn : Fn1D := scGFn (scMFIR T.ws) "mathri_sec_p0_any"

/-- The entry for `Mathri.Registry.altModes64`: behind the program with FMA. -/
def p0 : AltMode64 :=
  p0Of Sec.F64.P0.Gen.certified rfl anyFmaFn
    ⟨scMF T.ws, fun m x => scGFn_runM m x (scMFIR_evalM T.ws m x) _, fun _ hd => scMF_spec hd⟩
    "Mathri.Special.Sec.F64.AnyMode.p0"

end Mathri.Special.Sec.F64.AnyMode
