/-
`mathri_betainc_reg_inv_p3` and `mathri_betaincc_reg_inv_p3` (docs/betainc_reg_inv.md): the inverses of the binary64 `I_x(a, b)` and
`1 - I_x(a, b)` in `x`, within 8 ulp, with FMA and without, with no axiom.
-/
module

public import Mathri.Special.BetaincInv.Spec64
public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincInv.F64.Core
import Mathri.Special.BetaincInv.F64.InvF

@[expose] public section

namespace Mathri.Special.BetaincInv.F64.P3.Gen

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.Erf (rwPool)

/-- **The program**: `betainc_reg_inv` (`c = false`) or `betaincc_reg_inv`. -/
def fn (f c : Bool) (name : String) : Fn3D :=
  ⟨name, .let_ "wq" (.word (cw c)) (fnIR f (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)⟩

theorem fnIR_ev (f : Bool) (a b v : Binary64) (w : BitVec 32) : (fnIR f (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero).evalP rwPool
    (.cons (t := .u32) w (.cons (t := .f64) v (.cons (t := .f64) b (.cons (t := .f64) a .nil)))) = fnT f a b v w := by
  rw [fnIR_eval]
  simp only [Env.get]

theorem run_let (nm n : String) (w : BitVec 32) (e : Exp [.u32, .f64, .f64, .f64] .f64) (a b v : Binary64) :
    (Fn3D.mk nm (.let_ n (.word w) e)).run a b v = e.evalP rwPool (.cons (t := .u32) w (.cons (t := .f64) v (.cons (t := .f64) b (.cons (t := .f64) a .nil)))) := rfl

theorem fn_run (f c : Bool) (name : String) (a b v : Binary64) : (fn f c name).run a b v = fnT f a b v (cw c) := by
  unfold fn
  rw [run_let, fnIR_ev]

theorem fn_spec (f c : Bool) (name : String) : Spec64 c (fn f c name).run 3 := by
  rw [show (fn f c name).run = fun a b v => fnT f a b v (cw c) from funext fun a => funext fun b => funext fun v => fn_run f c name a b v]
  exact fnT_spec f c (invT_ok f)

/-- `mathri_betainc_reg_inv_p3`. -/
def p : Certified64 false where
  fn := fn true false "mathri_betainc_reg_inv_p3"
  p := 3
  theorem_ := "Mathri.Special.BetaincInv.F64.P3.Gen.p"
  sound := fn_spec true false _

/-- `mathri_betainc_reg_inv_p3` without FMA. -/
def pNoFma : Certified64 false where
  fn := fn false false "mathri_betainc_reg_inv_p3"
  p := 3
  theorem_ := "Mathri.Special.BetaincInv.F64.P3.Gen.pNoFma"
  sound := fn_spec false false _

/-- `mathri_betaincc_reg_inv_p3`. -/
def q : Certified64 true where
  fn := fn true true "mathri_betaincc_reg_inv_p3"
  p := 3
  theorem_ := "Mathri.Special.BetaincInv.F64.P3.Gen.q"
  sound := fn_spec true true _

/-- `mathri_betaincc_reg_inv_p3` without FMA. -/
def qNoFma : Certified64 true where
  fn := fn false true "mathri_betaincc_reg_inv_p3"
  p := 3
  theorem_ := "Mathri.Special.BetaincInv.F64.P3.Gen.qNoFma"
  sound := fn_spec false true _

end Mathri.Special.BetaincInv.F64.P3.Gen
