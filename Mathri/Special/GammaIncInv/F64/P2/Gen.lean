/-
`mathri_gamma_p_inv_p2` and `mathri_gamma_q_inv_p2` (docs/gamma_p_inv.md): the inverses of the binary64 `P(a, ·)` and `Q(a, ·)` within 4 ulp,
with no axiom; `p`, `q` with FMA, `pNoFma`, `qNoFma` without.
-/
module

public import Mathri.Special.GammaIncInv.Spec64
public import Mathri.Special.GammaIncInv.F64.IrC
public import Mathri.Special.GammaIncInv.F64.Asm
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaInc.F64.Prog
public import Mathri.Special.Sech.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64.P2.Gen

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.Exp Mathri.Exp.F64 Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech Mathri.Special.GammaInc.F64

/-- The residuals, with FMA and without. -/
def rF : RIR := resB true (efKer64FIR Inst.E) Data.T
def rN : RIR := resB false (efnKer64IR Inst.En) Data.T

/-- **The program**: `gamma_p_inv` (`c = false`) or `gamma_q_inv`; `R` is `resB f KI T`. -/
def invFn (f : Bool) (KI : Ker64IR) (T : Tabs) (R : RIR) (c : Bool) (name : String) : Fn2D :=
  ⟨name, .let_ "wq" (.word (cw32 c)) (invIR f KI T R (.succ (.succ .zero)) (.succ .zero) .zero)⟩

theorem invFn_run (f : Bool) {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} {R : RIR} (hR : RV f K T R) (c : Bool) (name : String) (a v : Binary64) :
    (invFn f KI T R c name).run a v = invT f K T a v (cw32 c) := by
  have h := letF (n := "wq") (e := Exp.word (cw32 c)) (body := invIR f KI T R (.succ (.succ .zero)) (.succ .zero) .zero) (ρ := .cons v (.cons a .nil)) (F := fun w => invT f K T a v w) rfl
    fun w => invIR_eval he hR (.succ (.succ .zero)) (.succ .zero) .zero (.cons w (.cons v (.cons a .nil)))
  exact h

theorem fn_spec (f : Bool) {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) (hK : ChKerGood K) {R : RIR} (hR : RV f K Data.T R) (c : Bool) (name : String) :
    Spec64 c (invFn f KI Data.T R c name).run 2 := by
  rw [show (invFn f KI Data.T R c name).run = fun a v => invT f K Data.T a v (cw32 c) from funext fun a => funext fun v => invFn_run f he hR c name a v]
  exact invT_spec f hK c

/-- `mathri_gamma_p_inv_p2`. -/
def p : Certified64 false where
  fn := invFn true (efKer64FIR Inst.E) Data.T rF false "mathri_gamma_p_inv_p2"
  p := 2
  theorem_ := "Mathri.Special.GammaIncInv.F64.P2.Gen.p"
  sound := fn_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good (resB_ok (efKer64FIR_Eval Inst.E) Data.T) _ _

/-- `mathri_gamma_p_inv_p2` without FMA. -/
def pNoFma : Certified64 false where
  fn := invFn false (efnKer64IR Inst.En) Data.T rN false "mathri_gamma_p_inv_p2"
  p := 2
  theorem_ := "Mathri.Special.GammaIncInv.F64.P2.Gen.pNoFma"
  sound := fn_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf (resB_ok (efnKer64IR_Eval Inst.En) Data.T) _ _

/-- `mathri_gamma_q_inv_p2`. -/
def q : Certified64 true where
  fn := invFn true (efKer64FIR Inst.E) Data.T rF true "mathri_gamma_q_inv_p2"
  p := 2
  theorem_ := "Mathri.Special.GammaIncInv.F64.P2.Gen.q"
  sound := fn_spec true (efKer64FIR_Eval Inst.E) Mathri.Special.Sech.F64.P0.Inst.good (resB_ok (efKer64FIR_Eval Inst.E) Data.T) _ _

/-- `mathri_gamma_q_inv_p2` without FMA. -/
def qNoFma : Certified64 true where
  fn := invFn false (efnKer64IR Inst.En) Data.T rN true "mathri_gamma_q_inv_p2"
  p := 2
  theorem_ := "Mathri.Special.GammaIncInv.F64.P2.Gen.qNoFma"
  sound := fn_spec false (efnKer64IR_Eval Inst.En) Mathri.Special.Sech.F64.P0.Inst.goodNf (resB_ok (efnKer64IR_Eval Inst.En) Data.T) _ _

end Mathri.Special.GammaIncInv.F64.P2.Gen
