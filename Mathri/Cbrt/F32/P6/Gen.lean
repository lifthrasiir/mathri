/-
`mathri_cbrtf_p6`, the binary32 cube root within 2^6 ulp in every rounding mode with no axiom: a magic-constant cube root in
binary64, a bit-trick seed `0x553c71c71c71c71c - ⌊bits/3⌋` and the cubic of `Mathri.Cbrt.Magic.Data.ws3`. With FMA the
cubic is taken in `u` by Estrin's scheme (`Mathri.Cbrt.Magic.mgCoreD`); `p6NoFma` is `Mathri.Cbrt.Magic.mgCore`.
-/
module

public import Mathri.Cbrt.F32.Magic
public import Mathri.Cbrt.Magic.Direct
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.P6.Gen

open Mathri.Cbrt.Magic Mathri.IR

/-- The bound of the core's relative error. -/
def rho : ℚ := 3149 / 1000000000

theorem okNoFma : tierOK false Data.ws3 Data.phi3 Data.psi3 rho = true := by decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ (6 : ℤ) := by norm_num [rho]

/-- The program. -/
def fn : Fn1 := ⟨"mathri_cbrtf_p6", coreFIR mgCoreDIR⟩

/-- `mathri_cbrtf_p6` in every rounding mode. -/
theorem any (m : Mode) : CbrtSpec32 (fn.runM m) 6 := by
  have e : fn.runM m = coreF m (mgCoreD m) := funext fun x => by
    unfold fn Fn1.runM coreFIR coreF
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, mgCoreDIR_evalM]
    rfl
  rw [e]
  exact coreF_spec m (rho := rho) (fun _ hx h1 h2 hv => by
    rw [show (rho : ℝ) = 3149 / 1000000000 by norm_num [rho]]
    exact mgCoreD_err m hx h1 h2 hv) rho_le rho_nn rho_p

/-- Within 2^6 ulp in every mode. -/
def p6 : CertifiedCbrtf where
  fn := fn
  p := 6
  theorem_ := "Mathri.Cbrt.F32.P6.Gen.p6"
  sound := by
    rw [show fn.run = fn.runM .nearest from funext fun x => (Fn1.runM_nearest _ x).symm]
    exact any .nearest

/-- Within 2^6 ulp in every mode, without FMA. -/
def p6NoFma : CertifiedCbrtf where
  fn := mgFn "mathri_cbrtf_p6" false Data.ws3
  p := 6
  theorem_ := "Mathri.Cbrt.F32.P6.Gen.p6NoFma"
  sound := mgFn_spec _ false okNoFma rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrtf_p6` in every rounding mode. -/
theorem noFma_any (m : Mode) : CbrtSpec32 (p6NoFma.fn.runM m) 6 :=
  mgFn_specM _ m false okNoFma rho_le rho_nn rho_p

end Mathri.Cbrt.F32.P6.Gen
