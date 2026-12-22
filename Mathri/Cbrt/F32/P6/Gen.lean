/-
`mathri_cbrtf_p6`, the binary32 cube root within 2^6 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F32.mgFn_spec`): the magic-constant cube root in binary64 (`Mathri.Cbrt.Magic.mgCore`,
a bit-trick seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 3, the data
`Mathri.Cbrt.Magic.Data.ws3`); `p6NoFma`, the same without FMA.
-/
module

public import Mathri.Cbrt.F32.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.P6.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 3149 / 1000000000

theorem ok : tierOK true Data.ws3 Data.phi3 Data.psi3 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws3 Data.phi3 Data.psi3 rho = true := by decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ (6 : ℤ) := by norm_num [rho]

/-- Within 2^6 ulp in every mode. -/
def p6 : CertifiedCbrtf where
  fn := mgFn "mathri_cbrtf_p6" true Data.ws3
  p := 6
  theorem_ := "Mathri.Cbrt.F32.P6.Gen.p6"
  sound := mgFn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^6 ulp in every mode, without FMA. -/
def p6NoFma : CertifiedCbrtf where
  fn := mgFn "mathri_cbrtf_p6" false Data.ws3
  p := 6
  theorem_ := "Mathri.Cbrt.F32.P6.Gen.p6NoFma"
  sound := mgFn_spec _ false okNoFma rho_le rho_nn rho_p

/-- `mathri_cbrtf_p6` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec32 (p6.fn.runM m) 6 :=
  mgFn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrtf_p6` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec32 (p6NoFma.fn.runM m) 6 :=
  mgFn_specM _ m false okNoFma rho_le rho_nn rho_p

end Mathri.Cbrt.F32.P6.Gen
