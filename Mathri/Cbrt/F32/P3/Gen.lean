/-
`mathri_cbrtf_p3`, the binary32 cube root within 2^3 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F32.mgFn_spec`): the magic-constant cube root in binary64 (`Mathri.Cbrt.Magic.mgCore`,
a bit-trick seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 4, the data
`Mathri.Cbrt.Magic.Data.ws4`); `p3NoFma`, the same without FMA.
-/
module

public import Mathri.Cbrt.F32.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.P3.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 12581 / 100000000000

theorem ok : tierOK true Data.ws4 Data.phi4 Data.psi4 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws4 Data.phi4 Data.psi4 rho = true := by decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ (3 : ℤ) := by norm_num [rho]

/-- Within 2^3 ulp in every mode. -/
def p3 : CertifiedCbrtf where
  fn := mgFn "mathri_cbrtf_p3" true Data.ws4
  p := 3
  theorem_ := "Mathri.Cbrt.F32.P3.Gen.p3"
  sound := mgFn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^3 ulp in every mode, without FMA. -/
def p3NoFma : CertifiedCbrtf where
  fn := mgFn "mathri_cbrtf_p3" false Data.ws4
  p := 3
  theorem_ := "Mathri.Cbrt.F32.P3.Gen.p3NoFma"
  sound := mgFn_spec _ false okNoFma rho_le rho_nn rho_p

/-- `mathri_cbrtf_p3` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec32 (p3.fn.runM m) 3 :=
  mgFn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrtf_p3` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec32 (p3NoFma.fn.runM m) 3 :=
  mgFn_specM _ m false okNoFma rho_le rho_nn rho_p

end Mathri.Cbrt.F32.P3.Gen
