/-
`mathri_cbrt_p40`, the binary64 cube root within 2^40 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F64.mgDn_spec`): the magic-constant cube root (`Mathri.Cbrt.Magic.mgCore`, a bit-trick
seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 2, the data
`Mathri.Cbrt.Magic.Data.ws2`), scaled by `2^54` and `2^-18` on a subnormal; `p40NoFma`, the same
without FMA.
-/
module

public import Mathri.Cbrt.F64.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise
public import Mathri.Cbrt.F64.Any
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P40.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 321 / 4000000

/-- The bound of the core's relative error without FMA. -/
def rhoNoFma : ℚ := 321 / 4000000

theorem ok : tierOK true Data.ws2 Data.phi2 Data.psi2 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws2 Data.phi2 Data.psi2 rhoNoFma = true := by
  decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ (40 : ℤ) := by norm_num [rho]

theorem rhoNoFma_le : (rhoNoFma : ℝ) ≤ 1 / 100 := by norm_num [rhoNoFma]

theorem rhoNoFma_nn : (0 : ℝ) ≤ rhoNoFma := by norm_num [rhoNoFma]

theorem rhoNoFma_p : (rhoNoFma : ℝ) * 2 ^ 53 ≤ 2 ^ (40 : ℤ) := by norm_num [rhoNoFma]

/-- Within 2^40 ulp in every mode. -/
def p40 : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p40" true Data.ws2
  p := 40
  theorem_ := "Mathri.Cbrt.F64.P40.Gen.p40"
  sound := mgDn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^40 ulp in every mode, without FMA. -/
def p40NoFma : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p40" false Data.ws2
  p := 40
  theorem_ := "Mathri.Cbrt.F64.P40.Gen.p40NoFma"
  sound := mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- `mathri_cbrt_p40` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec64 (p40.fn.runM m) 40 :=
  mgDn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrt_p40` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec64 (p40NoFma.fn.runM m) 40 :=
  mgDn_specM _ m false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- The program of the directed modes: `mathri_cbrt_p40` under another C name. -/
def anyFn : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p40_any" true Data.ws2

/-- The FMA-free program of the directed modes. -/
def anyFnNoFma : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p40_any" false Data.ws2

/-- `mathri_cbrt_p40` outside round-to-nearest: `mathri_cbrt_p40_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p40, anyFn,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ true ok rho_le rho_nn rho_p)
      (fun m' => mgDn_specM _ m' true ok rho_le rho_nn rho_p) m,
    "Mathri.Cbrt.F64.P40.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p40NoFma, anyFnNoFma,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn
      rhoNoFma_p) (fun m' => mgDn_specM _ m' false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p) m,
    "Mathri.Cbrt.F64.P40.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P40.Gen
