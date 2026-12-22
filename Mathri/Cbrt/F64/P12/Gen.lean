/-
`mathri_cbrt_p12`, the binary64 cube root within 2^12 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F64.mgDn_spec`): the magic-constant cube root (`Mathri.Cbrt.Magic.mgCore`, a bit-trick
seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 8, the data
`Mathri.Cbrt.Magic.Data.ws8`), scaled by `2^54` and `2^-18` on a subnormal; `p12NoFma`, the same
without FMA.
-/
module

public import Mathri.Cbrt.F64.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise
public import Mathri.Cbrt.F64.Any
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P12.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 3523 / 10000000000000000

/-- The bound of the core's relative error without FMA. -/
def rhoNoFma : ℚ := 3524 / 10000000000000000

theorem ok : tierOK true Data.ws8 Data.phi8 Data.psi8 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws8 Data.phi8 Data.psi8 rhoNoFma = true := by
  decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ (12 : ℤ) := by norm_num [rho]

theorem rhoNoFma_le : (rhoNoFma : ℝ) ≤ 1 / 100 := by norm_num [rhoNoFma]

theorem rhoNoFma_nn : (0 : ℝ) ≤ rhoNoFma := by norm_num [rhoNoFma]

theorem rhoNoFma_p : (rhoNoFma : ℝ) * 2 ^ 53 ≤ 2 ^ (12 : ℤ) := by norm_num [rhoNoFma]

/-- Within 2^12 ulp in every mode. -/
def p12 : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p12" true Data.ws8
  p := 12
  theorem_ := "Mathri.Cbrt.F64.P12.Gen.p12"
  sound := mgDn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^12 ulp in every mode, without FMA. -/
def p12NoFma : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p12" false Data.ws8
  p := 12
  theorem_ := "Mathri.Cbrt.F64.P12.Gen.p12NoFma"
  sound := mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- `mathri_cbrt_p12` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec64 (p12.fn.runM m) 12 :=
  mgDn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrt_p12` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec64 (p12NoFma.fn.runM m) 12 :=
  mgDn_specM _ m false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- The program of the directed modes: `mathri_cbrt_p12` under another C name. -/
def anyFn : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p12_any" true Data.ws8

/-- The FMA-free program of the directed modes. -/
def anyFnNoFma : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p12_any" false Data.ws8

/-- `mathri_cbrt_p12` outside round-to-nearest: `mathri_cbrt_p12_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p12, anyFn,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ true ok rho_le rho_nn rho_p)
      (fun m' => mgDn_specM _ m' true ok rho_le rho_nn rho_p) m,
    "Mathri.Cbrt.F64.P12.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p12NoFma, anyFnNoFma,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn
      rhoNoFma_p) (fun m' => mgDn_specM _ m' false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p) m,
    "Mathri.Cbrt.F64.P12.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P12.Gen
