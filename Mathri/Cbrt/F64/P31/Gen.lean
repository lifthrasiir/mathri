/-
`mathri_cbrt_p31`, the binary64 cube root within 2^31 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F64.mgDn_spec`): the magic-constant cube root (`Mathri.Cbrt.Magic.mgCore`, a bit-trick
seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 4, the data
`Mathri.Cbrt.Magic.Data.ws4`), scaled by `2^54` and `2^-18` on a subnormal; `p31NoFma`, the same
without FMA.
-/
module

public import Mathri.Cbrt.F64.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise
public import Mathri.Cbrt.F64.Any
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P31.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 12581 / 100000000000

/-- The bound of the core's relative error without FMA. -/
def rhoNoFma : ℚ := 12581 / 100000000000

theorem ok : tierOK true Data.ws4 Data.phi4 Data.psi4 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws4 Data.phi4 Data.psi4 rhoNoFma = true := by
  decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ (31 : ℤ) := by norm_num [rho]

theorem rhoNoFma_le : (rhoNoFma : ℝ) ≤ 1 / 100 := by norm_num [rhoNoFma]

theorem rhoNoFma_nn : (0 : ℝ) ≤ rhoNoFma := by norm_num [rhoNoFma]

theorem rhoNoFma_p : (rhoNoFma : ℝ) * 2 ^ 53 ≤ 2 ^ (31 : ℤ) := by norm_num [rhoNoFma]

/-- Within 2^31 ulp in every mode. -/
def p31 : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p31" true Data.ws4
  p := 31
  theorem_ := "Mathri.Cbrt.F64.P31.Gen.p31"
  sound := mgDn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^31 ulp in every mode, without FMA. -/
def p31NoFma : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p31" false Data.ws4
  p := 31
  theorem_ := "Mathri.Cbrt.F64.P31.Gen.p31NoFma"
  sound := mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- `mathri_cbrt_p31` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec64 (p31.fn.runM m) 31 :=
  mgDn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrt_p31` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec64 (p31NoFma.fn.runM m) 31 :=
  mgDn_specM _ m false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- The program of the directed modes: `mathri_cbrt_p31` under another C name. -/
def anyFn : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p31_any" true Data.ws4

/-- The FMA-free program of the directed modes. -/
def anyFnNoFma : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p31_any" false Data.ws4

/-- `mathri_cbrt_p31` outside round-to-nearest: `mathri_cbrt_p31_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p31, anyFn,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ true ok rho_le rho_nn rho_p)
      (fun m' => mgDn_specM _ m' true ok rho_le rho_nn rho_p) m,
    "Mathri.Cbrt.F64.P31.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p31NoFma, anyFnNoFma,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn
      rhoNoFma_p) (fun m' => mgDn_specM _ m' false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p) m,
    "Mathri.Cbrt.F64.P31.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P31.Gen
