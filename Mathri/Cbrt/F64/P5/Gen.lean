/-
`mathri_cbrt_p5`, the binary64 cube root within 2^5 ulp in every rounding mode with no axiom
(`Mathri.Cbrt.F64.mgDn_spec`): the magic-constant cube root (`Mathri.Cbrt.Magic.mgCore`, a bit-trick
seed `0x553c71c71c71c71c - ⌊bits/3⌋` and a polynomial of degree 10, the data
`Mathri.Cbrt.Magic.Data.ws10`), scaled by `2^54` and `2^-18` on a subnormal; `p5NoFma`, the same
without FMA.
-/
module

public import Mathri.Cbrt.F64.Magic
public import Mathri.Cbrt.Magic.Data
public import Mathri.Cbrt.Promise
public import Mathri.Cbrt.F64.Any
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P5.Gen

open Mathri.Cbrt.Magic

/-- The bound of the core's relative error. -/
def rho : ℚ := 2749 / 1000000000000000000

/-- The bound of the core's relative error without FMA. -/
def rhoNoFma : ℚ := 2767 / 1000000000000000000

theorem ok : tierOK true Data.ws10 Data.phi10 Data.psi10 rho = true := by decide +kernel

theorem okNoFma : tierOK false Data.ws10 Data.phi10 Data.psi10 rhoNoFma = true := by
  decide +kernel

theorem rho_le : (rho : ℝ) ≤ 1 / 100 := by norm_num [rho]

theorem rho_nn : (0 : ℝ) ≤ rho := by norm_num [rho]

theorem rho_p : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ (5 : ℤ) := by norm_num [rho]

theorem rhoNoFma_le : (rhoNoFma : ℝ) ≤ 1 / 100 := by norm_num [rhoNoFma]

theorem rhoNoFma_nn : (0 : ℝ) ≤ rhoNoFma := by norm_num [rhoNoFma]

theorem rhoNoFma_p : (rhoNoFma : ℝ) * 2 ^ 53 ≤ 2 ^ (5 : ℤ) := by norm_num [rhoNoFma]

/-- Within 2^5 ulp in every mode. -/
def p5 : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p5" true Data.ws10
  p := 5
  theorem_ := "Mathri.Cbrt.F64.P5.Gen.p5"
  sound := mgDn_spec _ true ok rho_le rho_nn rho_p

/-- Within 2^5 ulp in every mode, without FMA. -/
def p5NoFma : CertifiedCbrt where
  fn := mgDn "mathri_cbrt_p5" false Data.ws10
  p := 5
  theorem_ := "Mathri.Cbrt.F64.P5.Gen.p5NoFma"
  sound := mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- `mathri_cbrt_p5` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec64 (p5.fn.runM m) 5 :=
  mgDn_specM _ m true ok rho_le rho_nn rho_p

/-- The FMA-free `mathri_cbrt_p5` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec64 (p5NoFma.fn.runM m) 5 :=
  mgDn_specM _ m false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p

/-- The program of the directed modes: `mathri_cbrt_p5` under another C name. -/
def anyFn : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p5_any" true Data.ws10

/-- The FMA-free program of the directed modes. -/
def anyFnNoFma : Mathri.IR.Fn1D := mgDn "mathri_cbrt_p5_any" false Data.ws10

/-- `mathri_cbrt_p5` outside round-to-nearest: `mathri_cbrt_p5_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p5, anyFn,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ true ok rho_le rho_nn rho_p)
      (fun m' => mgDn_specM _ m' true ok rho_le rho_nn rho_p) m,
    "Mathri.Cbrt.F64.P5.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p5NoFma, anyFnNoFma,
    Any.finBound, fun m _ => Any.alt_spec (mgDn_spec _ false okNoFma rhoNoFma_le rhoNoFma_nn
      rhoNoFma_p) (fun m' => mgDn_specM _ m' false okNoFma rhoNoFma_le rhoNoFma_nn rhoNoFma_p) m,
    "Mathri.Cbrt.F64.P5.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P5.Gen
