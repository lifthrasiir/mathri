/-
`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in`: strict enclosures of the binary64
`sinpi`, `cospi` and `tanpi` on every input, the bases of `mathri_{sin,cos,tan}pi_cr` in the
directed rounding modes. The program of `mathri_{sin,cos,tan}pi_cr` with the kernels of `sin_in`
and `tan_in` (a test that needs no table-maker's dilemma) and the accurate paths truncating; without
FMA (`…NoFma`), with the kernels of `sin_in` and `tan_in` without FMA. Axioms: `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`,
`tanpi_in_tmd`, `pix_in_tmd`.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.IN.Spec
public import Mathri.Pi.F64.IN.NoFma
public import Mathri.Pi.F64.Fast
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Pi.F64.IN.Inst

open Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData

theorem kerZ_ok : C64KerZOK (c64FKerZ T.ws) := c64FKerZ_ok T_ok d1TabCR_ok

theorem kerP_ok : C64KerPOK (c64FKP T.ws) := c64FKP_ok T_ok d1TabCR_ok

theorem nfKerZ_ok : Mathri.NoFma.NfKerZOK (Mathri.NoFma.nfKerZ T.ws) :=
  Mathri.NoFma.nfKerZ_ok T_ok d1TabCR_ok

theorem nfKerP_ok : Mathri.NoFma.C64NfKerPOK (c64FKPN true T.ws) :=
  Mathri.NoFma.nfFKP_ok T_ok d1TabCR_ok

/-- The axioms the three functions rest on: their proof is one, generic in the function. -/
def inAxioms : String :=
  "Mathri.TMD.sinpi_in_tmd, Mathri.TMD.cospi_in_tmd, Mathri.TMD.tanpi_in_tmd, Mathri.TMD.pix_in_tmd"

set_option compiler.extract_closed false in
def sinpi_in : CertifiedPi64In where
  which := .sin
  fn := fastPiInFmaFn T.ws false (inFn T.ws false "mathri_sinpi_in") "mathri_sinpi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.sinpi_in"
  axiom_ := inAxioms
  sound := fastPiInFmaFn_spec kerZ_ok false _ (inFn_spec kerZ_ok false _) _

set_option compiler.extract_closed false in
def cospi_in : CertifiedPi64In where
  which := .cos
  fn := fastPiInFmaFn T.ws true (inFn T.ws true "mathri_cospi_in") "mathri_cospi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.cospi_in"
  axiom_ := inAxioms
  sound := fastPiInFmaFn_spec kerZ_ok true _ (inFn_spec kerZ_ok true _) _

set_option compiler.extract_closed false in
def tanpi_in : CertifiedPi64In where
  which := .tan
  fn := inTanFn T.ws "mathri_tanpi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.tanpi_in"
  axiom_ := inAxioms
  sound := inTanFn_spec Mathri.Tan.T_rot kerP_ok _

/-! ## Without FMA -/

set_option compiler.extract_closed false in
def sinpi_inNoFma : CertifiedPi64In where
  which := .sin
  fn := fastPiInNfFn T.ws false (inNfFastFn T.ws false "mathri_sinpi_in") "mathri_sinpi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.sinpi_inNoFma"
  axiom_ := inAxioms
  sound := fastPiInNfFn_spec nfKerZ_ok false _ (inNfFastFn_spec nfKerZ_ok false _) _

set_option compiler.extract_closed false in
def cospi_inNoFma : CertifiedPi64In where
  which := .cos
  fn := fastPiInNfFn T.ws true (inNfFastFn T.ws true "mathri_cospi_in") "mathri_cospi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.cospi_inNoFma"
  axiom_ := inAxioms
  sound := fastPiInNfFn_spec nfKerZ_ok true _ (inNfFastFn_spec nfKerZ_ok true _) _

set_option compiler.extract_closed false in
def tanpi_inNoFma : CertifiedPi64In where
  which := .tan
  fn := inNfTanFn T.ws "mathri_tanpi_in"
  theorem_ := "Mathri.Pi.F64.IN.Inst.tanpi_inNoFma"
  axiom_ := inAxioms
  sound := inNfTanFn_spec Mathri.Tan.T_rot nfKerP_ok _

end Mathri.Pi.F64.IN.Inst
