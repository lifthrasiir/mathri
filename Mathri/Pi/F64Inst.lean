/-
The faithful binary64 `sinpi`, `cospi` and `tanpi` (`mathri_{sin,cos,tan}pi_p0`), on the table of
the binary64 `sin` (`Mathri.Gen.SinTab64`), with no axiom; and the correctly rounded `sinpi` and
`cospi` (`mathri_{sin,cos}pi_cr`) on the same table, under the axioms of `Mathri.TMD.Pi64`.
-/
import Mathri.Pi.F64Spec
import Mathri.Pi.F64CRSpec
import Mathri.Gen.SinTab64

namespace Mathri.Pi.F64Inst

open Mathri.Sin Mathri.Gen.SinTab64

theorem ker_ok : C64KerPOK (c64FKP T.ws) := c64FKP_ok T_ok d1TabCR_ok

theorem d1_ok : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := d1Ker_ok T_ok

def sinpi_p0 : CertifiedPi64 where
  which := .sin
  fn := ppFn T.ws .sin "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64Inst.sinpi_p0"
  sound := ppFn_spec ker_ok d1_ok .sin _

def cospi_p0 : CertifiedPi64 where
  which := .cos
  fn := ppFn T.ws .cos "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64Inst.cospi_p0"
  sound := ppFn_spec ker_ok d1_ok .cos _

def tanpi_p0 : CertifiedPi64 where
  which := .tan
  fn := ppFn T.ws .tan "mathri_tanpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64Inst.tanpi_p0"
  sound := ppFn_spec ker_ok d1_ok .tan _

theorem cr_ok : C64KerOK (c64FKer T.ws) := c64FKer_ok T_ok d1TabCR_ok

/-- The axioms the correctly rounded functions rest on, in either function: the accurate path is
shared. -/
def crAxioms : String := "Mathri.TMD.sinpi_tmd, Mathri.TMD.cospi_tmd, Mathri.TMD.pix_tmd"

def sinpi_cr : CertifiedPi64 where
  which := .sin
  fn := ppCRFn T.ws false "mathri_sinpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64Inst.sinpi_cr"
  sound := ppCRFn_spec cr_ok false _
  axiom_ := some crAxioms

def cospi_cr : CertifiedPi64 where
  which := .cos
  fn := ppCRFn T.ws true "mathri_cospi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64Inst.cospi_cr"
  sound := ppCRFn_spec cr_ok true _
  axiom_ := some crAxioms

end Mathri.Pi.F64Inst
