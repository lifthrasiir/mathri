/-
The faithful binary64 `sinpi`, `cospi` and `tanpi` (`mathri_{sin,cos,tan}pi_p0`), on the table of
the binary64 `sin` (`Mathri.Sin.F64.TableData`), with no axiom; and the correctly rounded ones
(`mathri_{sin,cos,tan}pi_cr`) on the same table, under the axioms of `Mathri.Pi.F64.CR.TMD`.
-/
import Mathri.Pi.F64.Spec
import Mathri.Pi.F64.CR.Spec
import Mathri.Sin.F64.TableData

namespace Mathri.Pi.F64.Inst

open Mathri.Sin Mathri.Sin.F64.TableData

theorem ker_ok : C64KerPOK (c64FKP T.ws) := c64FKP_ok T_ok d1TabCR_ok

theorem d1_ok : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := d1Ker_ok T_ok

def sinpi_p0 : CertifiedPi64 where
  which := .sin
  fn := ppFn T.ws .sin "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p0"
  sound := ppFn_spec ker_ok d1_ok .sin _

def cospi_p0 : CertifiedPi64 where
  which := .cos
  fn := ppFn T.ws .cos "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p0"
  sound := ppFn_spec ker_ok d1_ok .cos _

def tanpi_p0 : CertifiedPi64 where
  which := .tan
  fn := ppFn T.ws .tan "mathri_tanpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p0"
  sound := ppFn_spec ker_ok d1_ok .tan _

theorem cr_ok : C64KerOK (c64FKer T.ws) := c64FKer_ok T_ok d1TabCR_ok

/-- The axioms the correctly rounded `sinpi` and `cospi` rest on, in either function: the accurate
path is shared. -/
def crAxioms : String := "Mathri.TMD.sinpi_tmd, Mathri.TMD.cospi_tmd, Mathri.TMD.pix_tmd"

def sinpi_cr : CertifiedPi64 where
  which := .sin
  fn := ppCRFn T.ws false "mathri_sinpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_cr"
  sound := ppCRFn_spec cr_ok false _
  axiom_ := some crAxioms

def cospi_cr : CertifiedPi64 where
  which := .cos
  fn := ppCRFn T.ws true "mathri_cospi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.cospi_cr"
  sound := ppCRFn_spec cr_ok true _
  axiom_ := some crAxioms

def tanpi_cr : CertifiedPi64 where
  which := .tan
  fn := ppTanCRFn T.ws "mathri_tanpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_cr"
  sound := ppTanCRFn_spec ker_ok _
  axiom_ := some "Mathri.TMD.tanpi_tmd, Mathri.TMD.pix_tmd"

end Mathri.Pi.F64.Inst
