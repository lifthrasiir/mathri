/-
The binary64 `sinpi`, `cospi` and `tanpi` on the table of the binary64 `sin`
(`Mathri.Sin.F64.TableData`): the second stages of the correctly rounded ones with FMA (`…_crDd`; the
programs are in `Mathri.Pi.F64.RowInst`), under the axioms of `Mathri.Pi.F64.CR.TMD`, and `p0`, with no
axiom, and `cr` without FMA (`…NoFma`).
-/
module

public import Mathri.Tan.F64.TableRot
import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.Fast
public import Mathri.Pi.F64.FastTan
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.TableData
public import Mathri.Tan.F64.Div

@[expose] public section

namespace Mathri.Pi.F64.Inst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Cos Mathri.Tan Mathri.IR Mathri.F64 FloatLib.Floats

theorem ker_ok : C64KerPOK (c64FKP T.ws) := c64FKP_ok T_ok d1TabCR_ok

theorem d1_ok : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := d1Ker_ok T_ok

/-- The kernel on a tight reduction, as `tanpi_cr` takes it. -/
theorem kerT_ok : C64KerPTOK (c64FKP T.ws) := c64FKPT_ok T_ok d1TabCR_ok

theorem cr_ok : C64KerOK (c64FKer T.ws) := c64FKer_ok T_ok d1TabCR_ok

/-- The axioms the correctly rounded `sinpi` and `cospi` rest on, in either function: the accurate
path is shared. -/
def crAxioms : String := "Mathri.TMD.sinpi_tmd, Mathri.TMD.cospi_tmd, Mathri.TMD.pix_tmd"

/-- `sinpi` on the double-double kernel: the second stage of `sinpi_cr`. -/
def sinpi_crDd : CertifiedPi64 where
  which := .sin
  fn := fastPiCRFmaFn T.ws false (ppCRFn T.ws false "mathri_sinpi_cr_dd") "mathri_sinpi_cr_dd"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_crDd"
  sound := fastPiCRFmaFn_spec cr_ok false _ (ppCRFn_spec cr_ok false _) _
  axiom_ := some crAxioms

/-- `cospi` on the double-double kernel: the second stage of `cospi_cr`. -/
def cospi_crDd : CertifiedPi64 where
  which := .cos
  fn := fastPiCRFmaFn T.ws true (ppCRFn T.ws true "mathri_cospi_cr_dd") "mathri_cospi_cr_dd"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.cospi_crDd"
  sound := fastPiCRFmaFn_spec cr_ok true _ (ppCRFn_spec cr_ok true _) _
  axiom_ := some crAxioms

/-- `tanpi` on the double-double kernel: the second stage of `tanpi_cr`. -/
def tanpi_crDd : CertifiedPi64 where
  which := .tan
  fn := fastTanCRFmaFn T.ws (ppTanCRFn T.ws "mathri_tanpi_cr_dd") "mathri_tanpi_cr_dd"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_crDd"
  sound := fastTanCRFmaFn_spec Mathri.Tan.T_rot kerT_ok _
    (ppTanCRFn_spec Mathri.Tan.T_rot kerT_ok _) _
  axiom_ := some "Mathri.TMD.tanpi_tmd, Mathri.TMD.pix_tmd"

/-! ## Without FMA

The FMA-free variants: the double-double `t·π/128` without FMA (`Mathri.Pi.ppnDD`) on the kernels of
`sin` and `tan` without FMA (`Mathri.Pi.F64.NoFma`, `Mathri.Pi.F64.CR.NoFma`). -/

theorem nf_ok : D1KerOK (Mathri.NoFma.nfKer T.ws) 0 (1 / 2 ^ 62) := Mathri.NoFma.nfKer_ok T_ok

theorem nfp_ok : Mathri.NoFma.NfKerPOK (Mathri.NoFma.nfCRKP T.ws) :=
  Mathri.NoFma.nfCRKP_ok T_ok d1TabCR_ok

theorem nfcr_ok : Mathri.NoFma.NfCRKerOK (Mathri.NoFma.nfCRKer T.ws) :=
  Mathri.NoFma.nfCRKer_ok T_ok d1TabCR_ok

theorem nfkp_ok : Mathri.NoFma.C64NfKerPOK (c64FKPN true T.ws) :=
  Mathri.NoFma.nfFKP_ok T_ok d1TabCR_ok

def sinpi_p0NoFma : CertifiedPi64 where
  which := .sin
  fn := fastPiNfFn false (kerCall "sin_nf_kernel" (Mathri.NoFma.nfKerIR T.ws))
    (ppnSinFn T.ws "mathri_sinpi_p0") "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p0NoFma"
  sound := fastPiNfFn_spec false le_rfl (kerCall_eval _ (Mathri.NoFma.nfKerIR_eval T.ws)) nf_ok _
    (ppnSinFn_spec nf_ok _) _

def cospi_p0NoFma : CertifiedPi64 where
  which := .cos
  fn := fastPiNfFn true (kerCallAt "sin_nf_kernel" (Mathri.NoFma.nfKerIR T.ws) 64#32)
    (ppnCosFn T.ws "mathri_cospi_p0") "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p0NoFma"
  sound := fastPiNfFn_spec true le_rfl (kerCallAt_eval _ _ (Mathri.NoFma.nfKerIR_eval T.ws)) nf_ok _
    (ppnCosFn_spec nf_ok _) _

def tanpi_p0NoFma : CertifiedPi64 where
  which := .tan
  fn := fastTanNfFn (kerCall "tan_nf_kernel" (nfTanKerIR T.ws)) (ppnTanFn T.ws "mathri_tanpi_p0")
    "mathri_tanpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p0NoFma"
  sound := fastTanNfFn_spec (kerCall_eval _ (nfTanKerIR_eval T.ws)) (ppKerOKe_tanNf (nfTanKer_ok nfp_ok))
    _ (ppnTanFn_spec nfp_ok _) _

def sinpi_crNoFma : CertifiedPi64 where
  which := .sin
  fn := fastPiCRNfFn T.ws false (ppnCRFn T.ws false "mathri_sinpi_cr") "mathri_sinpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_crNoFma"
  sound := fastPiCRNfFn_spec nfcr_ok false _ (ppnCRFn_spec nfcr_ok false _) _
  axiom_ := some crAxioms

def cospi_crNoFma : CertifiedPi64 where
  which := .cos
  fn := fastPiCRNfFn T.ws true (ppnCRFn T.ws true "mathri_cospi_cr") "mathri_cospi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.cospi_crNoFma"
  sound := fastPiCRNfFn_spec nfcr_ok true _ (ppnCRFn_spec nfcr_ok true _) _
  axiom_ := some crAxioms

def tanpi_crNoFma : CertifiedPi64 where
  which := .tan
  fn := fastTanCRNfFn T.ws (ppnTanCRFn T.ws "mathri_tanpi_cr") "mathri_tanpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_crNoFma"
  sound := fastTanCRNfFn_spec Mathri.Tan.T_rot nfkp_ok _
    (ppnTanCRFn_spec Mathri.Tan.T_rot nfkp_ok _) _
  axiom_ := some "Mathri.TMD.tanpi_tmd, Mathri.TMD.pix_tmd"

end Mathri.Pi.F64.Inst
