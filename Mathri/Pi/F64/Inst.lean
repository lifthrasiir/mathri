/-
The binary64 `sinpi`, `cospi` and `tanpi` on the table of the binary64 `sin`
(`Mathri.Sin.F64.TableData`): the faithful ones (`mathri_{sin,cos,tan}pi_p0`) and those within
`2^p` ulps on the other kernels of `sin` and `tan` (`p = 2, 9, 26` for `sinpi` and `cospi`,
`p = 2, 10, 27` for `tanpi`), with no axiom; and the correctly rounded ones
(`mathri_{sin,cos,tan}pi_cr`), under the axioms of `Mathri.Pi.F64.CR.TMD`; they have a
first stage with a plain binary64 tail over the programs `…_crDd`. Without FMA, `p0` and
`cr` have variants (`…NoFma`), which also serve the `p<p>` names.
-/
module

public import Mathri.Tan.F64.TableRot
import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.Fast
public import Mathri.Pi.F64.CR.Quick
public import Mathri.Pi.F64.CR.QuickTan
public import Mathri.Pi.F64.FastTan
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.TableData
public import Mathri.Tan.F64.Div

@[expose] public section

namespace Mathri.Pi.F64.Inst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Cos Mathri.Tan Mathri.IR Mathri.F64 FloatLib.Floats

theorem ker_ok : C64KerPOK (c64FKP T.ws) := c64FKP_ok T_ok d1TabCR_ok

theorem d1_ok : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := d1Ker_ok T_ok

def sinpi_p0 : CertifiedPi64 where
  which := .sin
  fn := fastPiFmaFn false (kerCall "sin_p0_kernel" (d1KerIR T.ws))
    (ppFn T.ws .sin "mathri_sinpi_p0") "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p0"
  sound := fastPiFmaFn_spec false le_rfl (kerCall_eval _ (d1KerIR_eval T.ws)) d1_ok _
    (ppFn_spec ker_ok d1_ok .sin _) _

def cospi_p0 : CertifiedPi64 where
  which := .cos
  fn := fastPiFmaFn true (kerCallAt "sin_p0_kernel" (d1KerIR T.ws) 64#32)
    (ppFn T.ws .cos "mathri_cospi_p0") "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p0"
  sound := fastPiFmaFn_spec true le_rfl (kerCallAt_eval _ _ (d1KerIR_eval T.ws)) d1_ok _
    (ppFn_spec ker_ok d1_ok .cos _) _

def tanpi_p0 : CertifiedPi64 where
  which := .tan
  fn := fastTanFmaFn (kerCall "tan_p0_kernel" (tanKerIR T.ws)) (ppFn T.ws .tan "mathri_tanpi_p0")
    "mathri_tanpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p0"
  sound := fastTanFmaFn_spec (kerCall_eval _ (tanKerIR_eval T.ws)) (ppKerOK_tan (tanKer_ok ker_ok)) _
    (ppFn_spec ker_ok d1_ok .tan _) _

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

/-- `sinpi` in two stages (`Mathri.Pi.F64.CR.Quick`). -/
def sinpi_cr : CertifiedPi64 where
  which := .sin
  fn := qpFn T.ws false sinpi_crDd.fn "mathri_sinpi_cr" "sinpi_cr_stage2"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_cr"
  sound := qpFn_spec T_ok d1TabCR_ok false _ sinpi_crDd.sound _ _
  axiom_ := some crAxioms

/-- `cospi` on the double-double kernel: the second stage of `cospi_cr`. -/
def cospi_crDd : CertifiedPi64 where
  which := .cos
  fn := fastPiCRFmaFn T.ws true (ppCRFn T.ws true "mathri_cospi_cr_dd") "mathri_cospi_cr_dd"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.cospi_crDd"
  sound := fastPiCRFmaFn_spec cr_ok true _ (ppCRFn_spec cr_ok true _) _
  axiom_ := some crAxioms

/-- `cospi` in two stages (`Mathri.Pi.F64.CR.Quick`). -/
def cospi_cr : CertifiedPi64 where
  which := .cos
  fn := qpFn T.ws true cospi_crDd.fn "mathri_cospi_cr" "cospi_cr_stage2"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.cospi_cr"
  sound := qpFn_spec T_ok d1TabCR_ok true _ cospi_crDd.sound _ _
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

/-- `tanpi` in two stages (`Mathri.Pi.F64.CR.QuickTan`). -/
def tanpi_cr : CertifiedPi64 where
  which := .tan
  fn := tpFn T.ws tanpi_crDd.fn "mathri_tanpi_cr" "tanpi_cr_stage2"
  p := none
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_cr"
  sound := tpFn_spec T_ok d1TabCR_ok Mathri.Tan.T_rot _ tanpi_crDd.sound _ _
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

/-! ## Within `2^p` ulps

`sinpi` and `cospi` run a kernel of `mathri_sin_p<p>` at the entry `K` or `K + 64`, and `tanpi` the
quotient kernel of `mathri_tan_p<p>`, each printed as the same C function. -/

/-- `sinpi` on the `sin` kernel `kname`. -/
def sinK (kname : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (name : String) :
    Mathri.IR.Fn1D :=
  fastPiFmaFn false (kerCall kname kerIR) (ppFnK (kerCall kname kerIR) .sin name) name

/-- `cospi` on the `sin` kernel `kname`, at the entry `K + 64`. -/
def cosK (kname : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (name : String) :
    Mathri.IR.Fn1D :=
  fastPiFmaFn true (kerCallAt kname kerIR 64#32) (ppFnK (kerCallAt kname kerIR 64#32) .cos name) name

/-- `tanpi` on the quotient of the `sin` kernel `kname`, as the C function `tname`. -/
def tanK (tname kname : String) (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (name : String) : Mathri.IR.Fn1D :=
  fastTanFmaFn (kerCall tname (tanKerDIR kname kerIR))
    (ppFnK (kerCall tname (tanKerDIR kname kerIR)) .tan name) name

theorem sinK_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hir : D1KerIR kerIR ker)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (kname name : String) :
    PiSpec64 .sin (sinK kname kerIR name).run (some p) :=
  fastPiFmaFn_spec false hε (kerCall_eval _ hir) hk _
    (ppFnK_spec .sin (kerCall_eval _ hir) (ppKerOK_sin hk (hε.trans' (by norm_num))) hp name) name

theorem cosK_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hir : D1KerIR kerIR ker)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (kname name : String) :
    PiSpec64 .cos (cosK kname kerIR name).run (some p) :=
  fastPiFmaFn_spec true hε (kerCallAt_eval _ _ hir) hk _
    (ppFnK_spec .cos (kerCallAt_eval _ _ hir) (ppKerOK_cos hk (hε.trans' (by norm_num))) hp name) name

theorem tanK_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (hir : D1KerIR kerIR ker) (hk : D1KerRel ker ε E) (hε : 1 / 2 ^ 102 ≤ ε) (hE0 : 0 ≤ E)
    (hE : E ≤ 1 / 4)
    (hb : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) (hp : 0 ≤ p) (tname kname name : String) :
    PiSpec64 .tan (tanK tname kname kerIR name).run (some p) :=
  fastTanFmaFn_spec (kerCall_eval _ (tanKerDIR_eval kname hir))
    (ppKerOK_tan (tanKerD_ok hk hε hE0 hE hb)) _
    (ppFnK_spec .tan (kerCall_eval _ (tanKerDIR_eval kname hir))
      (ppKerOK_tan (tanKerD_ok hk hε hE0 hE hb)) hp name) name

def sinpi_p2 : CertifiedPi64 where
  which := .sin
  fn := sinK "sin_p2_kernel" (d2KerIR T.ws) "mathri_sinpi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p2"
  sound := sinK_spec (d2KerIR_eval T.ws) (d2Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def sinpi_p9 : CertifiedPi64 where
  which := .sin
  fn := sinK "sin_p9_kernel" (d3KerIR T.ws) "mathri_sinpi_p9"
  p := some 9
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p9"
  sound := sinK_spec (d3KerIR_eval T.ws) (d3Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def sinpi_p26 : CertifiedPi64 where
  which := .sin
  fn := sinK "sin_p26_kernel" (d5KerIR T.ws) "mathri_sinpi_p26"
  p := some 26
  theorem_ := "Mathri.Pi.F64.Inst.sinpi_p26"
  sound := sinK_spec (d5KerIR_eval T.ws) (d5Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def cospi_p2 : CertifiedPi64 where
  which := .cos
  fn := cosK "sin_p2_kernel" (d2KerIR T.ws) "mathri_cospi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p2"
  sound := cosK_spec (d2KerIR_eval T.ws) (d2Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def cospi_p9 : CertifiedPi64 where
  which := .cos
  fn := cosK "sin_p9_kernel" (d3KerIR T.ws) "mathri_cospi_p9"
  p := some 9
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p9"
  sound := cosK_spec (d3KerIR_eval T.ws) (d3Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def cospi_p26 : CertifiedPi64 where
  which := .cos
  fn := cosK "sin_p26_kernel" (d5KerIR T.ws) "mathri_cospi_p26"
  p := some 26
  theorem_ := "Mathri.Pi.F64.Inst.cospi_p26"
  sound := cosK_spec (d5KerIR_eval T.ws) (d5Ker_ok T_ok) (by norm_num) (by norm_num) _ _

def tanpi_p2 : CertifiedPi64 where
  which := .tan
  fn := tanK "tan_p2_kernel" "sin_p0_kernel" (d1KerIR T.ws) "mathri_tanpi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p2"
  sound := tanK_spec (d1KerIR_eval T.ws) (d1Ker_rel T_ok) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ _

def tanpi_p10 : CertifiedPi64 where
  which := .tan
  fn := tanK "tan_p10_kernel" "sin_p9_kernel" (d3KerIR T.ws) "mathri_tanpi_p10"
  p := some 10
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p10"
  sound := tanK_spec (d3KerIR_eval T.ws) (d3Ker_rel T_ok) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ _

def tanpi_p27 : CertifiedPi64 where
  which := .tan
  fn := tanK "tan_p27_kernel" "sin_p26_kernel" (d5KerIR T.ws) "mathri_tanpi_p27"
  p := some 27
  theorem_ := "Mathri.Pi.F64.Inst.tanpi_p27"
  sound := tanK_spec (d5KerIR_eval T.ws) (d5Ker_rel T_ok) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ _ _

end Mathri.Pi.F64.Inst
