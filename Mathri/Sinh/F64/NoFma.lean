/-
The FMA-free binary64 `cosh`, `sinh` and `tanh`, `p0` and `cr`: the programs of
`Mathri.Sinh.F64.Inst` and `Mathri.Sinh.F64.CR.Inst` with no FMA (`Mathri.Sinh.F64.NoFma.Fn`,
`CRFn`), each under the original's name and promise:

* the kernel of `exp` without FMA (`Mathri.Exp.efnKer64`), which keeps the bound `44·2^-69` of
  `efKer64F` (`ChKerGood`), so the proofs of the paths, stated for any kernel that meets it, apply
  unchanged;
* `lo = th² - RN(th²)` of the big path by Dekker's square, exact like the FMA (`SqGood dkE`);
* `tanh`'s polynomial without FMA (`nfThPoly_spec`, `nfThPolyCR_spec`), and its remainder
  `nh - q0·dh` by the split product, within `2^-68` (`nfThDivF_good`, `nfThDivCRF_good`).

The accurate paths of `cr` work on integers and have no FMA; the `cr` variants rest on the same
axioms as the originals.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.NoFma.Fn
import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.Atan (ArcAccData ArcAccInst ArcLinOK)

set_option exponentiation.threshold 2000

/-- Dekker's square is `lo`'s exact square error. -/
theorem nfSq_good : SqGood dkE := by
  intro t ft h1 h4
  obtain ⟨-, fd, -, vd⟩ := dk_spec ft (le_trans (by norm_num) h1) (le_trans h4 (by norm_num))
  exact ⟨fd, by rw [vd, sq]⟩

/-- The kernel of `exp` without FMA keeps what the paths need. -/
private theorem nfKer_good {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) :
    ChKerGood (efnKer64 En) :=
  fun _ hx hl hhi => efnKer64_spec hI hN hx hl hhi

/-- **`cosh`'s `p0` without FMA is faithful.** -/
theorem nfCoshFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) (name : String) :
    CoshSpec64 (nfCoshFn64 En name).run 0 := by
  rw [show (nfCoshFn64 En name).run = _ from funext (nfCoshFn64_run En name)]
  exact coshK_spec (nfKer_good hI hN) nfSq_good

/-- **`sinh`'s `p0` without FMA is faithful.** -/
theorem nfSinhFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) (name : String) :
    SinhSpec64 (nfSinhFn64 En name).run 0 := by
  rw [show (nfSinhFn64 En name).run = _ from funext (nfSinhFn64_run En name)]
  exact sinhK_spec (nfKer_good hI hN) nfSq_good

/-- **`tanh`'s `p0` without FMA is faithful.** -/
theorem nfTanhFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) (name : String) :
    TanhSpec64 (nfTanhFn64 En name).run 0 := by
  rw [show (nfTanhFn64 En name).run = _ from funext (nfTanhFn64_run En name)]
  exact tanhK_spec nfThPoly_spec (nfKer_good hI hN) nfThDivF_good

/-- **`cosh`'s `cr` without FMA keeps its promise.** -/
theorem nfCoshCRFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hE : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) (name : String) :
    CoshSpec64CR (nfCoshCRFn64 En I D name).run := by
  rw [show (nfCoshCRFn64 En I D name).run = _ from funext (nfCoshCRFn64_run En I D name)]
  have hK := nfKer_good hE hN
  exact coshCRG_spec (chMidCR_pathK hK hI hD hL) (chBigCR_pathK hK nfSq_good hI hD hL)

/-- **`sinh`'s `cr` without FMA keeps its promise.** -/
theorem nfSinhCRFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hE : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) (name : String) :
    SinhSpec64CR (nfSinhCRFn64 En I D name).run := by
  rw [show (nfSinhCRFn64 En I D name).run = _ from funext (nfSinhCRFn64_run En I D name)]
  have hK := nfKer_good hE hN
  exact sinhCRG_spec shPolyCR_path (shMidCR_pathK hK hI hD hL)
    (shBigCR_pathK hK nfSq_good hI hD hL)

/-- **`tanh`'s `cr` without FMA keeps its promise.** -/
theorem nfTanhCRFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hE : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) {I : ℕ} (hI : AE64Inst I)
    {EA : A64Data} (hD : A64DataOK EA = true) (hL : A64LinOK EA = true) {D : ArcAccData}
    (hA : ArcAccInst D) (hAL : ArcLinOK D = true) (name : String) :
    TanhSpec64CR (nfTanhCRFn64 En I EA D name).run := by
  rw [show (nfTanhCRFn64 En I EA D name).run = _ from funext (nfTanhCRFn64_run En I EA D name)]
  exact tanhCRK_spec nfThPolyCR_spec (nfKer_good hE hN) nfThDivCRF_good hI hD hL hA hAL

end Mathri.Sinh

namespace Mathri.Sinh.F64.NoFma

open Mathri.Sinh

/-- `mathri_cosh_p0` without FMA. -/
def cosh_p0NoFma : CertifiedCosh where
  fn := nfCoshFn64 Mathri.Exp.F64.Inst.En "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.NoFma.cosh_p0NoFma"
  sound := nfCoshFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN _

/-- `mathri_sinh_p0` without FMA. -/
def sinh_p0NoFma : CertifiedSinh where
  fn := nfSinhFn64 Mathri.Exp.F64.Inst.En "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.NoFma.sinh_p0NoFma"
  sound := nfSinhFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN _

/-- `mathri_tanh_p0` without FMA. -/
def tanh_p0NoFma : CertifiedTanh where
  fn := nfTanhFn64 Mathri.Exp.F64.Inst.En "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.NoFma.tanh_p0NoFma"
  sound := nfTanhFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN _

/-- `mathri_cosh_cr` without FMA. -/
def cosh_crNoFma : CertifiedCoshCR where
  fn := nfCoshCRFn64 Mathri.Exp.F64.Inst.En Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    "mathri_cosh_cr"
  theorem_ := "Mathri.Sinh.F64.NoFma.cosh_crNoFma"
  sound := nfCoshCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN
    Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- `mathri_sinh_cr` without FMA. -/
def sinh_crNoFma : CertifiedSinhCR where
  fn := nfSinhCRFn64 Mathri.Exp.F64.Inst.En Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    "mathri_sinh_cr"
  theorem_ := "Mathri.Sinh.F64.NoFma.sinh_crNoFma"
  sound := nfSinhCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN
    Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- `mathri_tanh_cr` without FMA. -/
def tanh_crNoFma : CertifiedTanhCR where
  fn := nfTanhCRFn64 Mathri.Exp.F64.Inst.En Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    Mathri.Atan.F64.CR.AccData.D "mathri_tanh_cr"
  theorem_ := "Mathri.Sinh.F64.NoFma.tanh_crNoFma"
  sound := nfTanhCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN
    Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK
    Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin _

end Mathri.Sinh.F64.NoFma
