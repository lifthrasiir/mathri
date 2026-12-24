/-
`mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` with FMA on the natural-logarithm fast path
of `pow_p0` (`Mathri.Pow.F64.LnCR.pzFastIR`, `pznFastIR`): Ziv's test on `pfT` and `pzE`, and
otherwise a cold call (`pow_cr_slow`, `powr_cr_slow`, `pown_cr_slow`) of the double-double stage
(`Mathri.Pow.F64.Dd.stage`), which in turn calls the programs of `Mathri.Pow.F64.CR.Inst` without their
own fast path where it cannot decide (`pow_cr_acc`, `powr_cr_acc`, `pown_cr_acc`).

As there, that a run that does not fail is correctly rounded rests on no axiom; that no run with
`y` (`n`) an integer from `-180` to `13113` fails, on `Mathri.TMD.pow_tmd`.
-/
module

public import Mathri.Pow.F64.CR.LnWrap
public import Mathri.Pow.F64.CR.LnWrapN
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Pow.F64.P0.LnOrd
public import Mathri.Pow.F64.CR.DdStage
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Pow.F64.CR.LnInst

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.Pow.F64.CR.Inst (coreName coreNameN lin rn crAcc crAcc_ref crAcc_nf)

/-- The double-double stage on its tables. -/
def dd : Stage := Dd.stage DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK

/-- `mathri_pow_cr` without a fast path: the shell `powIR` around the core `pow_core_cr`. -/
def powSlow : CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR false (coreName false)
    (crAcc false) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.powSlow"
  sound :=
    ⟨fun x y hd hf =>
      powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName false) (crAcc_ref false) (crAcc_nf false) hf hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR false (coreName false)
              (crAcc false) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powG (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (crAcc false) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powIR_eval (pcCallIR_ok (coreName false) (crAcc false) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powG_endsD _,
      fun x y hy => powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _
        (crAcc_ref false) (crAcc_nf false) x y hy⟩

/-- `mathri_powr_cr` without a fast path: the shell `powrIR` around the same core. -/
def powrSlow : CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR false (coreName false)
    (crAcc false) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.powrSlow"
  sound :=
    ⟨fun x y hd hf =>
      powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName false) (crAcc_ref false) (crAcc_nf false) hf hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR false (coreName false)
              (crAcc false) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powrG (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (crAcc false) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powrIR_eval (pcCallIR_ok (coreName false) (crAcc false) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powrG_endsD _,
      fun x y hy => powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _
        (crAcc_ref false) (crAcc_nf false) x y hy⟩

/-- `mathri_pow_cr` with FMA: Ziv's test on `pow_p0`'s fast path, otherwise `pow_cr_slow`. -/
def pow_cr : CertifiedPowCR :=
  LnCR.pzPowCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "pow_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.pow_cr"
    (dd.pow "pow_cr_acc" "Mathri.Pow.F64.CR.LnInst.pow_cr" powSlow)

/-- `mathri_powr_cr` with FMA: as `pow_cr`, otherwise `powr_cr_slow`. -/
def powr_cr : CertifiedPowrCR :=
  LnCR.pzPowrCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "powr_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.powr_cr"
    (dd.powr "powr_cr_acc" "Mathri.Pow.F64.CR.LnInst.powr_cr" powrSlow)

/-- `mathri_pown_cr` without a fast path: the shell `pownIR` around the core `pown_core_cr`. -/
def pownSlow : CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR false (coreNameN false) (coreName false)
    (crAcc false) pxIR (paAccIR AccData.D [.u64, .u64, .u64])
    Log2.F64.Data.W Exp2.F64.Data.W ax n⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.pownSlow"
  sound :=
    ⟨fun x n hxf hx0 hf =>
      pownCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreNameN false) (coreName false) (crAcc_ref false) (crAcc_nf false) hf hxf hx0,
      by
        have h : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR false (coreNameN false)
              (coreName false) (crAcc false) pxIR
              (paAccIR AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
            pownG (pncMagW false Log2.F64.Data.W Exp2.F64.Data.W (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (crAcc false) pxIR))
              (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64])))
              x n :=
          fun x n => by
            unfold Fn2ND.run Exp.eval
            exact pownIR_eval (pncCallIR_ok (coreNameN false) (coreName false) _ pxIR _
              Log2.F64.Data.W Exp2.F64.Data.W) x n
        rw [funext₂ h]
        exact pownG_ends _,
      fun x n h1 h2 =>
        pownCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ _
        (crAcc_ref false) (crAcc_nf false) x h1 h2⟩

/-- `mathri_pown_cr` with FMA: Ziv's test on `pow_p0`'s fast path with `y = n`, otherwise
`pown_cr_slow`. -/
def pown_cr : CertifiedPownCR :=
  LnCR.pzPownCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "pown_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.pown_cr"
    (dd.pown "pown_cr_acc" "Mathri.Pow.F64.CR.LnInst.pown_cr" pownSlow)

end Mathri.Pow.F64.CR.LnInst
