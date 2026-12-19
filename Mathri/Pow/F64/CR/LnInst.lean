/-
`mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` with FMA on the natural-logarithm fast path
of `pow_p0` (`Mathri.Pow.F64.LnCR.pzFastIR`, `pznFastIR`): Ziv's test on `pfT` and `pzE`, and
otherwise a cold call of the programs of `Mathri.Pow.F64.CR.Inst` without their own fast path
(`pow_cr_slow`, `powr_cr_slow`, `pown_cr_slow`).

As there, `sound` and `noFail` rest on the axiom `Mathri.TMD.pow_tmd`; `exact`, that a run that
does not fail is correctly rounded, on none. For `pown`, that a run that does not fail is correctly
rounded rests on no axiom; that no run with `|n| ≤ 2^53` fails, on `Mathri.TMD.pow_tmd`.
-/
module

public import Mathri.Pow.F64.CR.LnWrap
public import Mathri.Pow.F64.CR.LnWrapN
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Pow.F64.P0.LnOrd

@[expose] public section

namespace Mathri.Pow.F64.CR.LnInst

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.Pow.F64.CR.Inst (coreName coreNameN lin rn)

/-- `mathri_pow_cr` without a fast path: the shell `powIR` around the core `pow_core_cr`. -/
def powSlow : CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR false (coreName false)
    (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.powSlow"
  sound :=
    ⟨fun x y hd =>
      powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName false) (powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y) hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR false (coreName false)
              (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powG (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powIR_eval (pcCallIR_ok (coreName false) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powG_endsD _⟩
  noFail := fun x y => powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y
  exact := fun _ _ hf hd => powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK
    AccData.ok rn lin (coreName false) hf hd

/-- `mathri_powr_cr` without a fast path: the shell `powrIR` around the same core. -/
def powrSlow : CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR false (coreName false)
    (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.powrSlow"
  sound :=
    ⟨fun x y hd =>
      powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName false) (powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y) hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR false (coreName false)
              (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powrG (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powrIR_eval (pcCallIR_ok (coreName false) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powrG_endsD _⟩
  noFail := fun x y => powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y
  exact := fun _ _ hf hd => powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK
    AccData.ok rn lin (coreName false) hf hd

/-- `mathri_pow_cr` with FMA: Ziv's test on `pow_p0`'s fast path, otherwise `pow_cr_slow`. -/
def pow_cr : CertifiedPowCR :=
  LnCR.pzPowCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "pow_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.pow_cr" powSlow

/-- `mathri_powr_cr` with FMA: as `pow_cr`, otherwise `powr_cr_slow`. -/
def powr_cr : CertifiedPowrCR :=
  LnCR.pzPowrCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "powr_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.powr_cr" powrSlow

/-- `mathri_pown_cr` without a fast path: the shell `pownIR` around the core `pown_core_cr`. -/
def pownSlow : CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR false (coreNameN false) (coreName false)
    (paAccIR AccData.D [.u64, .u64, .u64]) pxIR (paAccIR AccData.D [.u64, .u64, .u64])
    Log2.F64.Data.W Exp2.F64.Data.W ax n⟩
  theorem_ := "Mathri.Pow.F64.CR.LnInst.pownSlow"
  sound :=
    ⟨fun x n hxf hx0 hf =>
      pownCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreNameN false) (coreName false) hf hxf hx0,
      by
        have h : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR false (coreNameN false)
              (coreName false) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              (paAccIR AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
            pownG (pncMagW false Log2.F64.Data.W Exp2.F64.Data.W (pcMagW false Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR))
              (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64])))
              x n :=
          fun x n => by
            unfold Fn2ND.run Exp.eval
            exact pownIR_eval (pncCallIR_ok (coreNameN false) (coreName false) _ pxIR _
              Log2.F64.Data.W Exp2.F64.Data.W) x n
        rw [funext₂ h]
        exact pownG_ends _,
      fun x n hn => pownCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ _ x hn⟩

/-- `mathri_pown_cr` with FMA: Ziv's test on `pow_p0`'s fast path with `y = n`, otherwise
`pown_cr_slow`. -/
def pown_cr : CertifiedPownCR :=
  LnCR.pzPownCR Log2.F64.Inst.inst Ln.pfOrdOK Exp2.F64.Inst.instP0 "pown_cr_slow"
    "Mathri.Pow.F64.CR.LnInst.pown_cr" pownSlow

end Mathri.Pow.F64.CR.LnInst
