/-
The interval binary64 powers: `mathri_pow_in`, `mathri_powr_in` (`Mathri.Pow.powIRI` and
`Mathri.Pow.powrIRI` around the one core `pcInCallIR`, the C function `pow_core_in`) and
`mathri_pown_in` (`Mathri.Pow.pownIRI` around `pncInCallIR`, the C function `pown_core_in`), on
the kernels of `log2_cr` and `exp2` and the accurate path of `Mathri.Pow.F64.CR.AccData` with the
interval output (`pow_accurate_in_word`). `pow_in` and `powr_in` never fail and rest on the axiom
`Mathri.TMD.pow_in_tmd`; `pown_in` may fail for `|n| > 2^53` only.

The FMA-free variants (`pow_inNoFma`, …) run the same steps with the operations of
`Mathri.Pow.F64.Ops` without FMA, in the cores `pow_core_in_nofma` and `pown_core_in_nofma`.
-/
module

public import Mathri.Pow.F64.IN.SpecN
public import Mathri.Pow.F64.CR.Inst

@[expose] public section

namespace Mathri.Pow.F64.IN.Inst

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.Pow.F64.CR.Inst (lin rn)

/-- The name of `pow_in`'s core: `pow_core_in`, or `pow_core_in_nofma`. -/
def coreName (nf : Bool) : String := if nf then "pow_core_in_nofma" else "pow_core_in"

/-- The name of `pown_in`'s core: `pown_core_in`, or `pown_core_in_nofma`. -/
def coreNameN (nf : Bool) : String := if nf then "pown_core_in_nofma" else "pown_core_in"

/-- `mathri_pow_in`, around the core as the C function `coreName nf`. -/
def powIn (nf : Bool) (thm : String) : CertifiedPowIn where
  fn := ⟨"mathri_pow_in", powIRI fun ax y =>
    pcInCallIR nf (coreName nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W
      Exp2.F64.Data.W ax y⟩
  theorem_ := thm
  sound := by
    have h : ∀ x y, Fn2DI.run ⟨"mathri_pow_in", powIRI fun ax y => pcInCallIR nf (coreName nf)
        (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
        ((powGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x y).1,
          (powGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x y).2.1) := fun x y => by
      unfold Fn2DI.run Exp.eval
      rw [powIRI_eval (pcInCallIR_ok (coreName nf) _ Log2.F64.Data.W Exp2.F64.Data.W) x y,
        powGIW_eq]
    rw [funext₂ h]
    exact powGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin

/-- `mathri_powr_in`, around the same core as `mathri_pow_in`. -/
def powrIn (nf : Bool) (thm : String) : CertifiedPowrIn where
  fn := ⟨"mathri_powr_in", powrIRI fun ax y =>
    pcInCallIR nf (coreName nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W
      Exp2.F64.Data.W ax y⟩
  theorem_ := thm
  sound := by
    have h : ∀ x y, Fn2DI.run ⟨"mathri_powr_in", powrIRI fun ax y => pcInCallIR nf (coreName nf)
        (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
        ((powrGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x y).1,
          (powrGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x y).2.1) := fun x y => by
      unfold Fn2DI.run Exp.eval
      rw [powrIRI_eval (pcInCallIR_ok (coreName nf) _ Log2.F64.Data.W Exp2.F64.Data.W) x y,
        powrGIW_eq]
    rw [funext₂ h]
    exact powrGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin

/-- `mathri_pown_in`, around the core as the C function `coreNameN nf`, which calls `pow_in`'s core
`coreName nf` for `|n| ≤ 2^53`. -/
def pownIn (nf : Bool) (thm : String) : CertifiedPownIn where
  fn := ⟨"mathri_pown_in", pownIRI fun ax n =>
    pncInCallIR nf (coreNameN nf) (coreName nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64])
      Log2.F64.Data.W Exp2.F64.Data.W ax n⟩
  theorem_ := thm
  sound := by
    have h : ∀ x n, Fn2NDI.run ⟨"mathri_pown_in", pownIRI fun ax n => pncInCallIR nf (coreNameN nf)
        (coreName nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
        ((pownGI (pncMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x n).1,
          (pownGI (pncMagInM nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x n).2.1) := fun x n => by
      unfold Fn2NDI.run Exp.eval
      rw [pownIRI_eval (pncInCallIR_ok (coreNameN nf) (coreName nf) _ Log2.F64.Data.W
        Exp2.F64.Data.W) x n, pownGIW_eq]
    have hf : ∀ x n, Fn2NDI.fails ⟨"mathri_pown_in", pownIRI fun ax n => pncInCallIR nf
        (coreNameN nf) (coreName nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W
        Exp2.F64.Data.W ax n⟩ x n =
        pownGF (pncMagInF nf Log2.F64.Data.W Exp2.F64.Data.W CR.AccData.D) x n := fun x n => by
      unfold Fn2NDI.fails
      exact pownIRI_fails (pncInCallIR_fok (coreNameN nf) (coreName nf) (paAccInIR_nf CR.AccData.D)
        Log2.F64.Data.W Exp2.F64.Data.W) x n
    rw [funext₂ h, funext₂ hf]
    exact pownGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin

def pow_in : CertifiedPowIn := powIn false "Mathri.Pow.F64.IN.Inst.pow_in"
def powr_in : CertifiedPowrIn := powrIn false "Mathri.Pow.F64.IN.Inst.powr_in"
def pown_in : CertifiedPownIn := pownIn false "Mathri.Pow.F64.IN.Inst.pown_in"

/-- `mathri_pow_in` without FMA. -/
def pow_inNoFma : CertifiedPowIn := powIn true "Mathri.Pow.F64.IN.Inst.pow_inNoFma"
/-- `mathri_powr_in` without FMA. -/
def powr_inNoFma : CertifiedPowrIn := powrIn true "Mathri.Pow.F64.IN.Inst.powr_inNoFma"
/-- `mathri_pown_in` without FMA. -/
def pown_inNoFma : CertifiedPownIn := pownIn true "Mathri.Pow.F64.IN.Inst.pown_inNoFma"

end Mathri.Pow.F64.IN.Inst
