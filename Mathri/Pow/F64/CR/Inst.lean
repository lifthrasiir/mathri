/-
The correctly rounded binary64 `pow` and `powr`: `mathri_pow_cr` and `mathri_powr_cr`
(`Mathri.Pow.powIR` and `Mathri.Pow.powrIR` around the one core `pcCallIR`) on the kernel of
`log2_cr` (`Mathri.Log2.F64.Inst`), the kernel of `exp2` (`Mathri.Exp2.F64.Inst`), the accurate
path of `Mathri.Pow.F64.CR.AccData` and the exact path `pxIR`. It can fail (`Mathri.IR.Exp.fail`):
`sound` and `noFail` rest on the axiom `Mathri.TMD.pow_tmd`; `exact`, that a run that does not fail
is correctly rounded, on none.

And `mathri_pown_cr` (`Mathri.Pow.pownIR` around `pncCallIR`, the C function `pown_core_cr`): for
`|n| ≤ 2^53`, `pow`'s core on `n` as a binary64; otherwise `pow`'s steps from the split exponent
on, with the accurate path on `Y = |n|`. A run that does not fail is correctly rounded with no
axiom; that no run with `|n| ≤ 2^53` fails rests on `Mathri.TMD.pow_tmd`. For `|n| > 2^53` a run
may fail.
-/
import Mathri.Pow.F64.CR.SpecR
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.CR.AccData
import Mathri.Pow.Promise
import Mathri.Log2.F64.Inst
import Mathri.Exp2.F64.Inst

namespace Mathri.Pow.F64.CR.Inst

open Mathri.IR Mathri.Pow FloatLib.Floats

/-- The accurate path's data fit its word program. -/
theorem lin : paLinOK AccData.D = true := by decide +kernel

theorem rn : AccData.D.Rn = Log2.F64.Data.D.Rn := rfl

/-- `mathri_pow_cr`, around the core as the C function `pow_core_cr`. The certificate states the core
as a `fun`, not a named definition: unifying a definition with its body under `Exp.evalP` unfolds
the program. -/
def pow_cr : CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", powIR fun ax y =>
    pcCallIR "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.Inst.pow_cr"
  sound := by
    refine ⟨fun x y hd => ?_, ?_⟩
    · exact powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        "pow_core_cr" (powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y) hd
    · have h : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR "pow_core_cr"
            (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          powG (pcMagW Log2.F64.Data.W Exp2.F64.Data.W
            (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
        fun x y => by
          unfold Fn2D.run Exp.eval
          exact powIR_eval (pcCallIR_ok "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
            Log2.F64.Data.W Exp2.F64.Data.W) x y
      rw [funext₂ h]
      exact powG_endsD _
  noFail := fun x y =>
    powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y
  exact := fun _ _ hf hd =>
    powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
      "pow_core_cr" hf hd

/-- `mathri_powr_cr`, around the same core as `mathri_pow_cr`. -/
def powr_cr : CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", powrIR fun ax y =>
    pcCallIR "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩
  theorem_ := "Mathri.Pow.F64.CR.Inst.powr_cr"
  sound := by
    refine ⟨fun x y hd => ?_, ?_⟩
    · exact powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        "pow_core_cr" (powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y)
        hd
    · have h : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR "pow_core_cr"
            (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          powrG (pcMagW Log2.F64.Data.W Exp2.F64.Data.W
            (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
        fun x y => by
          unfold Fn2D.run Exp.eval
          exact powrIR_eval (pcCallIR_ok "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
            Log2.F64.Data.W Exp2.F64.Data.W) x y
      rw [funext₂ h]
      exact powrG_endsD _
  noFail := fun x y =>
    powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y
  exact := fun _ _ hf hd =>
    powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
      "pow_core_cr" hf hd

/-- `mathri_pown_cr`, around the core as the C function `pown_core_cr`, which calls `pow_core_cr`
for `|n| ≤ 2^53`. -/
def pown_cr : CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", pownIR fun ax n =>
    pncCallIR "pown_core_cr" "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
      (paAccIR AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩
  theorem_ := "Mathri.Pow.F64.CR.Inst.pown_cr"
  sound := by
    refine ⟨fun x n hxf hx0 hf => ?_, ?_, fun x n hn => ?_⟩
    · exact pownCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        "pown_core_cr" "pow_core_cr" hf hxf hx0
    · have h : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR "pown_core_cr"
            "pow_core_cr" (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
            (paAccIR AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
          pownG (pncMagW Log2.F64.Data.W Exp2.F64.Data.W (pcMagW Log2.F64.Data.W Exp2.F64.Data.W
            (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR))
            (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64])))
            x n :=
        fun x n => by
          unfold Fn2ND.run Exp.eval
          exact pownIR_eval (pncCallIR_ok "pown_core_cr" "pow_core_cr" _ pxIR _
            Log2.F64.Data.W Exp2.F64.Data.W) x n
      rw [funext₂ h]
      exact pownG_ends _
    · exact pownCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ _ x hn

end Mathri.Pow.F64.CR.Inst
