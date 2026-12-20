/-
`mathri_rootnf_cr`: correctly rounded (axiom `Mathri.TMD.rootnf_tmd`). The core of `powf_cr`
(`Mathri.Pow.pwMag`) on `|x|` and `1/(double)n`, with a Ziv tail that either rounds or hands a
word `c` to the cold decoding step, which compares `log2|x|` with `n·log2 M` for the midpoint `M`
above `c` (`Mathri.Rootn.rtDec_spec`). The same program serves the FMA and the FMA-free ladders.
-/
module

public import Mathri.Rootn.F32.CR.Spec
public import Mathri.Pow.F32.Inst

@[expose] public section

namespace Mathri.Rootn.F32.CR.Gen

open Mathri.Rootn Mathri.Pow Mathri.IR

/-- The magnitude, as a hot call. -/
def magCR {Γ : List Ty} (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  rfMagIR Log2.F64.Data.D (pwLogIR Log2.F32.Inst.W) Exp2.F32.Inst.W ax n

theorem magCR_ok : RtMagOK magCR (rfMag Log2.F64.Data.D (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W) :=
  rfMagIR_ok _ (pwLogIR_ok _) _

def rootnf_cr : CertifiedRootnfCR where
  fn := ⟨"mathri_rootnf_cr", rootnfQIRGN "rootnf_cr_slow" magCR⟩
  theorem_ := "Mathri.Rootn.F32.CR.Gen.rootnf_cr"
  sound := by
    have h : (⟨"mathri_rootnf_cr", rootnfQIRGN "rootnf_cr_slow" magCR⟩ : Fn2N).run =
        rootnfGN (rfMag Log2.F64.Data.D (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W) := by
      rw [← rootnfQGN_eq]
      exact funext fun x => funext fun n => rootnfQIRGN_eval _ magCR_ok x n
    rw [h]
    exact rootnf_crG (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK

end Mathri.Rootn.F32.CR.Gen
