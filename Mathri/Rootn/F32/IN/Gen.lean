/-
`mathri_rootnf_in`: a strict enclosure `[lo, hi]` of `x^(1/n)` (axiom `Mathri.TMD.rootnf_in_tmd`),
for the directed rounding modes of `mathri_rootnf_cr` (`Mathri.Dir32N`). The core of `rootnf_cr`
with an enclosing tail and a cold decoding step that compares `log2|x|` with `n·log2 g` for the
binary32 `g` nearest the core's estimate (`Mathri.Rootn.rfDecIn_spec`). The same program serves
the FMA and the FMA-free ladders.
-/
module

public import Mathri.Rootn.F32.IN.Spec
public import Mathri.Pow.F32.Inst
public import Mathri.IR.IntervalN

@[expose] public section

namespace Mathri.Rootn.F32.IN.Gen

open Mathri.Rootn Mathri.Pow Mathri.IR FloatLib.Floats

/-- The interval magnitude, as a hot call. -/
def magIn {Γ : List Ty} (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  rfMagInIR Log2.F64.Data.D (pwLogIR Log2.F32.Inst.W) Exp2.F32.Inst.W ax n

theorem magIn_ok :
    RtMagOK magIn (rfMagIn Log2.F64.Data.D (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W) :=
  rfMagInIR_ok _ (pwLogIR_ok _) _

def rootnf_in : CertifiedRootnfIn where
  fn := ⟨"mathri_rootnf_in", rootnfQIRI magIn⟩
  theorem_ := "Mathri.Rootn.F32.IN.Gen.rootnf_in"
  sound := by
    have h : (⟨"mathri_rootnf_in", rootnfQIRI magIn⟩ : Fn2NI).run = fun x n =>
        ((rootnfGI (rfMagIn Log2.F64.Data.D (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W) x n).1,
          (rootnfGI (rfMagIn Log2.F64.Data.D (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W) x n).2.1) := by
      funext x n
      have e := rootnfQIRI_eval magIn_ok x n
      rw [rootnfQGIW_eq, rootnfGIW_eq] at e
      unfold Fn2NI.run
      dsimp only
      rw [← e]
    rw [h]
    exact rootnf_inG (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK

end Mathri.Rootn.F32.IN.Gen
