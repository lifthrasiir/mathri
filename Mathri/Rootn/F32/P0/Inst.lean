/-
`mathri_rootnf_p0`: within an ulp with no axiom. The core of `powf_p0` (`Mathri.Pow.pqMag`) on
`|x|` and `1/(double)n`, in the shell of `rootnf`, with a fast path for positive finite `x`.
-/
module

public import Mathri.Rootn.F32.P0.Spec
public import Mathri.Pow.F32.P0.Cert

@[expose] public section

namespace Mathri.Rootn.F32.P0.Inst

open Mathri.Rootn Mathri.Pow Mathri.IR

def rootnf_p0 : CertifiedRootnf where
  fn := ⟨"mathri_rootnf_p0", rootnfQIRG "rootnf_q_slow" magQ⟩
  p := 0
  theorem_ := "Mathri.Rootn.F32.P0.Inst.rootnf_p0"
  sound := by
    have h : (⟨"mathri_rootnf_p0", rootnfQIRG "rootnf_q_slow" magQ⟩ : Fn2N).run = rootnfQG pqMag :=
      funext fun x => funext fun n => rootnfQIRG_eval _ magQ_ok x n
    rw [h]
    exact rootnfQ_p0 Pow.F32.P0.Cert.linst Pow.F32.P0.Cert.einst

end Mathri.Rootn.F32.P0.Inst
