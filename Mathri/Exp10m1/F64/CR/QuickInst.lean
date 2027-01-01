/-
The correctly rounded binary64 `exp10m1` with the trivial results in front of its slow path
(`Mathri.Exp10m1.exp10m1Lin`), under the C name of the program it replaces.
-/
module

public import Mathri.Exp10m1.F64.CR.Trivial
public import Mathri.Exp10m1.F64.CR.Gen

@[expose] public section

namespace Mathri.Exp10m1.F64.CR.QuickInst

open Mathri.IR

def cr : CertifiedExp10m1CR :=
  ⟨Mathri.F64.quickEndsFn exp10m1Lin Mathri.F64.wInf64 Mathri.F64.wMOne64 "exp10m1_cr_rest"
      CR.Gen.cr.fn, "Mathri.Exp10m1.F64.CR.QuickInst.cr",
    exp10m1Lin_sound _ CR.Gen.cr.sound⟩

end Mathri.Exp10m1.F64.CR.QuickInst
