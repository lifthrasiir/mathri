/-
The correctly rounded binary64 `exp2m1` with the trivial results in front of its slow path
(`Mathri.Exp2m1.exp2m1Lin`), under the C name of the program it replaces.
-/
module

public import Mathri.Exp2m1.F64.CR.Trivial
public import Mathri.Exp2m1.F64.CR.Gen

@[expose] public section

namespace Mathri.Exp2m1.F64.CR.QuickInst

open Mathri.IR

def cr : CertifiedExp2m1CR :=
  ⟨Mathri.F64.quickEndsFn exp2m1Lin Mathri.F64.wInf64 Mathri.F64.wMOne64 "exp2m1_cr_rest"
      CR.Gen.certified.fn, "Mathri.Exp2m1.F64.CR.QuickInst.cr",
    exp2m1Lin_sound _ CR.Gen.certified.sound⟩

end Mathri.Exp2m1.F64.CR.QuickInst
