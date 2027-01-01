/-
The correctly rounded binary64 `atanpi` with FMA with the tiny inputs in front of the slow path
(`Mathri.Atanpi.atanpiLin`), under the C name of the program it replaces. Scalar: on vectors the lanes that the
block leaves are one more rare case for every vector, and the program without it is faster.
-/
module

public import Mathri.Atanpi.F64.CR.Trivial
public import Mathri.Atanpi.F64.CR.ZGen

@[expose] public section

namespace Mathri.Atanpi.F64.CR.QuickInst

open Mathri.IR

def atanpi_cr : CertifiedAtanpiCR :=
  ⟨ZGen.cr.fn.quickLin atanpiLin, "Mathri.Atanpi.F64.CR.QuickInst.atanpi_cr",
    atanpiLin_sound _ ZGen.cr.sound⟩

end Mathri.Atanpi.F64.CR.QuickInst
