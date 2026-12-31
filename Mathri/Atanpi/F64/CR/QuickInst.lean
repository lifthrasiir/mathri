/-
The correctly rounded binary64 `asinpi` and `atanpi` with FMA with the tiny inputs in front of the slow path
(`Mathri.Atanpi.asinpiLin`, `atanpiLin`), under the C names of the programs they replace. Scalar: on vectors the
lanes that the block leaves are one more rare case for every vector, and the programs without it are faster.
-/
module

public import Mathri.Atanpi.F64.CR.Trivial
public import Mathri.Atanpi.F64.CR.RowGen
public import Mathri.Atanpi.F64.CR.ZGen

@[expose] public section

namespace Mathri.Atanpi.F64.CR.QuickInst

open Mathri.IR

def asinpi_cr : CertifiedAsinpiCR :=
  ⟨RowGen.asinpi_cr.fn.quickLin asinpiLin, "Mathri.Atanpi.F64.CR.QuickInst.asinpi_cr",
    asinpiLin_sound _ RowGen.asinpi_cr.sound⟩

def atanpi_cr : CertifiedAtanpiCR :=
  ⟨ZGen.cr.fn.quickLin atanpiLin, "Mathri.Atanpi.F64.CR.QuickInst.atanpi_cr",
    atanpiLin_sound _ ZGen.cr.sound⟩

end Mathri.Atanpi.F64.CR.QuickInst
