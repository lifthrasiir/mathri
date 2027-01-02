/-
The `sincosf` and `sincos` families (docs/sincos.md): programs that return a sine and a cosine
(`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sincos.Promise
public import Mathri.Special.Sincos.F32.P0.Gen
public import Mathri.Special.Sincos.F64.P0.Gen
public import Mathri.Special.Sincos.F64.AnyMode.Inst
public import Mathri.Special.Sincos.F64.CR.Gen
public import Mathri.Special.Sincos.F32.CR.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def sincosEntries : Entries where
  inFams := [⟨Sincos.sincosf, Sincos.ofSincosf Sincos.F32.P0.Gen.p0 Sincos.F32.P0.Gen.p0NoFma⟩,
    ⟨Sincos.sincos, Sincos.ofSincos Sincos.F64.P0.Gen.p0 Sincos.F64.P0.Gen.p0NoFma⟩,
    ⟨Sincos.sincosfCR, Sincos.F32.CR.Gen.cr⟩,
    ⟨Sincos.sincosCR, Sincos.F64.CR.Gen.cr⟩]
  anyModesIn := [Sincos.F32.P0.Gen.any]
  inSpmd := [⟨Sincos.sincosfCR, Sincos.F32.CR.Gen.crSpmd⟩]
  crModesIn := [Sincos.F32.CR.Gen.any, Sincos.F32.CR.Gen.anySpmd, Sincos.F32.CR.Gen.anyNoFma, Sincos.F64.CR.Gen.any, Sincos.F64.CR.Gen.anyNoFma]
  altIns := [(Sincos.F64.AnyMode.Inst.p0, .both [1, 2, 4, 8])]

end Mathri.Registry
