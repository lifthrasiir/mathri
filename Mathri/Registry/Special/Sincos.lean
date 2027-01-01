/-
The `sincosf` and `sincos` families (docs/sincos.md): programs that return a sine and a cosine
(`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sincos.Promise
public import Mathri.Special.Sincos.F32.P0.Gen
public import Mathri.Special.Sincos.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def sincosEntries : Entries where
  inFams := [⟨Sincos.sincosf, Sincos.ofSincosf Sincos.F32.P0.Gen.p0 Sincos.F32.P0.Gen.p0NoFma⟩,
    ⟨Sincos.sincos, Sincos.ofSincos Sincos.F64.P0.Gen.p0 Sincos.F64.P0.Gen.p0NoFma⟩]
  anyModesIn := [Sincos.F32.P0.Gen.any]

end Mathri.Registry
