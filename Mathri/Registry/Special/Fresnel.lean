/-
The registration of `fresnel_sf` and `fresnel_cf`, the binary32 Fresnel integrals
(`Mathri.Registry.Base`): one program each, without FMA.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Fresnel.F32.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def fresnelSf : Fam where
  F := Fresnel.fresnelf false
  ladder := [prog (Fresnel.ofFresnel false) Fresnel.F32.P0.Inst.s]
  ladderNoFma := [prog (Fresnel.ofFresnel false) Fresnel.F32.P0.Inst.s]

def fresnelCf : Fam where
  F := Fresnel.fresnelf true
  ladder := [prog (Fresnel.ofFresnel true) Fresnel.F32.P0.Inst.c]
  ladderNoFma := [prog (Fresnel.ofFresnel true) Fresnel.F32.P0.Inst.c]

def fresnelEntries : Entries where
  fams := [fresnelSf, fresnelCf]

end Mathri.Registry
