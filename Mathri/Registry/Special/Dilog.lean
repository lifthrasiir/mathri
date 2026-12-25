/-
The dilogarithm: `dilogf`. The program has no FMA, and serves both ladders.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Dilog.Promise
public import Mathri.Special.Dilog.F32.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- The binary32 `dilog`. -/
def dilogFam : Fam where
  F := Dilog.dilog32
  ladder := [{ impl := Dilog.ofDilog32 Dilog.F32.P0.Inst.dilogf_p0 }]
  ladderNoFma := [{ impl := Dilog.ofDilog32 Dilog.F32.P0.Inst.dilogf_p0 }]

def dilogEntries : Entries where
  fams := [dilogFam]

end Mathri.Registry
