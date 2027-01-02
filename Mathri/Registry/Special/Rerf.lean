/-
The registration of `rerff` and `rerf` (`Mathri.Registry.Base`), with FMA and without. `rerff` is correctly
rounded in round-to-nearest, and its directed modes take the interval version; `rerf` is within one ulp, with FMA
in the directed modes by a program of the caller's mode.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Rerf.Promise
public import Mathri.Special.Rerf.F32.CR.Gen
public import Mathri.Special.Rerf.F32.IN.Gen
public import Mathri.Special.Rerf.F64.P0.Gen
public import Mathri.Special.Rerf.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_rerff_*`. -/
def rerff : Fam where
  F := Rerf.rerff
  ladder := [prog Rerf.ofRerffCR Rerf.F32.CR.Gen.certified]
  ladderNoFma := [prog Rerf.ofRerffCR Rerf.F32.CR.Gen.noFma]

/-- `mathri_rerf_*`. -/
def rerf : Fam where
  F := Rerf.rerf64
  ladder := [prog Rerf.ofRerf Rerf.F64.P0.Gen.certified]
  ladderNoFma := [prog Rerf.ofRerf Rerf.F64.P0.Gen.noFma]

/-- `rerff` and `rerf`. -/
def rerfEntries : Entries where
  fams := [rerff, rerf]
  -- what `mathri_rerf_p0` with FMA runs outside round-to-nearest
  altModes64 := [Rerf.F64.P0.Gen.alt]
  inFams := [⟨Rerf.rerffIn, Rerf.ofRerffIn Rerf.F32.IN.Gen.certified⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Rerf.F32.IN.AnyMode.rerffTryInFma]
  tryInsNoFma := [Rerf.F32.IN.AnyMode.rerffTryIn]
  dirs32 := [⟨"rerff", .mk Rerf.rerf, fun v => v ≠ 0, Rerf.rerffIn, Rerf.ofRerffIn Rerf.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
