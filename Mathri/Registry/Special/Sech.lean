/-
The registration of `sechf`, `cschf`, `cothf`, `sech`, `csch` and `coth` (docs/sech.md). Every accuracy
of the binary32 ones runs the correctly rounded program, whose directed modes are the interval
version's (`dirs32`); every one of the binary64 ones the faithful program.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sech.Promise
public import Mathri.Special.Sech.F32.CR.Inst
public import Mathri.Special.Sech.F32.IN.Inst
public import Mathri.Special.Sech.F64.P0.Inst
public import Mathri.Special.Sech.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def sechf : Fam where
  F := Sech.sechf
  ladder := [prog Sech.ofSechfCR Sech.F32.CR.Inst.sechf_cr]
  ladderNoFma := [prog Sech.ofSechfCR Sech.F32.CR.Inst.sechf_crNoFma]

def cschf : Fam where
  F := Sech.cschf
  ladder := [prog Sech.ofCschfCR Sech.F32.CR.Inst.cschf_cr]
  ladderNoFma := [prog Sech.ofCschfCR Sech.F32.CR.Inst.cschf_crNoFma]

def cothf : Fam where
  F := Sech.cothf
  ladder := [prog Sech.ofCothfCR Sech.F32.CR.Inst.cothf_cr]
  ladderNoFma := [prog Sech.ofCothfCR Sech.F32.CR.Inst.cothf_crNoFma]

def sech : Fam where
  F := Sech.sech
  ladder := [prog Sech.ofSech Sech.F64.P0.Inst.sech_p0]
  ladderNoFma := [prog Sech.ofSech Sech.F64.P0.Inst.sech_p0NoFma]

def csch : Fam where
  F := Sech.csch
  ladder := [prog Sech.ofCsch Sech.F64.P0.Inst.csch_p0]
  ladderNoFma := [prog Sech.ofCsch Sech.F64.P0.Inst.csch_p0NoFma]

def coth : Fam where
  F := Sech.coth
  ladder := [prog Sech.ofCoth Sech.F64.P0.Inst.coth_p0]
  ladderNoFma := [prog Sech.ofCoth Sech.F64.P0.Inst.coth_p0NoFma]

def sechEntries : Entries where
  fams := [sechf, cschf, cothf, sech, csch, coth]
  inFams := [
    ⟨Sech.sechfIn, Sech.ofSechfIn Sech.F32.IN.Inst.sechf_in Sech.F32.IN.Inst.sechf_inNoFma⟩,
    ⟨Sech.cschfIn, Sech.ofCschfIn Sech.F32.IN.Inst.cschf_in Sech.F32.IN.Inst.cschf_inNoFma⟩,
    ⟨Sech.cothfIn, Sech.ofCothfIn Sech.F32.IN.Inst.cothf_in Sech.F32.IN.Inst.cothf_inNoFma⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryInsNoFma := [Sech.Try.sechfTryIn, Sech.Try.cschfTryIn, Sech.Try.cothfTryIn]
  altInsFma := ["sechf_in", "cschf_in", "cothf_in"].map (·, .both [1, 4, 8, 16])
  dirs32 := [
    ⟨"sechf", .mk Sech.sechR, fun _ => True, Sech.sechfIn,
      Sech.ofSechfIn Sech.F32.IN.Inst.sechf_in Sech.F32.IN.Inst.sechf_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
    ⟨"cschf", .mk Sech.cschR, fun v => v ≠ 0, Sech.cschfIn,
      Sech.ofCschfIn Sech.F32.IN.Inst.cschf_in Sech.F32.IN.Inst.cschf_inNoFma,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
    ⟨"cothf", .mk Sech.cothR, fun v => v ≠ 0, Sech.cothfIn,
      Sech.ofCothfIn Sech.F32.IN.Inst.cothf_in Sech.F32.IN.Inst.cothf_inNoFma,
      fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
