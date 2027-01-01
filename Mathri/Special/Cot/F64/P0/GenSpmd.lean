/-
`mathri_cot_p0_spmd`: the binary64 `cot` of the SPMD versions of `mathri_cot_p0` with FMA, within one ulp at every
input, with no axiom: one path from `2^-27` up (`Mathri.Special.Cot.cotWFn`), with the Payne–Hanek reduction in
binary64, and `mathri_cot_p0`'s program for the rest.
-/
module

public import Mathri.Special.Cot.F64.P0.Gen
public import Mathri.Special.Cot.F64.P0.Wide
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot

@[expose] public section

namespace Mathri.Special.Cot.F64.P0.GenSpmd

open Mathri.Sin Mathri.Tan Mathri.Sin.F64.TableData Mathri.Special.Cot

def certified : Mathri.Special.Cot.CertifiedPole Real.cot where
  fn := cotWFn true T.ws "mathri_cot_p0_spmd" "cot_p0_tiny" Gen.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Cot.F64.P0.GenSpmd.certified"
  sound := cotWFn_pole true T_ok d1TabCR_ok T_rot Gen.certified.sound _ _

end Mathri.Special.Cot.F64.P0.GenSpmd
