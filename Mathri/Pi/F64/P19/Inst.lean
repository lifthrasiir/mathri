/-
The binary64 `tanpi` within `2^19` ulps, without a table (`Mathri.Pi.F64.P19.TanKernel`), no axiom: one
program with FMA and, on products and sums in its place, one without (`…NoFma`). Outside `2^-60 ≤ |x| < 2^43` they
call the program for every argument on the same kernel (`Mathri.Pi.Mod1D.farFn`).
-/
module

public import Mathri.Pi.F64.P19.TanKernel
public import Mathri.Pi.F64.Mod1.Far

@[expose] public section

namespace Mathri.Pi.F64.P19.Inst

open Mathri.Pi.Mod1D

theorem okT : TanKernel.ε * 2 ^ 53 ≤ 2 ^ (19 : ℤ) := by unfold TanKernel.ε; norm_num

def tanpi_p19 : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p19", tanIR (TanKernel.kTIR false) "tanpi_p19_far" (farFn .tan (TanKernel.kTIR false) "tanpi_p19_far").body⟩
  p := some 19
  theorem_ := "Mathri.Pi.F64.P19.Inst.tanpi_p19"
  sound := tanIR_spec (TanKernel.kTIR_eval false) TanKernel.kT_ok okT _
    (farFn_spec .tan (TanKernel.kTIR_eval false) (by norm_num)
      (fun hx hd hh ux => tanMainU_spec TanKernel.kT_ok okT hx hd hh ux) _) _ _

def tanpi_p19NoFma : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p19", tanIR (TanKernel.kTIR true) "tanpi_p19_nf_far" (farFn .tan (TanKernel.kTIR true) "tanpi_p19_nf_far").body⟩
  p := some 19
  theorem_ := "Mathri.Pi.F64.P19.Inst.tanpi_p19NoFma"
  sound := tanIR_spec (TanKernel.kTIR_eval true) TanKernel.kT_ok okT _
    (farFn_spec .tan (TanKernel.kTIR_eval true) (by norm_num)
      (fun hx hd hh ux => tanMainU_spec TanKernel.kT_ok okT hx hd hh ux) _) _ _

end Mathri.Pi.F64.P19.Inst
