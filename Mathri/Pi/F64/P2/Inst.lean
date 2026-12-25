/-
The binary64 `sinpi`, `cospi` and `tanpi` within `2^2` ulps, without a table (`Mathri.Pi.F64.P2.Kernel`,
`Mathri.Pi.F64.P2.TanKernel`), no axiom: one program with FMA and, on products and sums in its place, one
without (`…NoFma`). Outside `2^-60 ≤ |x| < 2^43` they
call the program for every argument on the same kernel (`Mathri.Pi.Mod1D.farFn`).
-/
module

public import Mathri.Pi.F64.P2.Kernel
public import Mathri.Pi.F64.P2.TanKernel
public import Mathri.Pi.F64.Mod1.Far

@[expose] public section

namespace Mathri.Pi.F64.P2.Inst

open Mathri.Pi.Mod1D

theorem ok : Kernel.ε * 2 ^ 53 ≤ 2 ^ (2 : ℤ) - 12 / 100 := by unfold Kernel.ε; norm_num

theorem okS : Kernel.ε * 2 ^ 53 ≤ 2 ^ (2 : ℤ) := ok.trans (by norm_num)

theorem okT : TanKernel.ε * 2 ^ 53 ≤ 2 ^ (2 : ℤ) := by unfold TanKernel.ε; norm_num

def sinpi_p2 : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p2", sinIR (Kernel.kSIR false) "sinpi_p2_far" (farFn .sin (Kernel.kSIR false) "sinpi_p2_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.sinpi_p2"
  sound := sinIR_spec (Kernel.kSIR_eval false) Kernel.kS_ok okS _
    (farFn_spec .sin (Kernel.kSIR_eval false) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec Kernel.kS_ok okS hx hd hh ux) _) _ _

def cospi_p2 : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p2", cosIR (Kernel.kCIR false) "cospi_p2_far" (farFn .cos (Kernel.kCIR false) "cospi_p2_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.cospi_p2"
  sound := cosIR_spec (Kernel.kCIR_eval false) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (farFn_spec .cos (Kernel.kCIR_eval false) (by norm_num)
      (fun hx hd hh _ => cosMain_spec Kernel.kC_ok ok (by norm_num) hx hd hh) _) _ _

def tanpi_p2 : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p2", tanIR (TanKernel.kTIR false) "tanpi_p2_far" (farFn .tan (TanKernel.kTIR false) "tanpi_p2_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.tanpi_p2"
  sound := tanIR_spec (TanKernel.kTIR_eval false) TanKernel.kT_ok okT _
    (farFn_spec .tan (TanKernel.kTIR_eval false) (by norm_num)
      (fun hx hd hh ux => tanMainU_spec TanKernel.kT_ok okT hx hd hh ux) _) _ _

def sinpi_p2NoFma : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p2", sinIR (Kernel.kSIR true) "sinpi_p2_nf_far" (farFn .sin (Kernel.kSIR true) "sinpi_p2_nf_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.sinpi_p2NoFma"
  sound := sinIR_spec (Kernel.kSIR_eval true) Kernel.kS_ok okS _
    (farFn_spec .sin (Kernel.kSIR_eval true) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec Kernel.kS_ok okS hx hd hh ux) _) _ _

def cospi_p2NoFma : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p2", cosIR (Kernel.kCIR true) "cospi_p2_nf_far" (farFn .cos (Kernel.kCIR true) "cospi_p2_nf_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.cospi_p2NoFma"
  sound := cosIR_spec (Kernel.kCIR_eval true) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (farFn_spec .cos (Kernel.kCIR_eval true) (by norm_num)
      (fun hx hd hh _ => cosMain_spec Kernel.kC_ok ok (by norm_num) hx hd hh) _) _ _

def tanpi_p2NoFma : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p2", tanIR (TanKernel.kTIR true) "tanpi_p2_nf_far" (farFn .tan (TanKernel.kTIR true) "tanpi_p2_nf_far").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.tanpi_p2NoFma"
  sound := tanIR_spec (TanKernel.kTIR_eval true) TanKernel.kT_ok okT _
    (farFn_spec .tan (TanKernel.kTIR_eval true) (by norm_num)
      (fun hx hd hh ux => tanMainU_spec TanKernel.kT_ok okT hx hd hh ux) _) _ _

end Mathri.Pi.F64.P2.Inst
