/-
The binary64 `sinpi` and `cospi` within `2^26` ulps, without a table (`Mathri.Pi.F64.P26.Kernel`), no axiom:
one program with FMA and, on products and sums in its place, one without (`…NoFma`). The FMA-free `cospi` is
printed as `mathri_cospi_p26_poly`: x86 without FMA has a table program `mathri_cospi_p26` beside it, faster in
scalar code. Outside `2^-60 ≤ |x| < 2^43` they
call the program for every argument on the same kernel (`Mathri.Pi.Mod1D.farFn`).
-/
module

public import Mathri.Pi.F64.P26.Kernel
public import Mathri.Pi.F64.Mod1.Far

@[expose] public section

namespace Mathri.Pi.F64.P26.Inst

open Mathri.Pi.Mod1D

theorem ok : Kernel.ε * 2 ^ 53 ≤ 2 ^ (26 : ℤ) - 12 / 100 := by unfold Kernel.ε; norm_num

theorem okS : Kernel.ε * 2 ^ 53 ≤ 2 ^ (26 : ℤ) := ok.trans (by norm_num)

def sinpi_p26 : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p26", sinIR (Kernel.kSIR false) "sinpi_p26_far" (farFn .sin (Kernel.kSIR false) "sinpi_p26_far").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.sinpi_p26"
  sound := sinIR_spec (Kernel.kSIR_eval false) Kernel.kS_ok okS _
    (farFn_spec .sin (Kernel.kSIR_eval false) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec Kernel.kS_ok okS hx hd hh ux) _) _ _

def cospi_p26 : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p26", cosIR (Kernel.kCIR false) "cospi_p26_far" (farFn .cos (Kernel.kCIR false) "cospi_p26_far").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.cospi_p26"
  sound := cosIR_spec (Kernel.kCIR_eval false) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (farFn_spec .cos (Kernel.kCIR_eval false) (by norm_num)
      (fun hx hd hh _ => cosMain_spec Kernel.kC_ok ok (by norm_num) hx hd hh) _) _ _

def sinpi_p26NoFma : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p26", sinIR (Kernel.kSIR true) "sinpi_p26_nf_far" (farFn .sin (Kernel.kSIR true) "sinpi_p26_nf_far").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.sinpi_p26NoFma"
  sound := sinIR_spec (Kernel.kSIR_eval true) Kernel.kS_ok okS _
    (farFn_spec .sin (Kernel.kSIR_eval true) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec Kernel.kS_ok okS hx hd hh ux) _) _ _

def cospi_p26NoFma : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p26_poly", cosIR (Kernel.kCIR true) "cospi_p26_nf_far" (farFn .cos (Kernel.kCIR true) "cospi_p26_nf_far").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.cospi_p26NoFma"
  sound := cosIR_spec (Kernel.kCIR_eval true) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (farFn_spec .cos (Kernel.kCIR_eval true) (by norm_num)
      (fun hx hd hh _ => cosMain_spec Kernel.kC_ok ok (by norm_num) hx hd hh) _) _ _

end Mathri.Pi.F64.P26.Inst
