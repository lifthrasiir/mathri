/-
The binary64 `sinpi` and `cospi` within `2^26` ulps, without a table (`Mathri.Pi.F64.P26.Kernel`), no
axiom: one program with FMA and, on products and sums in its place, one without (`…NoFma`). Outside
`2^-60 ≤ |x| < 2^43` they call the slow path of the faithful programs. The FMA-free `cospi` is printed as `mathri_cospi_p26_poly`: x86 without FMA has a table
program `mathri_cospi_p26` beside it, faster in scalar code.
-/
module

public import Mathri.Pi.F64.P26.Kernel
public import Mathri.Pi.F64.Inst
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F64.P26.Inst

open Mathri.IR Mathri.Pi.Mod1D Mathri.Pi.F64.Inst Mathri.Sin.F64.TableData FloatLib.Floats

theorem ok : Kernel.ε * 2 ^ 53 ≤ 2 ^ (26 : ℤ) - 12 / 100 := by unfold Kernel.ε; norm_num

theorem slow_ok {w : PiFn} {f : Binary64 → Binary64} (h : PiSpec64 w f (some 0)) :
    PiSpec64 w f (some 26) :=
  piSpec64_weaken (a := .p 0) (b := .p 26) h (by decide)

def sinpi_p26 : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p26", sinIR (Kernel.kSIR false) "sinpi_p0_slow" (ppFn T.ws .sin "mathri_sinpi_p0").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.sinpi_p26"
  sound := sinIR_spec (Kernel.kSIR_eval false) Kernel.kS_ok (ok.trans (by norm_num)) _
    (slow_ok (ppFn_spec ker_ok d1_ok .sin _)) _ _

def cospi_p26 : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p26", cosIR (Kernel.kCIR false) "cospi_p0_slow" (ppFn T.ws .cos "mathri_cospi_p0").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.cospi_p26"
  sound := cosIR_spec (Kernel.kCIR_eval false) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (slow_ok (ppFn_spec ker_ok d1_ok .cos _)) _ _

def sinpi_p26NoFma : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p26", sinIR (Kernel.kSIR true) "sinpi_p0_nf_slow" (ppnSinFn T.ws "mathri_sinpi_p0").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.sinpi_p26NoFma"
  sound := sinIR_spec (Kernel.kSIR_eval true) Kernel.kS_ok (ok.trans (by norm_num)) _
    (slow_ok (ppnSinFn_spec nf_ok _)) _ _

def cospi_p26NoFma : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p26_poly", cosIR (Kernel.kCIR true) "cospi_p0_nf_slow" (ppnCosFn T.ws "mathri_cospi_p0").body⟩
  p := some 26
  theorem_ := "Mathri.Pi.F64.P26.Inst.cospi_p26NoFma"
  sound := cosIR_spec (Kernel.kCIR_eval true) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (slow_ok (ppnCosFn_spec nf_ok _)) _ _

end Mathri.Pi.F64.P26.Inst
