/-
The binary64 `sinpi`, `cospi` and `tanpi` within `2^2` ulps, without a table (`Mathri.Pi.F64.P2.Kernel`,
`Mathri.Pi.F64.P2.TanKernel`), no axiom: one program with FMA and, on products and sums in its place, one without (`…NoFma`). Outside
`2^-60 ≤ |x| < 2^43` they call the slow path of the faithful programs.
-/
module

public import Mathri.Pi.F64.P2.Kernel
public import Mathri.Pi.F64.P2.TanKernel
public import Mathri.Pi.F64.Inst
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F64.P2.Inst

open Mathri.IR Mathri.Pi.Mod1D Mathri.Pi.F64.Inst Mathri.Sin.F64.TableData FloatLib.Floats

theorem ok : Kernel.ε * 2 ^ 53 ≤ 2 ^ (2 : ℤ) - 12 / 100 := by unfold Kernel.ε; norm_num

theorem slow_ok {w : PiFn} {f : Binary64 → Binary64} (h : PiSpec64 w f (some 0)) :
    PiSpec64 w f (some 2) :=
  piSpec64_weaken (a := .p 0) (b := .p 2) h (by decide)

def sinpi_p2 : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p2", sinIR (Kernel.kSIR false) "sinpi_p0_slow" (ppFn T.ws .sin "mathri_sinpi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.sinpi_p2"
  sound := sinIR_spec (Kernel.kSIR_eval false) Kernel.kS_ok (ok.trans (by norm_num)) _
    (slow_ok (ppFn_spec ker_ok d1_ok .sin _)) _ _

def cospi_p2 : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p2", cosIR (Kernel.kCIR false) "cospi_p0_slow" (ppFn T.ws .cos "mathri_cospi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.cospi_p2"
  sound := cosIR_spec (Kernel.kCIR_eval false) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (slow_ok (ppFn_spec ker_ok d1_ok .cos _)) _ _

def sinpi_p2NoFma : CertifiedPi64 where
  which := .sin
  fn := ⟨"mathri_sinpi_p2", sinIR (Kernel.kSIR true) "sinpi_p0_nf_slow" (ppnSinFn T.ws "mathri_sinpi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.sinpi_p2NoFma"
  sound := sinIR_spec (Kernel.kSIR_eval true) Kernel.kS_ok (ok.trans (by norm_num)) _
    (slow_ok (ppnSinFn_spec nf_ok _)) _ _

def cospi_p2NoFma : CertifiedPi64 where
  which := .cos
  fn := ⟨"mathri_cospi_p2", cosIR (Kernel.kCIR true) "cospi_p0_nf_slow" (ppnCosFn T.ws "mathri_cospi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.cospi_p2NoFma"
  sound := cosIR_spec (Kernel.kCIR_eval true) (by unfold Kernel.ε; norm_num) Kernel.kC_ok ok (by norm_num) _
    (slow_ok (ppnCosFn_spec nf_ok _)) _ _

def tanpi_p2 : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p2", tanIR (TanKernel.kTIR false) "tanpi_p0_slow" (ppFn T.ws .tan "mathri_tanpi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.tanpi_p2"
  sound := tanIR_spec (TanKernel.kTIR_eval false) TanKernel.kT_ok (by unfold TanKernel.ε; norm_num) _
    (slow_ok (ppFn_spec ker_ok d1_ok .tan _)) _ _

def tanpi_p2NoFma : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p2", tanIR (TanKernel.kTIR true) "tanpi_p0_nf_slow" (ppnTanFn T.ws "mathri_tanpi_p0").body⟩
  p := some 2
  theorem_ := "Mathri.Pi.F64.P2.Inst.tanpi_p2NoFma"
  sound := tanIR_spec (TanKernel.kTIR_eval true) TanKernel.kT_ok (by unfold TanKernel.ε; norm_num) _
    (slow_ok (ppnTanFn_spec nfp_ok _)) _ _

end Mathri.Pi.F64.P2.Inst
