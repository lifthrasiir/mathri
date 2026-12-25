/-
The binary64 `tanpi` within `2^19` ulps, without a table (`Mathri.Pi.F64.P19.TanKernel`), no axiom: one
program with FMA and, on products and sums in its place, one without (`…NoFma`). Outside
`2^-60 ≤ |x| < 2^43` they call the slow path of the faithful programs.
-/
module

public import Mathri.Pi.F64.P19.TanKernel
public import Mathri.Pi.F64.Inst
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F64.P19.Inst

open Mathri.IR Mathri.Pi.Mod1D Mathri.Pi.F64.Inst Mathri.Sin.F64.TableData FloatLib.Floats

theorem slow_ok {w : PiFn} {f : Binary64 → Binary64} (h : PiSpec64 w f (some 0)) :
    PiSpec64 w f (some 19) :=
  piSpec64_weaken (a := .p 0) (b := .p 19) h (by decide)

def tanpi_p19 : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p19", tanIR (TanKernel.kTIR false) "tanpi_p0_slow" (ppFn T.ws .tan "mathri_tanpi_p0").body⟩
  p := some 19
  theorem_ := "Mathri.Pi.F64.P19.Inst.tanpi_p19"
  sound := tanIR_spec (TanKernel.kTIR_eval false) TanKernel.kT_ok (by unfold TanKernel.ε; norm_num) _
    (slow_ok (ppFn_spec ker_ok d1_ok .tan _)) _ _

def tanpi_p19NoFma : CertifiedPi64 where
  which := .tan
  fn := ⟨"mathri_tanpi_p19", tanIR (TanKernel.kTIR true) "tanpi_p0_nf_slow" (ppnTanFn T.ws "mathri_tanpi_p0").body⟩
  p := some 19
  theorem_ := "Mathri.Pi.F64.P19.Inst.tanpi_p19NoFma"
  sound := tanIR_spec (TanKernel.kTIR_eval true) TanKernel.kT_ok (by unfold TanKernel.ε; norm_num) _
    (slow_ok (ppnTanFn_spec nfp_ok _)) _ _

end Mathri.Pi.F64.P19.Inst
