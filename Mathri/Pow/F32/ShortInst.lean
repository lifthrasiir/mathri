/-
The binary32 `pow` and `powr` at `p0`, `p7` and `p14` with FMA on the short kernel of `Mathri.Pow.F32.ShortKer`:
the functions of `Mathri.Pow.F32.ClampInst`, under the same C names, on fewer operations. No axiom but those of
the programs they call cold.
-/
module

public import Mathri.Pow.F32.ShortKer
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F32.ShortInst

open Mathri.Pow Mathri.Pow.F32.Fast Mathri.Pow.F32.Short

theorem ends0 : EndsS t0 (fkExp Exp2.F64.P0.Data.T256) := by unfold EndsS; decide +kernel
theorem ends7 : EndsS t7 (fkExp Exp2.F64.P0.Data.T256) := by unfold EndsS; decide +kernel
theorem ends14 : EndsS t14 (fkExp Exp2.F64.P0.Data.T256) := by unfold EndsS; decide +kernel

def powf_p0_f64 : CertifiedPowf :=
  powfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) ends0 "mathri_powf_p0_f64" "powf_p0_full"
    "Mathri.Pow.F32.ShortInst.powf_p0_f64" P0.Inst.powf_p0 (by decide)

def powf_p7 : CertifiedPowf :=
  powfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn ends7 "mathri_powf_p7" "powf_p0_full"
    "Mathri.Pow.F32.ShortInst.powf_p7" P0.Inst.powf_p0 (by decide)

def powf_p14_f64 : CertifiedPowf :=
  powfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn ends14 "mathri_powf_p14_f64" "powf_p0_full"
    "Mathri.Pow.F32.ShortInst.powf_p14_f64" P0.Inst.powf_p0 (by decide)

def powrf_p0_f64 : CertifiedPowrf :=
  powrfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) ends0 "mathri_powrf_p0_f64" "powrf_p0_full"
    "Mathri.Pow.F32.ShortInst.powrf_p0_f64" P0.Inst.powrf_p0 (by decide)

def powrf_p7 : CertifiedPowrf :=
  powrfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn ends7 "mathri_powrf_p7" "powrf_p0_full"
    "Mathri.Pow.F32.ShortInst.powrf_p7" P0.Inst.powrf_p0 (by decide)

def powrf_p14_f64 : CertifiedPowrf :=
  powrfS Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn ends14 "mathri_powrf_p14_f64" "powrf_p0_full"
    "Mathri.Pow.F32.ShortInst.powrf_p14_f64" P0.Inst.powrf_p0 (by decide)

end Mathri.Pow.F32.ShortInst
