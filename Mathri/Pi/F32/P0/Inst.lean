/-
`mathri_{sin,cos,tan}pif_p0`: the binary32 `sinpi`, `cospi` and `tanpi` on the tables and the kernel of
the correctly rounded `sinf` (`Mathri.Sin.F32.CR.Gen`), faithful in every rounding mode with no
axiom (`Mathri.Pi.pfFnG_spec`): the kernel with FMA (`sinpif_p0`, `cospif_p0`, `tanpif_p0`, and
`…_any`), and its FMA-free variant (`…_p0NoFma`, `…_p0NoFma_any`). The last
rounding is `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the other
modes. The positive path at the exact points is checked by evaluation in every mode, for each
kernel (`zero_fma`, `zero_plain`).
-/
module

public import Mathri.Pi.F32.P0.Spec
public import Mathri.Pi.F32.Inst

@[expose] public section

namespace Mathri.Pi.F32.P0.Inst

open Mathri.Sin Mathri.Pi Mathri.F64 Mathri.Sin.F32.CR.Gen
/-! The positive path at the exact points with the kernel `KerImpl.fma`, in each mode (checked in
parallel). -/
set_option maxRecDepth 100000 in
private theorem zero_fma_rn : pfZeroOKG1 .nearest (KerImpl.fma.F .nearest) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_fma_na : pfZeroOKG1 .nearestAway (KerImpl.fma.F .nearestAway) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_fma_rz : pfZeroOKG1 .towardZero (KerImpl.fma.F .towardZero) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_fma_ru : pfZeroOKG1 .up (KerImpl.fma.F .up) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_fma_rd : pfZeroOKG1 .down (KerImpl.fma.F .down) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_fma_ra : pfZeroOKG1 .away (KerImpl.fma.F .away) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.fma, crKFmaM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
theorem zero_fma : pfZeroOKG KerImpl.fma W := fun m => by
  cases m
  · exact zero_fma_rn
  · exact zero_fma_na
  · exact zero_fma_rz
  · exact zero_fma_ru
  · exact zero_fma_rd
  · exact zero_fma_ra

/-! The positive path at the exact points with the kernel `KerImpl.plain`, in each mode (checked in
parallel). -/
set_option maxRecDepth 100000 in
private theorem zero_plain_rn : pfZeroOKG1 .nearest (KerImpl.plain.F .nearest) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_plain_na : pfZeroOKG1 .nearestAway (KerImpl.plain.F .nearestAway) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_plain_rz : pfZeroOKG1 .towardZero (KerImpl.plain.F .towardZero) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_plain_ru : pfZeroOKG1 .up (KerImpl.plain.F .up) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_plain_rd : pfZeroOKG1 .down (KerImpl.plain.F .down) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
set_option maxRecDepth 100000 in
private theorem zero_plain_ra : pfZeroOKG1 .away (KerImpl.plain.F .away) W = true := by
  float_decide [pfZeroOKG1, pfExact, pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, pfRndBF, pfRndInfB,
    Mathri.F32.rndBF, Mathri.F32.rndWF, rndF, pfDiv64M, W]
theorem zero_plain : pfZeroOKG KerImpl.plain W := fun m => by
  cases m
  · exact zero_plain_rn
  · exact zero_plain_na
  · exact zero_plain_rz
  · exact zero_plain_ru
  · exact zero_plain_rd
  · exact zero_plain_ra

/-- The rounding error of the kernels in every mode. -/
theorem ker_fma : ∀ m, PfKerOK (KerImpl.fma.F m) := pfKerOK_fma
theorem ker_plain : ∀ m, PfKerOK (KerImpl.plain.F m) := pfKerOK_plain

/-- The faithful function with FMA, the same in every rounding mode. -/
def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := pfFnG .fma W .sin "mathri_sinpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.sinpif_p0"
  sound := pfFnG_spec_rn ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_fma .sin _

/-- **`sinpif_p0` is faithful in every rounding mode.** -/
theorem sinpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .sin (sinpif_p0.fn.runM m) (some 0) :=
  pfFnG_spec m ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_fma .sin _

/-- The FMA-free variant, the same in every rounding mode. -/
def sinpif_p0NoFma : CertifiedPi32 where
  which := .sin
  fn := pfFnG .plain W .sin "mathri_sinpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.sinpif_p0NoFma"
  sound := pfFnG_spec_rn ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_plain .sin _

/-- **`sinpif_p0NoFma` is faithful in every rounding mode.** -/
theorem sinpif_p0NoFma_any (m : Mathri.IR.Mode) : PiSpec32 .sin (sinpif_p0NoFma.fn.runM m) (some 0) :=
  pfFnG_spec m ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_plain .sin _

/-- The faithful function with FMA, the same in every rounding mode. -/
def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := pfFnG .fma W .cos "mathri_cospif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.cospif_p0"
  sound := pfFnG_spec_rn ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_fma .cos _

/-- **`cospif_p0` is faithful in every rounding mode.** -/
theorem cospif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .cos (cospif_p0.fn.runM m) (some 0) :=
  pfFnG_spec m ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_fma .cos _

/-- The FMA-free variant, the same in every rounding mode. -/
def cospif_p0NoFma : CertifiedPi32 where
  which := .cos
  fn := pfFnG .plain W .cos "mathri_cospif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.cospif_p0NoFma"
  sound := pfFnG_spec_rn ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_plain .cos _

/-- **`cospif_p0NoFma` is faithful in every rounding mode.** -/
theorem cospif_p0NoFma_any (m : Mathri.IR.Mode) : PiSpec32 .cos (cospif_p0NoFma.fn.runM m) (some 0) :=
  pfFnG_spec m ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_plain .cos _

/-- The faithful function with FMA, the same in every rounding mode. -/
def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := pfFnG .fma W .tan "mathri_tanpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.tanpif_p0"
  sound := pfFnG_spec_rn ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_fma .tan _

/-- **`tanpif_p0` is faithful in every rounding mode.** -/
theorem tanpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .tan (tanpif_p0.fn.runM m) (some 0) :=
  pfFnG_spec m ker_fma Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_fma .tan _

/-- The FMA-free variant, the same in every rounding mode. -/
def tanpif_p0NoFma : CertifiedPi32 where
  which := .tan
  fn := pfFnG .plain W .tan "mathri_tanpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.Inst.tanpif_p0NoFma"
  sound := pfFnG_spec_rn ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs
    zero_plain .tan _

/-- **`tanpif_p0NoFma` is faithful in every rounding mode.** -/
theorem tanpif_p0NoFma_any (m : Mathri.IR.Mode) : PiSpec32 .tan (tanpif_p0NoFma.fn.runM m) (some 0) :=
  pfFnG_spec m ker_plain Mathri.Pi.F32.Inst.inst Mathri.Pi.F32.Inst.sn Mathri.Pi.F32.Inst.cs zero_plain .tan _

end Mathri.Pi.F32.P0.Inst
