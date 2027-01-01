/-
The binary64 `acospi` tiers with FMA outside round-to-nearest, by the one faithful program of
`Mathri.Atanpi.F64.AnyMode.QuickFn` in the caller's mode (`Mathri.AltMode64`), in scalar code without the selects of its operands.
-/
module

public import Mathri.Atanpi.F64.AnyMode.QuickSpec
public import Mathri.Atanpi.F64.P0.AcosArcGen
public import Mathri.Atanpi.F64.P2.AcosGen
public import Mathri.Atanpi.F64.P26.AcosGen

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.QuickInst

def acospi_p0 : AltMode64 :=
  acqAlt F64.P0.AcosArcGen.p0 (by decide) "mathri_acospi_p0_any" "acospi_p0_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p0"

def acospi_p2 : AltMode64 :=
  acqAlt F64.P2.AcosGen.p2 (by decide) "mathri_acospi_p2_any" "acospi_p2_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p2"

def acospi_p26 : AltMode64 :=
  acqAlt F64.P26.AcosGen.p26 (by decide) "mathri_acospi_p26_any" "acospi_p26_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p26"

/-! Scalar code (`Mathri.Registry.altModes64On`). -/

def acospi_p0S : AltMode64 :=
  acqSAlt F64.P0.AcosArcGen.p0 (by decide) "mathri_acospi_p0_any" "acospi_p0_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p0S"

def acospi_p2S : AltMode64 :=
  acqSAlt F64.P2.AcosGen.p2 (by decide) "mathri_acospi_p2_any" "acospi_p2_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p2S"

def acospi_p26S : AltMode64 :=
  acqSAlt F64.P26.AcosGen.p26 (by decide) "mathri_acospi_p26_any" "acospi_p26_any_poly"
    "Mathri.Atanpi.F64.AnyMode.QuickInst.acospi_p26S"

end Mathri.Atanpi.F64.AnyMode.QuickInst
