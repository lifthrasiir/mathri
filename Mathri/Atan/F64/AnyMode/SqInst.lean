/-
The `_pN` of the binary64 `asin` and `acos` whose SPMD versions run `asinSqvFn` and `acosSqvFn` outside
round-to-nearest, in the caller's mode, on every finite input. In scalar code `p0` has a program on a table
(`Mathri.Registry.AnyNoFma.modesOn`), which the other names run as well.
-/
module

public import Mathri.Atan.F64.AnyMode.SqSpec
public import Mathri.Atan.Promise
public import Mathri.Atan.F64.P0.AcosNearInst
public import Mathri.Atan.F64.P0.GeoInst
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P26.Inst
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.SqInst

open Mathri.Atan

/-- The end of the finite doubles. -/
def wFin : BitVec 64 := 0x7ff0000000000000#64

/-- `c` with `asinSqvFn`, printed as `name`, outside round-to-nearest. -/
def asinAlt (c : CertifiedAsin) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asin, fun g => fun | .cr => AsinSpec64CR g | .p n => AsinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsin c, asinSqvFn name, wFin,
    fun m hm => asinSqv_alt hp c.sound name wFin m hm, thm⟩

/-- `c` with `acosSqvFn`, printed as `name`, outside round-to-nearest. -/
def acosAlt (c : CertifiedAcos) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acos, fun g => fun | .cr => AcosSpec64CR g | .p n => AcosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcos c, acosSqvFn name, wFin,
    fun m hm => acosSqv_alt hp c.sound name wFin m hm, thm⟩

def asin_p0 : AltMode64 :=
  asinAlt F64.P0.GeoInst.asin_p0 (by decide) "mathri_asin_p0_any" "Mathri.Atan.F64.AnyMode.SqInst.asin_p0"
def asin_p2 : AltMode64 :=
  asinAlt F64.P2.Inst.asin_p2 (by decide) "mathri_asin_p2_any" "Mathri.Atan.F64.AnyMode.SqInst.asin_p2"
def asin_p10 : AltMode64 :=
  asinAlt F64.P10.Inst.asin_p10 (by decide) "mathri_asin_p10_any" "Mathri.Atan.F64.AnyMode.SqInst.asin_p10"
def asin_p26 : AltMode64 :=
  asinAlt F64.P26.Inst.asin_p26 (by decide) "mathri_asin_p26_any" "Mathri.Atan.F64.AnyMode.SqInst.asin_p26"
def acos_p0 : AltMode64 :=
  acosAlt F64.P0.GeoInst.acos_p0 (by decide) "mathri_acos_p0_any" "Mathri.Atan.F64.AnyMode.SqInst.acos_p0"
def acos_p2 : AltMode64 :=
  acosAlt F64.P2.Inst.acos_p2 (by decide) "mathri_acos_p2_any" "Mathri.Atan.F64.AnyMode.SqInst.acos_p2"
def acos_p10 : AltMode64 :=
  acosAlt F64.P10.Inst.acos_p10 (by decide) "mathri_acos_p10_any" "Mathri.Atan.F64.AnyMode.SqInst.acos_p10"
def acos_p26 : AltMode64 :=
  acosAlt F64.P26.Inst.acos_p26 (by decide) "mathri_acos_p26_any" "Mathri.Atan.F64.AnyMode.SqInst.acos_p26"
/-- The same for `mathri_acos_p0_v`. -/
def acos_p0_v : AltMode64 :=
  acosAlt F64.P0.AcosNearInst.acos_p0 (by decide) "mathri_acos_p0_v_any"
    "Mathri.Atan.F64.AnyMode.SqInst.acos_p0_v"
/-- The same for `mathri_acos_p2_v`. -/
def acos_p2_v : AltMode64 :=
  acosAlt F64.P0.AcosNearInst.acos_p2 (by decide) "mathri_acos_p2_v_any"
    "Mathri.Atan.F64.AnyMode.SqInst.acos_p2_v"
/-- The same for `mathri_acos_p10_v`. -/
def acos_p10_v : AltMode64 :=
  acosAlt F64.P0.AcosNearInst.acos_p10 (by decide) "mathri_acos_p10_v_any"
    "Mathri.Atan.F64.AnyMode.SqInst.acos_p10_v"
/-- The same for `mathri_acos_p26_v`. -/
def acos_p26_v : AltMode64 :=
  acosAlt F64.P0.AcosNearInst.acos_p26 (by decide) "mathri_acos_p26_v_any"
    "Mathri.Atan.F64.AnyMode.SqInst.acos_p26_v"

end Mathri.Atan.F64.AnyMode.SqInst
