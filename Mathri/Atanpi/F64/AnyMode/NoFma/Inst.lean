/-
Registration of the FMA-free programs of binary64 `atanpi`, `asinpi` and `acospi` in every rounding
mode: the `_pN` programs run `anpFn`, `ansFn` and `ancFn` on every finite input (`Mathri.AltMode64`),
`_cr` first tries `anpCRFn` (from `2^-1019` on), `ansCRFn` (from `2^-1019` to `1`) or `ancCRFn` (below
`1`) (`Mathri.AltDir64`), and `atanpi_in`, `asinpi_in` and `acospi_in` run `anpInFn`, `ansInFn` and
`ancInFn` on every input (`Mathri.AnyModeIn`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Scaled
public import Mathri.Atanpi.F64.AnyMode.NoFma.In
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P0.NoFma
public import Mathri.Atanpi.F64.P3.AsinGen
public import Mathri.Atanpi.F64.P3.AcosGen
public import Mathri.Atanpi.F64.P27.AsinGen
public import Mathri.Atanpi.F64.P27.AcosGen
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
import Mathri.Atan.F64.AnyMode.ArcSpec

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- `c` with `anpFn`, printed as `name`, outside round-to-nearest. -/
def atanpiAlt (c : CertifiedAtanpi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨atanpi, fun g => fun | .cr => AtanpiSpec64CR g | .p n => AtanpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtanpi c, anpFn name, wAnfInf,
    fun m hm => atanpi_alt_nf_spec hp c.sound name m hm, thm⟩

def atanpi_p0 : AltMode64 :=
  atanpiAlt F64.P0.NoFma.atanpi_p0 (by decide) "mathri_atanpi_p0_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.atanpi_p0"

/-- `c` with `ansFn`, printed as `name`, outside round-to-nearest. -/
def asinpiAlt (c : CertifiedAsinpi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asinpi, fun g => fun | .cr => AsinpiSpec64CR g | .p n => AsinpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsinpi c, ansFn name, wAnfInf,
    fun m hm => asinpi_alt_nf_spec hp c.sound name m hm, thm⟩

def asinpi_p0 : AltMode64 :=
  asinpiAlt F64.P0.NoFma.asinpi_p0 (by decide) "mathri_asinpi_p0_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.asinpi_p0"

def asinpi_p3 : AltMode64 :=
  asinpiAlt F64.P3.AsinGen.p3NoFma (by decide) "mathri_asinpi_p3_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.asinpi_p3"

def asinpi_p27 : AltMode64 :=
  asinpiAlt F64.P27.AsinGen.p27NoFma (by decide) "mathri_asinpi_p27_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.asinpi_p27"

/-- `c` with `ancFn`, printed as `name`, outside round-to-nearest. -/
def acospiAlt (c : CertifiedAcospi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, ancFn name, wAnfInf,
    fun m hm => acospi_alt_nf_spec hp c.sound name m hm, thm⟩

def acospi_p0 : AltMode64 :=
  acospiAlt F64.P0.NoFma.acospi_p0 (by decide) "mathri_acospi_p0_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.acospi_p0"

def acospi_p3 : AltMode64 :=
  acospiAlt F64.P3.AcosGen.p3NoFma (by decide) "mathri_acospi_p3_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.acospi_p3"

def acospi_p27 : AltMode64 :=
  acospiAlt F64.P27.AcosGen.p27NoFma (by decide) "mathri_acospi_p27_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.acospi_p27"

/-- `mathri_atanpi_cr` without FMA in the directed modes on the finite inputs from `2^-1019` on. -/
def atanpiDir : AltDir64 where
  func := "atanpi"
  F := .mk atanpiR
  alt := anpCRFn "mathri_atanpi_cr_any_nf"
  lo := 0x0040000000000000#64
  bound := wAnfInf
  anyMode := fun m hm x hx hl _ => by
    rw [anpCRFn_runM, Erased.out_mk]
    refine anpCR_spec hm hx ?_
    unfold alt64Cond at hl
    change ¬ (absW x).toNat < 0x0040000000000000 at hl
    rw [sp64_absW] at hl
    omega
  theorem_ := "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.atanpiDir"

/-- `mathri_asinpi_cr` without FMA in the directed modes on `2^-1019 ≤ |x| < 1`. -/
def asinpiDir : AltDir64 where
  func := "asinpi"
  F := .mk asinpiR
  alt := ansCRFn "mathri_asinpi_cr_any_nf"
  spmd := some ⟨Scaled.fn "mathri_asinpi_cr_any_nf", fun m hm x hx hl hc => by
    rw [Scaled.fn_runM, Erased.out_mk]
    exact Scaled.run_spec hm hx (ar_hi_cond hc).2 (not_lt.mp hl)⟩
  lo := 0x0040000000000000#64
  bound := wArHi
  anyMode := fun m hm x hx hl hc => by
    rw [ansCRFn_runM, Erased.out_mk]
    refine ansCR_spec hm hx (ar_hi_cond hc).2 ?_
    unfold alt64Cond at hl
    change ¬ (absW x).toNat < 0x0040000000000000 at hl
    rw [sp64_absW] at hl
    omega
  theorem_ := "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.asinpiDir"

/-- `mathri_acospi_cr` without FMA in the directed modes on `|x| < 1`. -/
def acospiDir : AltDir64 where
  func := "acospi"
  F := .mk acospiR
  alt := ancCRFn "mathri_acospi_cr_any_nf"
  lo := 0#64
  bound := wArHi
  anyMode := fun m hm x hx _ hc => by
    rw [ancCRFn_runM, Erased.out_mk]
    exact ancCR_spec hm hx (ar_hi_cond hc).2
  theorem_ := "Mathri.Atanpi.F64.AnyMode.NoFma.Inst.acospiDir"

/-- `mathri_atanpi_in` without FMA in every rounding mode. -/
def atanpiInAny : AnyModeIn where
  F := atanpiIn
  onRun f := AtanpiSpec64In f
  promise_iff f := by
    show AtanpiSpec64In f.run ↔ AtanpiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := anpInFn "mathri_atanpi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.anpIn_spec"
  anyMode := anpIn_spec "mathri_atanpi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.anpIn_spec"

/-- `mathri_asinpi_in` without FMA in every rounding mode. -/
def asinpiInAny : AnyModeIn where
  F := asinpiIn
  onRun f := AsinpiSpec64In f
  promise_iff f := by
    show AsinpiSpec64In f.run ↔ AsinpiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := ansInFn "mathri_asinpi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.ansIn_spec"
  anyMode := ansIn_spec "mathri_asinpi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.ansIn_spec"

/-- `mathri_acospi_in` without FMA in every rounding mode. -/
def acospiInAny : AnyModeIn where
  F := acospiIn
  onRun f := AcospiSpec64In f
  promise_iff f := by
    show AcospiSpec64In f.run ↔ AcospiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := ancInFn "mathri_acospi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.ancIn_spec"
  anyMode := ancIn_spec "mathri_acospi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.ancIn_spec"

end Mathri.Atanpi.F64.AnyMode.NoFma.Inst
