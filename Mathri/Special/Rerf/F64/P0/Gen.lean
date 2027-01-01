/-
`mathri_rerf_p0` (docs/rerf.md): the faithful binary64 `1/erf` on the rows of `mathri_erf_cr`'s first stage
(`Mathri.Special.Rerf.F64.rerfFn`), with FMA (`certified`) and without (`noFma`), and the program with FMA of the
directed modes (`alt`). No axiom.
-/
module

public import Mathri.Special.Rerf.F64.Spec
public import Mathri.Special.Rerf.F64.AnyMode.Spec
public import Mathri.Special.Rerf.Promise
public import Mathri.Erf.F64.Row.Cert
public import Mathri.Erf.F64.AnyMode.Cert

@[expose] public section

namespace Mathri.Special.Rerf.F64.P0.Gen

open Mathri.Special.Rerf Mathri.Special.Rerf.F64

/-- `mathri_rerf_p0` with FMA. -/
def certified : Certified64 :=
  ⟨rerfFn true Mathri.Erf.F64.Row.Data.T "mathri_rerf_p0", 0, "Mathri.Special.Rerf.F64.P0.Gen.certified",
    rerfFn_spec true Mathri.Erf.F64.Row.Cert.ok _⟩

/-- `mathri_rerf_p0` without FMA. -/
def noFma : Certified64 :=
  ⟨rerfFn false Mathri.Erf.F64.Row.Data.T "mathri_rerf_p0", 0, "Mathri.Special.Rerf.F64.P0.Gen.noFma",
    rerfFn_spec false Mathri.Erf.F64.Row.Cert.ok _⟩

theorem rows_ok : Mathri.Erf.NfRowsOK true Mathri.Erf.F64.Row.Data.T :=
  ⟨Mathri.Erf.F64.AnyMode.Cert.cells, 8, 100, 16, 1 / 2 ^ 66, Mathri.Erf.F64.AnyMode.Cert.z⟩

/-- `mathri_rerf_p0` with FMA outside round-to-nearest, on every finite input. -/
def alt : AltMode64 where
  F := rerf64
  onRun g := fun | .cr => Spec64CR g | .p n => Spec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRerf certified
  alt := rerfAnyFn Mathri.Erf.F64.Row.Data.T "mathri_rerf_p0_any"
  bound := 0x7ff0000000000000#64
  anyMode _ hm := rerfAny_spec certified.sound rows_ok _ hm
  theorem_ := "Mathri.Special.Rerf.F64.P0.Gen.alt"

end Mathri.Special.Rerf.F64.P0.Gen
