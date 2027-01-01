/-
`mathri_sincpi_p0`: the binary64 `sin(πx)/(πx)` within an ulp on every input, with no axiom: `certifiedFma`
with FMA (`Mathri.Special.Sincpi.F64.RowFn`), `certified` without (`Mathri.Special.Sincpi.F64.Fn`). The binary32 programs that serve both kinds of targets call `certified`.
-/
module

public import Mathri.Special.Sincpi.F64.Fn
public import Mathri.Special.Sincpi.F64.RowFn
public import Mathri.Pi.F64.RowsData
import Mathri.Special.Sincpi.F64.RowSpec
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Special.Sincpi.F64.P0.Gen

open Mathri.F64

set_option linter.concreteInstances false

/-- The FMA-free program. -/
def certified : CertifiedSincpi64 where
  fn := @pdFn .no "mathri_sincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F64.P0.Gen.certified"
  sound := @pdFn_spec .no _

/-- The same with FMA, for the inputs out of the kernel's range. -/
def slowFma : IR.Fn1D := @pdFn .yes "sincpi_p0_slow"

theorem fma_sound : SincpiSpec64
    (rowSincFn Mathri.Pi.F64.RowsData.W slowFma "sincpi_p0_slow" "mathri_sincpi_p0").run 0 :=
  rowSincFn_spec (Mathri.Pi.rowKer_ok Mathri.Sin.F64.TableData.T_ok Mathri.Sin.d1TabCR_ok
    Mathri.Pi.F64.RowsData.rows_ok) (@pdFn_spec .yes _) _ _

/-- The program with FMA. -/
def certifiedFma : CertifiedSincpi64 where
  fn := rowSincFn Mathri.Pi.F64.RowsData.W slowFma "sincpi_p0_slow" "mathri_sincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F64.P0.Gen.certifiedFma"
  sound := fma_sound

end Mathri.Special.Sincpi.F64.P0.Gen
