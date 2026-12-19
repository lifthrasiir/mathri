/-
`mathri_log10f_in`, the strict enclosure of `log10 x` in every rounding mode under the axiom of
`mathri_log10f_cr`, `Mathri.TMD.log10f_cell` (`Mathri.Log10.lgInCPFn_spec`): the kernel of
`mathri_log10f_cr` (`Mathri.Log10.F32.CR.GenFma` with FMA, `Mathri.Log10.F32.CR.Gen` without)
inside the interval shell `Mathri.Log2.l2InMIR`, with the exceptions of `mathri_log10f_cr` and the
inputs it evaluates in each mode listed with a binary64 strictly inside the cell of `log10 x`, and
the powers of ten with the binary64 `k`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Log10.F32.IN.CellSpec
public import Mathri.Log10.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Log10.Promise

@[expose] public section

namespace Mathri.Log10.F32.IN.Gen

open Mathri.Log10 Mathri.Log2 Mathri.CellPoly

/-- The exceptions of `mathri_log10f_cr`, then the inputs it evaluates, with binary64 values inside
their cells. -/
def Ex : List (ℕ × ℕ) := Mathri.Log10.F32.CR.Gen.E ++ Mathri.Log10.F32.CR.Gen.hard

/-- The listed inputs: `Ex`, then the powers of ten. -/
def E : List (ℕ × ℕ) := Ex ++ exactE

/-- The perfect hash of the listed words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x14529e07#32, 7⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

theorem excOK : lcpExcOK Ex Mathri.TMD.log10fCellNear = true := by
  have h1 := Mathri.Log10.F32.CR.Gen.excOK
  have h2 := Mathri.Log10.F32.CR.Gen.hardCell
  unfold lcpExcOK at h1 h2 ⊢
  rw [Ex, List.all_append, h1, h2, Bool.and_self]

set_option maxRecDepth 100000 in
theorem cover : (Mathri.Log10.F32.CR.Gen.hard.map Prod.fst ++
    (Mathri.Log10.F32.CR.Gen.E ++ exactE).map Prod.fst).all
      (fun w => ((Ex ++ exactE).map Prod.fst).contains w) = true := by
  decide +kernel

/-- `mathri_log10f_in` with FMA. -/
def fn : Mathri.IR.Fn1I :=
  lgInCPFn Mathri.Log10.F32.CR.Gen.W Mathri.Log10.F32.CR.GenFma.C E H "mathri_log10f_in"

/-- `mathri_log10f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I :=
  lgInCPFn Mathri.Log10.F32.CR.Gen.W Mathri.Log10.F32.CR.Gen.C E H "mathri_log10f_in"

/-- **`mathri_log10f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log10Spec32In (fn.runM m) :=
  lgInCPFn_spec Mathri.Log10.F32.CR.GenFma.ok Mathri.TMD.log10f_cell excOK cover hashOK _ m

/-- **`mathri_log10f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Log10Spec32In (fnNoFma.runM m) :=
  lgInCPFn_spec Mathri.Log10.F32.CR.Gen.ok Mathri.TMD.log10f_cell excOK cover hashOK _ m

/-- The enclosure with FMA. -/
def certified : CertifiedLog10fIn where
  fn := fn
  theorem_ := "Mathri.Log10.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def inNoFma : CertifiedLog10fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Log10.F32.IN.Gen.inNoFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_log10f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log10fIn
  onRun f := Log10Spec32In f
  promise_iff f := by
    show Log10Spec32In f.run ↔ Log10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log10.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log10.F32.IN.Gen.spec"

/-- `mathri_log10f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := log10fIn
  onRun f := Log10Spec32In f
  promise_iff f := by
    show Log10Spec32In f.run ↔ Log10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Log10.F32.IN.Gen.inNoFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Log10.F32.IN.Gen.specNoFma"

end Mathri.Log10.F32.IN.Gen
