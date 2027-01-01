/-
`mathri_erfc_cr` with FMA (docs/erfc.md): in round-to-nearest the program of `Mathri.Erfc.F64.CR.Row.Gen`, in the other
modes `Mathri.Erfc.erfcAnyDirFn`, the same rows with a rounding test in the caller's mode, and behind it the program of
every mode (`Mathri.Erfc.F64.CR.GenFma`).
-/
module

public import Mathri.Erfc.F64.CR.Row.Gen
public import Mathri.Erfc.F64.AnyMode.Fn
public import Mathri.Erfc.F64.AnyMode.Cert
public import Mathri.Erfc.F64.Row.Data
import Mathri.Erfc.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Erfc.F64.CR.DirInst

open Mathri.IR Mathri.Erf Mathri.Erfc Mathri.F64
open Mathri.Erfc.F64.Row

/-- The modes other than round-to-nearest. -/
def dirFn : Fn1D := erfcAnyDirFn Data.T GenFma.fn "erfc_cr_slow" "erfc_cr_far" "mathri_erfc_cr_dir"

/-- `mathri_erfc_cr`, with FMA. -/
def fn : Fn1D :=
  rowRn "mathri_erfc_cr" "erfc_cr_dir" (erfcRowIR true Data.T GenFma.fn "erfc_cr_slow" "erfc_cr_far") dirFn

/-- **`mathri_erfc_cr` with FMA rounds `erfc x` in every rounding mode `m`**, on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x) :
    IsRound m (FloatLib.Numerics.erfc (val x)) (fn.runM m x) := by
  by_cases hm : m = .nearest
  · have old := erfcRow_isRound true Cert.ok GenFma.isRound "erfc_cr_slow" "erfc_cr_far" "mathri_erfc_cr" m hx
    subst hm
    rw [Fn1D.runM_nearest] at old ⊢
    exact old
  · unfold fn
    rw [rowRn_runM _ _ hm]
    exact erfcAnyDirFn_isRound AnyMode.Cert.rows_ok (GenFma.isRound m hx)

/-- `mathri_erfc_cr` with FMA in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfcCR where
  fn := fn
  theorem_ := "Mathri.Erfc.F64.CR.DirInst.cr"
  sound := erfcRow_spec true Cert.ok GenFma.cr.sound "erfc_cr_slow" "erfc_cr_far" "mathri_erfc_cr"
  noFail x := by
    have h := erfcRowFn_noFail true Data.T "erfc_cr_slow" "erfc_cr_far" "mathri_erfc_cr" GenFma.cr.noFail x
    unfold Fn1D.fails erfcRowFn rowRn at h
    unfold Fn1D.fails fn rowRn
    simp only [Exp.failsP, Exp.evalP, Bool.false_or, ite_true] at h ⊢
    exact h

end Mathri.Erfc.F64.CR.DirInst
