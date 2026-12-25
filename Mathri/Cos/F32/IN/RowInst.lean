/-
`mathri_cosf_in` with the row kernel of `mathri_cosf_cr` and the neighbour test in round-to-nearest-even
(`Mathri.Sin.F32.IN.Quick`), the program of `Mathri.Cos.F32.IN.Gen` where these do not serve, and the
CellPoly program in the other modes, as `Mathri.Cos.F32.IN.Inst`.

It is faster than `Inst` in scalar code, but a row is eight gathers per lane, so its x8 and x16 versions are
slower. It stays unregistered until an `in` can have an SPMD program of its own (docs/optimizing.md).
-/
module

public import Mathri.Cos.F32.IN.Inst
public import Mathri.Sin.F32.IN.Quick

@[expose] public section

namespace Mathri.Cos.F32.IN.RowInst

open Mathri.Sin
open Mathri.Cos.F32.IN.Inst (cellFn cellFnSpec)

/-- The row kernel with the neighbour test in round-to-nearest-even; the earlier program where it
does not serve. -/
def rowFn : Mathri.IR.Fn1I :=
  ⟨"mathri_cosf_in", Sin.Row.scInIR true Mathri.Cos.F32.IN.Gen.certified.fn "cosf_in_slow"⟩

theorem rowFnSpec : Mathri.Cos.CosSpec32In rowFn.run := by
  have e : rowFn.run = Sin.Row.scInFn true Mathri.Cos.F32.IN.Gen.certified.fn.run :=
    funext fun x => Sin.Row.scInIR_run _ _ _ _ x
  rw [e]
  exact Sin.Row.scInFn_cos Mathri.Cos.F32.IN.Gen.certified.sound

/-- The row program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_cosf_in" rowFn cellFn

theorem spec (m : Mathri.IR.Mode) : Mathri.Cos.CosSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ rowFnSpec (fun m _ => cellFnSpec m) m

/-- The enclosure of `cos x`. -/
def cosf_in : Mathri.Cos.CertifiedCosfIn where
  fn := fn
  theorem_ := "Mathri.Cos.F32.IN.RowInst.cosf_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_cosf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := Mathri.Cos.cosfIn
  onRun f := Mathri.Cos.CosSpec32In f
  promise_iff f := by
    show Mathri.Cos.CosSpec32In f.run ↔ Mathri.Cos.CosSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Cos.F32.IN.RowInst.cosf_in"
  anyMode := spec
  theorem_ := "Mathri.Cos.F32.IN.RowInst.spec"

end Mathri.Cos.F32.IN.RowInst
