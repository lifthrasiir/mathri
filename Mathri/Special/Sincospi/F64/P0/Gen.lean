/-
`mathri_sincospi_p0`: the binary64 `sin(πx)` and `cos(πx)` of one argument, each faithful, on every input,
with no axiom: the reduction of `mathri_sinpi_p0` and `mathri_cospi_p0` (`Mathri.Pi.F64.RowInst`) once, then
their kernel on the rows `i` and `i + 64`. Each result is that of the function alone.
-/
module

public import Mathri.Special.Sincospi.Spec
public import Mathri.Pi.F64.RowInst
public import Mathri.Pi.F64.NoFma.RowInst

@[expose] public section

namespace Mathri.Special.Sincospi

open Mathri.IR Mathri.Pi Mathri.F64 FloatLib.Floats

/-- The program, over a kernel `e` and two whole programs elsewhere, called as `hint` says. -/
def scpIR (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (sinS cosS : Fn1D)
    (sname cosname slowname : String) (hint : Inline := .cold) : Exp [.f64] (.tup [.f64, .f64]) :=
  rowShellIR (.tcons (rowExactIR false) (.tcons (rowExactIR true) .tnil))
    (.tcons (rowRestIR cname e false (.add64 (v# 1) (v# 0)))
      (.tcons (rowRestIR cname e true (.add64 (v# 1) (v# 0))) .tnil)) slowname
    (.tcons (.call (ps := [.f64]) sname hint sinS.body (.tcons (v# 0) .tnil) (params := ["x"]))
      (.tcons (.call (ps := [.f64]) cosname hint cosS.body (.tcons (v# 0) .tnil) (params := ["x"])) .tnil)) hint

def scpFn (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (sinS cosS : Fn1D)
    (sname cosname slowname name : String) (hint : Inline := .cold) : Fn1DI :=
  ⟨name, scpIR cname e sinS cosS sname cosname slowname hint⟩

/-- Each result is that of the function alone. -/
theorem scpFn_run (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (sinS cosS : Fn1D)
    (sname cosname slowname name : String) (hint : Inline) (x : Binary64) :
    (scpFn cname e sinS cosS sname cosname slowname name hint).run x =
      ((rowP0Fn cname e false sinS sname name hint).run x, (rowP0Fn cname e true cosS cosname name hint).run x) := by
  unfold scpFn Fn1DI.run Fn1D.run Exp.eval scpIR rowP0Fn rowShellFn rowShellIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs <;> rfl

namespace F64.P0.Gen

open Mathri.Pi.F64.RowsData Mathri.Pi.F64.Inst Mathri.Sin.F64.TableData

def p0 : Certified64 where
  fn := scpFn "pi64_row" (rowKerIR W) Pi.F64.RowInst.sinpi_p0Far Pi.F64.RowInst.cospi_p0Far
    "sinpi_p0_far" "cospi_p0_far" "sincospi_p0_far" "mathri_sincospi_p0" .dontCare
  theorem_ := "Mathri.Special.Sincospi.F64.P0.Gen.p0"
  sound := by
    rw [funext (scpFn_run _ _ _ _ _ _ _ _ _)]
    exact ⟨Pi.F64.RowInst.sinpi_p0.sound, Pi.F64.RowInst.cospi_p0.sound⟩

def p0NoFma : Certified64 where
  fn := scpFn "pi64_row_nf" (rowKerNIR W) sinpi_p0NoFma.fn cospi_p0NoFma.fn
    "sinpi_p0_nf_full" "cospi_p0_nf_full" "sincospi_p0_nf_slow" "mathri_sincospi_p0"
  theorem_ := "Mathri.Special.Sincospi.F64.P0.Gen.p0NoFma"
  sound := by
    rw [funext (scpFn_run _ _ _ _ _ _ _ _ _)]
    exact ⟨Pi.F64.NoFma.RowInst.sinpi_p0.sound, Pi.F64.NoFma.RowInst.cospi_p0.sound⟩

end F64.P0.Gen

end Mathri.Special.Sincospi
