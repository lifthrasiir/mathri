/-
The binary32 `log` (`Mathri.Log.F32.Fn`): `mathri_logf_p0`, faithful in every rounding mode with no
axiom (`Mathri.Log.F32.P0.Fn`, `Mathri.Log.F32.AnyMode.Spec`; its FMA-free variant in
round-to-nearest), and `mathri_logf_cr`, correctly rounded under `Mathri.TMD.logf_tmd`, with
its 27 hard cases as exceptions.
Each kernel is the binary32 `log2`'s of the same accuracy, with its checked coefficients and tables
(`Mathri.Log2.F32.Inst`).
-/
module

public import Mathri.Log.F32.P0.NoFma
public import Mathri.Log.F32.AnyMode.Spec
public import Mathri.Log2.F32.Inst

@[expose] public section

namespace Mathri.Log.F32.Inst

open Mathri.Log Mathri.Log2 Mathri.F64

/-- The words of `log2f`. -/
abbrev W : L2Words := Mathri.Log2.F32.Inst.W

/-- The hard cases of the axiom, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.logfHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.logfHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/exhash.py --list logfHard`). -/
def exH : Mathri.IR.ExHash := ⟨0x8b4e5a09#32, 6⟩

theorem exH_ok : exH.use ex = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : lfHardOK W ex Mathri.TMD.logfHard = true := by
  float_decide [lfHardOK, l2Shell, Mathri.Exp2.e2ExF, lfKerF, l2KerF, l2KerG, l2PolyTail, l2PolyF,
    l2Tab, extF, rndF,
    cvt64F, f64w, wAdd, w1024, wOne, wLn2, W, Mathri.Log2.F32.Inst.W, ex, Mathri.TMD.logfHard]

/-- The faithful function, in every rounding mode. -/
def p0 : CertifiedLogf where
  fn := lfqFnW W Mathri.Log2.F32.Inst.q1 Mathri.Log2.F32.Inst.q2 Mathri.Log2.F32.Inst.q3
    "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.Inst.p0"
  sound := lfqFnW_faithful_rn Mathri.Log2.F32.Inst.inst.tab Mathri.Log2.F32.Inst.qinst _

/-- `p0` is faithful in every rounding mode. -/
theorem p0_any (m : Mathri.IR.Mode) : LogSpec32 (p0.fn.runM m) 0 :=
  lfqFnW_faithful Mathri.Log2.F32.Inst.inst.tab Mathri.Log2.F32.Inst.qinst _ m

/-- The FMA-free variant of the faithful function. -/
def p0NoFma : CertifiedLogf where
  fn := lfnFn W Mathri.Log2.F32.Inst.q1 Mathri.Log2.F32.Inst.q2 Mathri.Log2.F32.Inst.q3
    "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.Inst.p0NoFma"
  sound := lfnFn_faithful Mathri.Log2.F32.Inst.inst.tab Mathri.Log2.F32.Inst.qinst _

/-- The correctly rounded function. -/
def cr : CertifiedLogfCR where
  fn := lfFn W ex "mathri_logf_cr" exH
  theorem_ := "Mathri.Log.F32.Inst.cr"
  sound := lfFn_cr Mathri.Log2.F32.Inst.inst ex _ ex_ok Mathri.TMD.logf_tmd hard_ok

end Mathri.Log.F32.Inst
