/-
`mathri_cosh_cr`: the correctly rounded binary64 `cosh` in two stages (`Mathri.Sinh.quickCoshFn`), the
second of which is the program on a double-double kernel (`Mathri.Sinh.F64.CR.Inst.cosh_cr`, by itself
the work version `Mathri.Sinh.F64.CR.GenCoshDd`). Under `Mathri.TMD.cosh_tmd`, which only the second
stage needs.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.CR.HypQuick
public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCoshCR where
  fn := quickCoshFn QuickHData.H512 Inst.cosh_cr.fn "cosh_cr_full" "mathri_cosh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenCosh.certified"
  sound := quickCoshFn_spec QuickHData.tabOK QuickHData.shortOK Inst.cosh_cr.sound _ _

end Mathri.Sinh.F64.CR.GenCosh
