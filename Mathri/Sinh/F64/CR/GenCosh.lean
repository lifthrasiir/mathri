/-
`mathri_cosh_cr`: the correctly rounded binary64 `cosh` in three stages: a short kernel
(`Mathri.Sinh.quickCoshFn`), a double-double one (`Mathri.Sinh.midCoshFn`), and the program with an integer path
(`Mathri.Sinh.F64.CR.Inst.cosh_cr`, by itself the work version `Mathri.Sinh.F64.CR.GenCoshDd`). Under
`Mathri.TMD.cosh_tmd`, which only the third needs.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Sinh.F64.CR.HypQuick
public import Mathri.Sinh.F64.CR.Inst
public import Mathri.Sinh.F64.CR.Mid

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCoshCR where
  fn := quickCoshFn QuickHData.H512
    (midCoshFn Mathri.Exp2.F64.P0.Data.T256 Inst.cosh_cr.fn "cosh_cr_full" "cosh_cr_mid")
    "cosh_cr_mid" "mathri_cosh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.GenCosh.certified"
  sound := quickCoshFn_spec QuickHData.tabOK QuickHData.shortOK
    (midCoshFn_spec Mathri.Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
      Inst.cosh_cr.sound _ _) _ _

end Mathri.Sinh.F64.CR.GenCosh
