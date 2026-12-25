/-
`mathri_cosh_cr` without FMA: a short first stage (`Mathri.Sinh.nfCoshQFn`) in front of
`Mathri.Sinh.F64.NoFma.cosh_crNoFma`, which alone needs the axiom `Mathri.TMD.cosh_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.CR.NoFma.HypQuick
public import Mathri.Sinh.F64.NoFma

@[expose] public section

namespace Mathri.Sinh.F64.CR.NoFma.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCoshCR where
  fn := nfCoshQFn QuickHData.H512 F64.NoFma.cosh_crNoFma.fn "cosh_cr_nf_full" "mathri_cosh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.NoFma.GenCosh.certified"
  sound := nfCoshQFn_spec QuickHData.tabOK QuickHData.shortOK F64.NoFma.cosh_crNoFma.sound _ _

end Mathri.Sinh.F64.CR.NoFma.GenCosh
