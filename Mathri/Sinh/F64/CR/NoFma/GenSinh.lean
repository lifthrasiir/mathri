/-
`mathri_sinh_cr` without FMA: a short first stage (`Mathri.Sinh.nfSinhQFn`) in front of
`Mathri.Sinh.F64.NoFma.sinh_crNoFma`, which alone needs the axiom `Mathri.TMD.sinh_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.CR.NoFma.HypQuick
public import Mathri.Sinh.F64.NoFma

@[expose] public section

namespace Mathri.Sinh.F64.CR.NoFma.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinhCR where
  fn := nfSinhQFn QuickHData.H512 F64.NoFma.sinh_crNoFma.fn "sinh_cr_nf_full" "mathri_sinh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.NoFma.GenSinh.certified"
  sound := nfSinhQFn_spec QuickHData.tabOK QuickHData.shortOK F64.NoFma.sinh_crNoFma.sound _ _

end Mathri.Sinh.F64.CR.NoFma.GenSinh
