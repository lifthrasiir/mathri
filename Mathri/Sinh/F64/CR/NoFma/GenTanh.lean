/-
`mathri_tanh_cr` without FMA: a short first stage (`Mathri.Sinh.tqNFn`) in front of
`Mathri.Sinh.F64.NoFma.tanh_crNoFma`, which alone needs the axiom `Mathri.TMD.tanh_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.NoFma.TanhQuick
public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Sinh.F64.NoFma

@[expose] public section

namespace Mathri.Sinh.F64.CR.NoFma.GenTanh

open Mathri.Sinh Mathri.Sinh.F64.CR

def certified : CertifiedTanhCR where
  fn := tqNFn TanhQuickData.T264 F64.NoFma.tanh_crNoFma.fn "tanh_cr_nf_full" "mathri_tanh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.NoFma.GenTanh.certified"
  sound := tqNFn_spec TanhQuickData.tabOK TanhQuickData.tabBOK F64.NoFma.tanh_crNoFma.sound _ _

end Mathri.Sinh.F64.CR.NoFma.GenTanh
