/-
`mathri_sinh_cr_dd`: the correctly rounded binary64 `sinh` on a double-double kernel
(`Mathri.Sinh.F64.CR.Inst.sinh_cr`), which `mathri_sinh_cr` calls when its first stage fails and off its
range (`Mathri.Sinh.F64.CR.GenSinh`): a work version, for tests and measurements. Axiom:
`Mathri.TMD.sinh_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.GenSinhDd

open Mathri.Sinh

def certified : CertifiedSinhCR where
  fn := { Inst.sinh_cr.fn with name := "mathri_sinh_cr_dd" }
  theorem_ := "Mathri.Sinh.F64.CR.GenSinhDd.certified"
  sound := Inst.sinh_cr.sound

end Mathri.Sinh.F64.CR.GenSinhDd
