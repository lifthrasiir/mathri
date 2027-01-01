/-
The programs of `exp2f` with the trivial results in front of their slow paths (`Mathri.Exp2.exp2fQuick`):
the scalar `mathri_exp2f_cr`. The
SPMD versions keep their programs: with the block they are slower (their slow path has few branches).
-/
module

public import Mathri.Exp2.F32.Quick
public import Mathri.Exp2.F32.CR.GenTab
public import Mathri.Exp2.F32.CR.NoFma

@[expose] public section

namespace Mathri.Exp2.F32.QuickInst

open Mathri.IR

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCR (c : CertifiedExp2fCR) (thm : String) : CertifiedExp2fCR :=
  ⟨c.fn.quick exp2fQuick, thm, exp2fQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def cr : CertifiedExp2fCR := ofCR CR.GenTab.cr "Mathri.Exp2.F32.QuickInst.cr"
/-- For scalar code only: the SPMD versions of `CR.NoFma.cr` run its slow path on vectors, and gain nothing. -/
def crNoFma : CertifiedExp2fCR :=
  ⟨CR.NoFma.cr.fn.quick exp2fQuick (CR.NoFma.cr.fn.name ++ "_scalar"), "Mathri.Exp2.F32.QuickInst.crNoFma",
    exp2fQuick_sound (CR.NoFma.cr.fn.quick_or _ _) (a := .cr) trivial CR.NoFma.cr.sound⟩

theorem cr_spec (m : Mode) : Exp2Spec32RM m (cr.fn.runM m) :=
  exp2fQuick_RM (Fn1.quick_or _ _ _) (CR.GenTab.spec m)
theorem crNoFma_spec (m : Mode) : Exp2Spec32RM m (crNoFma.fn.runM m) :=
  exp2fQuick_RM (Fn1.quick_or _ _ _) (CR.NoFma.spec m)

end Mathri.Exp2.F32.QuickInst
