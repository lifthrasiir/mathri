/-
The programs of `expf` with the trivial results in front of their slow paths (`Mathri.Exp.expfQuick`):
the scalar `mathri_expf_cr`, and the FMA-free scalar programs of the `pN` tiers, whose fast path now starts at `2^-26`. The
SPMD versions keep their programs: with the block they are slower (their slow path has few branches).
-/
module

public import Mathri.Exp.F32.Quick
public import Mathri.Exp.F32.CR.GenTab
public import Mathri.Exp.F32.CR.NoFma
public import Mathri.Exp.F32.P16.NoFma
public import Mathri.Exp.F32.P20.Gen

@[expose] public section

namespace Mathri.Exp.F32.QuickInst

open Mathri.IR Mathri.Exp2

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCR (c : CertifiedExpfCR) (thm : String) : CertifiedExpfCR :=
  ⟨c.fn.quick expfQuick, thm, expfQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def cr : CertifiedExpfCR := ofCR CR.GenTab.cr "Mathri.Exp.F32.QuickInst.cr"
/-- For scalar code only: the SPMD versions of `CR.NoFma.cr` run its slow path on vectors, and gain nothing. -/
def crNoFma : CertifiedExpfCR :=
  ⟨CR.NoFma.cr.fn.quick expfQuick (CR.NoFma.cr.fn.name ++ "_scalar"), "Mathri.Exp.F32.QuickInst.crNoFma",
    expfQuick_sound (CR.NoFma.cr.fn.quick_or _ _) (a := .cr) trivial CR.NoFma.cr.sound⟩

theorem cr_spec (m : Mode) : ExpSpec32RM m (cr.fn.runM m) :=
  expfQuick_RM (Fn1.quick_or _ _ _) (CR.GenTab.spec m)
theorem crNoFma_spec (m : Mode) : ExpSpec32RM m (crNoFma.fn.runM m) :=
  expfQuick_RM (Fn1.quick_or _ _ _) (CR.NoFma.spec m)

/-- The scalar program of a `pN`, its fast path (`|x|` below the word `H`) from `2^-26` up. -/
def ofPN (c : CertifiedExpf) (H : ℕ) (hp : 0 ≤ c.p) (hH : wCPNear < H ∧ H < 2 ^ 31)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary32),
      c.fn.body.testM m pool (.cons x .nil) = some ((F32.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExpf :=
  ⟨c.fn.quickAt (F32.rangeE wCPNear H) expfQuick (c.fn.name ++ "_scalar"), c.p, thm,
    expfQuick_sound (F32.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

def p16NoFma : CertifiedExpf := ofPN P16.NoFma.certified 0x42ae0000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Exp.F32.QuickInst.p16NoFma"
def p20NoFma : CertifiedExpf := ofPN P20.Gen.p20NoFma 0x42ae0000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Exp.F32.QuickInst.p20NoFma"

end Mathri.Exp.F32.QuickInst
