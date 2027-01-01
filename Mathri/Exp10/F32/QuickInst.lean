/-
The programs of `exp10f` with the trivial results in front of their slow paths (`Mathri.Exp10.exp10fQuick`):
the scalar `mathri_exp10f_cr`, and the FMA-free scalar programs of the `pN` tiers, whose fast path now starts at `2^-27`. The
SPMD versions keep their programs: with the block they are slower (their slow path has few branches).
-/
module

public import Mathri.Exp10.F32.Quick
public import Mathri.Exp10.F32.CR.GenTab
public import Mathri.Exp10.F32.CR.NoFma
public import Mathri.Exp10.F32.P6.NoFma
public import Mathri.Exp10.F32.P16.NoFma
public import Mathri.Exp10.F32.P20.Gen

@[expose] public section

namespace Mathri.Exp10.F32.QuickInst

open Mathri.IR

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCR (c : CertifiedExp10fCR) (thm : String) : CertifiedExp10fCR :=
  ⟨c.fn.quick exp10fQuick, thm, exp10fQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def cr : CertifiedExp10fCR := ofCR CR.GenTab.cr "Mathri.Exp10.F32.QuickInst.cr"
/-- For scalar code only: the SPMD versions of `CR.NoFma.cr` run its slow path on vectors, and gain nothing. -/
def crNoFma : CertifiedExp10fCR :=
  ⟨CR.NoFma.cr.fn.quick exp10fQuick (CR.NoFma.cr.fn.name ++ "_scalar"), "Mathri.Exp10.F32.QuickInst.crNoFma",
    exp10fQuick_sound (CR.NoFma.cr.fn.quick_or _ _) (a := .cr) trivial CR.NoFma.cr.sound⟩

theorem cr_spec (m : Mode) : Exp10Spec32RM m (cr.fn.runM m) :=
  exp10fQuick_RM (Fn1.quick_or _ _ _) (CR.GenTab.spec m)
theorem crNoFma_spec (m : Mode) : Exp10Spec32RM m (crNoFma.fn.runM m) :=
  exp10fQuick_RM (Fn1.quick_or _ _ _) (CR.NoFma.spec m)

/-- The scalar program of a `pN`, its fast path (`|x|` below the word `H`) from `2^-27` up. -/
def ofPN (c : CertifiedExp10f) (H : ℕ) (hp : 0 ≤ c.p) (hH : wQuickNear < H ∧ H < 2 ^ 31)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary32),
      c.fn.body.testM m pool (.cons x .nil) = some ((F32.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExp10f :=
  ⟨c.fn.quickAt (F32.rangeE wQuickNear H) exp10fQuick (c.fn.name ++ "_scalar"), c.p, thm,
    exp10fQuick_sound (F32.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

def p6NoFma : CertifiedExp10f := ofPN P6.NoFma.certified 0x42160000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Exp10.F32.QuickInst.p6NoFma"
def p16NoFma : CertifiedExp10f := ofPN P16.NoFma.certified 0x42160000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Exp10.F32.QuickInst.p16NoFma"
def p20NoFma : CertifiedExp10f := ofPN P20.Gen.p20NoFma 0x42160000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Exp10.F32.QuickInst.p20NoFma"

end Mathri.Exp10.F32.QuickInst
