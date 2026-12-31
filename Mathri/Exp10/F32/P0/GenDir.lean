/-
`mathri_exp10f_p0_dir` is the directed-mode fallback of the binary32 exp10 family.
The FMA version wraps the correctly rounded program in the family's ends. Without FMA the
same ends are folded into the kernel test. Both use the same axiom as the correctly rounded
program and are faithful in every rounding mode.
-/
module

public import Mathri.Exp10.F32.P0.DirSpec
public import Mathri.Exp10.F32.CR.GenFma
public import Mathri.Exp10.F32.CR.NoFma
public import Mathri.Exp2.F32.AnyMode.Direct
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp10.F32.P0.GenDir

open Mathri.Exp10 Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExp10f where
  fn := e2FnGC 0x42160000 wHiT32 wLoT32 CR.GenFma.fn "exp10f_cr_core"
    "mathri_exp10f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenDir.certified"
  sound := exp10Spec32_rn (e10FnGC_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10Spec32 (certified.fn.runM m) 0 :=
  e10FnGC_spec CR.GenFma.spec _ _ m

open Mathri.IR Mathri.CellPoly FloatLib.Floats
open Mathri.Exp

/-- One range test for all arguments needing the kernel. The scalar version raises
range flags by narrowing a selected binary64 number. -/
def work (scalar : Bool) (name : String) : Fn1 :=
  directFn scalar wCPNear10 wHiT32 wLoT32
    (cpExcIR CR.Gen.H CR.Gen.X (.rnd (efKerIR CR.Gen.E))) name

/-- The fallback has the original results on the whole domain, including the ends. -/
theorem work_eq (m : Mode) (scalar : Bool) (name : String) (x : Binary32) :
    (work scalar name).runM m x = e2FGW wHiT32 wLoT32 (CR.Gen.fn.runM m) x := by
  have hu := F32.bits32_lt x
  have h := directBody_evalM m scalar true (tiny := wCPNear10) (hi := wHiT32) (lo := wLoT32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (cpExcIR CR.Gen.H CR.Gen.X (.rnd (efKerIR CR.Gen.E))) x
  refine h.trans ?_
  unfold e2FGW
  split
  · rename_i hf
    split
    · rename_i hh
      split
      · rfl
      rename_i hl
      simp only [CR.Gen.fn, Fn1.runM, e10CPFn, e10CPIR, e10CPBodyIR, Exp.evalM,
        Env.get, decide_eq_true_eq, hf, hh, hl, ↓reduceIte]
      rw [F32.word_abs_toNat _ hu,
        show (BitVec.ofNat 32 wCPNear10).toNat = wCPNear10 from rfl]
      rfl
    · rfl
  · rfl

theorem work_spec (m : Mode) (scalar : Bool) (name : String) :
    Exp10Spec32 ((work scalar name).runM m) 0 := by
  rw [funext (work_eq m scalar name)]
  exact e10Dir_spec (CR.Gen.spec m)

/-- The FMA-free fallback for vector programs. -/
def noFma : CertifiedExp10f where
  fn := work false "mathri_exp10f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenDir.noFma"
  sound := exp10Spec32_rn (work_spec .nearest _ _)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mode) : Exp10Spec32 (noFma.fn.runM m) 0 :=
  work_spec m _ _

end Mathri.Exp10.F32.P0.GenDir
