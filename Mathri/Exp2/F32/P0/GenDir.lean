/-
`mathri_exp2f_p0_dir` is the directed-mode fallback of the binary32 exp2 family.
The FMA version wraps the correctly rounded program in the family's ends. Without FMA the
same ends are folded into the kernel test. Both use the same axiom as the correctly rounded
program and are faithful in every rounding mode.
-/
module

public import Mathri.Exp2.F32.P0.DirSpec
public import Mathri.Exp2.F32.P0.Spec
public import Mathri.Exp2.F32.CR.GenFma
public import Mathri.Exp2.F32.CR.NoFma
public import Mathri.Exp2.F32.AnyMode.Direct
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp2.F32.P0.GenDir

open Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExp2f where
  fn := e2FnGC 0x43000000 wHi32 wLo32 CR.GenFma.fn "exp2f_cr_core" "mathri_exp2f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDir.certified"
  sound := exp2Spec32_rn (e2FnGCD_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2Spec32 (certified.fn.runM m) 0 :=
  e2FnGCD_spec CR.GenFma.spec _ _ m

open Mathri.IR Mathri.CellPoly FloatLib.Floats

/-- One range test for all arguments needing the kernel. The scalar version raises
range flags by narrowing a selected binary64 number. -/
def work (scalar : Bool) (name : String) : Fn1 :=
  directFn scalar wCPNear wHi32 wLo32
    (cpExcIR CR.Gen.H CR.Gen.E (.rnd (e2KerIR CR.Gen.W))) name

/-- The fallback has the original results on the whole domain, including the ends. -/
theorem work_eq (m : Mode) (scalar : Bool) (name : String) (x : Binary32) :
    (work scalar name).runM m x = e2FGW wHi32 wLo32 (CR.Gen.fn.runM m) x := by
  have hu := F32.bits32_lt x
  have h := directBody_evalM m scalar true (tiny := wCPNear) (hi := wHi32) (lo := wLo32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (cpExcIR CR.Gen.H CR.Gen.E (.rnd (e2KerIR CR.Gen.W))) x
  refine h.trans ?_
  unfold e2FGW
  split
  · rename_i hf
    split
    · rename_i hh
      split
      · rfl
      rename_i hl
      have hxf : F32.Fin32 x := by
        rw [F32.word_abs_toNat _ hu, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
        exact (F32.fin_iff_word x).2 (by omega)
      have hm : ¬ x < (ExecFloat.Binary.ofNatBits wM150 : Binary32) := by
        rw [(e2Limits_iff (hi := wHi32) (lo := wM150)
          (by decide) (by decide) (by decide) (by decide) hxf).2]
        rw [(e2Limits_iff (hi := wHi32) (lo := wLo32)
          (by decide) (by decide) (by decide) (by decide) hxf).2] at hl
        exact fun h' => hl (lt_trans (by decide : wLo32 < wM150) h')
      simp only [CR.Gen.fn, Fn1.runM, e2CPFn, e2CPIR, e2CPBodyIR, Exp.evalM,
        Env.get, decide_eq_true_eq, hf, hh, hm, ↓reduceIte]
      rw [F32.word_abs_toNat _ hu,
        show (BitVec.ofNat 32 wCPNear).toNat = wCPNear from rfl]
      rfl
    · rfl
  · rfl

theorem work_spec (m : Mode) (scalar : Bool) (name : String) :
    Exp2Spec32 ((work scalar name).runM m) 0 := by
  rw [funext (work_eq m scalar name)]
  exact e2Dir_spec (CR.Gen.spec m)

/-- The FMA-free fallback for vector programs. -/
def noFma : CertifiedExp2f where
  fn := work false "mathri_exp2f_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenDir.noFma"
  sound := exp2Spec32_rn (work_spec .nearest _ _)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mode) : Exp2Spec32 (noFma.fn.runM m) 0 :=
  work_spec m _ _

end Mathri.Exp2.F32.P0.GenDir
