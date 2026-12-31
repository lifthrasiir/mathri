/-
`mathri_expf_p0_dir` is the directed-mode fallback of the binary32 exp family.
The FMA version wraps the correctly rounded program in the family's ends. Without FMA the
same ends are folded into the kernel test. Both use the same axiom as the correctly rounded
program and are faithful in every rounding mode.
-/
module

public import Mathri.Exp.F32.P0.DirSpec
public import Mathri.Exp.F32.P0.Spec
public import Mathri.Exp.F32.CR.GenFma
public import Mathri.Exp.F32.CR.NoFma
public import Mathri.Exp2.F32.AnyMode.Direct
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp.F32.P0.GenDir

open Mathri.Exp Mathri.Exp2

/-- `cr` with FMA inside the ends. -/
def certified : CertifiedExpf where
  fn := e2FnGC 0x42b00000 wHiE32 wLoE32 CR.GenFma.fn "expf_cr_core" "mathri_expf_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDir.certified"
  sound := expSpec32_rn (efFnGC_spec CR.GenFma.spec _ _ .nearest)

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : ExpSpec32 (certified.fn.runM m) 0 :=
  efFnGC_spec CR.GenFma.spec _ _ m

open Mathri.IR Mathri.CellPoly FloatLib.Floats

/-- One range test for all arguments needing the kernel. The scalar version raises
range flags by narrowing a selected binary64 number. -/
def work (scalar : Bool) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "Use the kernel between the tiny and overflow or underflow thresholds.") <|
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 efFastLoW)))
      (.word (BitVec.ofNat 32 efFastSpanW))) (.rnd (efKerIR CR.Gen.E))
      (directBody scalar false wCPNear wHiE32 wLoE32
        (cpExcIR CR.Gen.H CR.Gen.X (.rnd (efKerIR CR.Gen.E))))⟩

/-- The fallback has the original results on the whole domain, including the ends. -/
theorem work_eq (m : Mode) (scalar : Bool) (name : String) (x : Binary32) :
    (work scalar name).runM m x = e2FGW wHiE32 wLoE32 (CR.NoFma.fn.runM m) x := by
  have hu := F32.bits32_lt x
  have h := directBody_evalM m scalar false (tiny := wCPNear) (hi := wHiE32) (lo := wLoE32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (cpExcIR CR.Gen.H CR.Gen.X (.rnd (efKerIR CR.Gen.E))) x
  have test : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
      BitVec.ofNat 32 efFastLoW).toNat < (BitVec.ofNat 32 efFastSpanW).toNat ↔
      efFastLoW ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < wHiE32) := by
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 32)]
    rw [e]
    exact direct_test (by omega) (by decide) (by decide)
  simp only [work, Fn1.runM, CR.NoFma.fn, efFastFn, efFastIR, Exp.evalM, Env.get,
    decide_eq_true_eq, test, h]
  by_cases hot : efFastLoW ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < wHiE32
  · have hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
      lt_trans hot.2 (by decide)
    have hm : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨hh, hl⟩ := e2Limits_iff (hi := wHiE32) (lo := wLoE32)
      (by decide) (by decide) (by decide) (by decide) hm
    have hw : 2 ^ 31 + wHiE32 ≤ wLoE32 := by decide
    simp only [e2FGW, Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq, test]
    simp only [hot, and_self, ↓reduceIte]
    simp only [F32.word_abs_toNat _ hu, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
      hf, hh, hl, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right hot]
  unfold e2FGW
  split
  · rename_i hf
    split
    · rename_i hh
      split
      · rfl
      rename_i hl
      simp only [Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq, test, hot, efCPBodyIR, hf, hh, hl,
        ↓reduceIte]
      rw [F32.word_abs_toNat _ hu, show (BitVec.ofNat 32 wCPNear).toNat = wCPNear from rfl]
      rfl
    · rfl
  · rfl

theorem work_spec (m : Mode) (scalar : Bool) (name : String) :
    ExpSpec32 ((work scalar name).runM m) 0 := by
  rw [funext (work_eq m scalar name)]
  exact efDir_spec (CR.NoFma.spec m)

/-- The FMA-free fallback for vector programs. -/
def noFma : CertifiedExpf where
  fn := work false "mathri_expf_p0_dir"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDir.noFma"
  sound := expSpec32_rn (work_spec .nearest _ _)

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mode) : ExpSpec32 (noFma.fn.runM m) 0 :=
  work_spec m _ _

end Mathri.Exp.F32.P0.GenDir
