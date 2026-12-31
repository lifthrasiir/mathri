/-
`mathri_exp10f_p0_dir_scalar` uses the same kernel and cutoffs as the vector fallback.
The scalar edge path shares the narrowing operation between tiny inputs and both finite ends.
-/
module

public import Mathri.Exp10.F32.P0.GenDir
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp10.F32.P0.GenDirScalar

open Mathri.IR Mathri.Exp10 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- The positive overflow limit suffices for most inputs. On the extra interval at the
negative end there is no listed exception, so enter the kernel without a hash lookup. -/
def dirFn : Fn1 :=
  let k := Exp.rnd (efKerIR CR.Gen.E)
  ⟨"mathri_exp10f_p0_dir_scalar", .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "The same hot path for either sign. The extra negative interval has no exceptions.") <|
    .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear10)))
      (.word (BitVec.ofNat 32 (wHiT32 - wCPNear10)))) true)
      (cpExcIR CR.Gen.H CR.Gen.X k)
      (.ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 32 (2 ^ 31 + wHiT32))))
        (.word (BitVec.ofNat 32 (wLoT32 + 1 - (2 ^ 31 + wHiT32))))) false)
        k (directScalarEdge wCPNear10))⟩

private theorem no_negative (m : Mode) {u : ℕ} (hs : 2 ^ 31 ≤ u) (hu : u < 2 ^ 32)
    (k : Binary32) : cpExc m CR.Gen.X (BitVec.ofNat 32 u) k = k := by
  have ht : CR.Gen.X.all (fun p => decide (p.1 < 2 ^ 31)) = true := by decide
  rcases cpExc_cases m CR.Gen.X (BitVec.ofNat 32 u) k with h | ⟨p, hp, he, _⟩
  · exact h.1
  · have h := of_decide_eq_true ((List.all_eq_true.mp ht) p hp)
    have e := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
      Nat.mod_eq_of_lt (by omega : p.1 < 2 ^ 32)] at e
    omega

theorem dirFn_eq (m : Mode) (x : Binary32) :
    dirFn.runM m x = (GenDir.work true "mathri_exp10f_p0_dir_scalar").runM m x := by
  have hu := F32.bits32_lt x
  have he := direct_inside (tiny := wCPNear10) (hi := wHiT32) (lo := wLoT32)
    hu (by decide) (by decide) (by decide) (by decide)
  have hot : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) -
        BitVec.ofNat 32 wCPNear10).toNat < (BitVec.ofNat 32 (wHiT32 - wCPNear10)).toNat ↔
      wCPNear10 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < wHiT32) := by
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 32)]
    rw [e]
    exact direct_test (by omega) (by decide) (by decide)
  have hn := direct_test (a := 2 ^ 31 + wHiT32) (b := wLoT32 + 1) hu (by decide) (by decide)
  have h1 : 2 ^ 31 + wHiT32 ≤ wLoT32 := by decide
  have h2 : wLoT32 < 2 ^ 32 := by decide
  have h3 : wCPNear10 ≤ wHiT32 := by decide
  simp only [dirFn, GenDir.work, directFn, directBody, ↓reduceIte,
    Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq, hot, hn, he, cpExcIR_evalM m CR.Gen.hashOK]
  split_ifs <;> first | rfl | omega | exact (no_negative m (by omega) hu _).symm

theorem spec (m : Mode) : Exp10Spec32 (dirFn.runM m) 0 := by
  rw [funext (dirFn_eq m)]
  exact GenDir.work_spec m _ _

def noFma : CertifiedExp10f where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenDirScalar.noFma"
  sound := exp10Spec32_rn (spec .nearest)

theorem noFma_any (m : Mode) : Exp10Spec32 (noFma.fn.runM m) 0 := spec m

end Mathri.Exp10.F32.P0.GenDirScalar
