/-
The certified binary32 `compoundn` with a fast path of `Mathri.Pow.F32.FastRed` on the reduction `cnfRed` in
front of a whole certified program, called cold, with FMA or without (`nf`): `compoundnfCR`, `compoundnfPN`, `compoundnfIn`. They answer `n = 0`,
and the first and last `n = 1`, beside the kernel (`Mathri.Compoundn.F32.One`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F32.FastRed
public import Mathri.Compoundn.F32.One
public import Mathri.Compoundn.F32.NoFma.Red
public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.ClampIn
import Mathri.Compoundn.Patch

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F32.Fast
open Mathri.Pow.F32.Clamp (encC encC_spec)
open Mathri.Pow.F64 (front1x front2x front1x_eval front2x_eval is0)
open Mathri.Pow.F64.Lite (Poly)

theorem cnfEnds_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : CompoundnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ cnfG.evalP P0 (.cons n (.cons x .nil)) = true) : CompoundnEnds32 f' :=
  CompoundnEnds.patch h nan_fin32 fun x n => (H x n).imp_right fun g => by
    obtain ⟨fx, x0, x3, h0⟩ := cnfG_dom g
    exact ⟨fx, x3, x0, h0⟩

/-- As `cnfEnds_patch`, on the guard without `n ≠ 0` and the value `1` for `n = 0`. -/
theorem cnfEnds_patchZ {f f' : Binary32 → BitVec 64 → Binary32} (h : CompoundnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ (cnfGz.evalP P0 (.cons n (.cons x .nil)) = true ∧
      (n = 0#64 → f' x n = ExecFloat.Binary.ofNatBits pw32.one))) : CompoundnEnds32 f' :=
  cnfEnds_patch h fun x n => by
    rcases H x n with g | ⟨g, g0⟩
    · exact .inl g
    · by_cases hn : n = 0#64
      · left; rw [g0 hn, hn]
        refine (h.1 x ?_).symm
        obtain ⟨fx, -, x1⟩ := cnfGz_dom g
        rintro (⟨-, a⟩ | ⟨⟨a, -⟩, -⟩)
        · linarith only [a, x1]
        · rw [show ExecFloat.Binary.isFinite x = true from fx] at a; cases a
      · exact .inr (cnfGz_of g hn)

/-- `2^X` is the power. -/
theorem cnf_X {x : Binary32} {n : BitVec 64} (h : cnfG.evalP P0 (.cons n (.cons x .nil)) = true) :
    (2 : ℝ) ^ (n.toInt * Real.logb 2 (1 + Mathri.F32.val x)) = (1 + Mathri.F32.val x) ^ n.toInt := by
  have p : 0 < 1 + Mathri.F32.val x := by linarith only [(cnfG_dom h).2.2.1]
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p, Real.rpow_intCast]

/-- The reduction, without FMA for `nf`. -/
def cnfRd (nf : Bool) (T : List (BitVec 64)) : FRed .u64 := match nf with
  | false => cnfRed T
  | true => cnfRedN T

theorem cnfRd_g (nf : Bool) (T : List (BitVec 64)) : (cnfRd nf T).g = cnfG := by cases nf <;> rfl

variable {R Lh Ll E : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)
  (name slowName thm : String)

include hL in
theorem cnfRd_ok {nf : Bool} : (cnfRd nf (fkTab R Lh Ll)).OK fun x n => n.toInt * Real.logb 2 (1 + Mathri.F32.val x) := by
  cases nf
  · exact cnfRed_ok hL
  · exact cnfRedN_ok hL

def compoundnfPN {S : Poly} {p : ℤ} (hS : TierPN S p) (C : CertifiedCompoundnf) (hC : C.p ≤ p)
    (nf : Bool := false) :
    CertifiedCompoundnf where
  fn := ⟨name, front1x cnfGz is0 (.f32 0x3f800000) ((cnfRd nf (fkTab R Lh Ll)).pn (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1x cnfGz is0 (.f32 0x3f800000) ((cnfRd nf (fkTab R Lh Ll)).pn (fkExp E) S nf)
        slowName C.fn.body⟩ x n = _ := fun x n => front1x_eval cnfGz slowName _ _ _ C.fn.body _
    refine ⟨fun x n hd => ?_, cnfEnds_patchZ C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · exact absurd (of_decide_eq_true h1.2) hd.2.2.2
      · have := FRed.pn_spec (nf := nf) (cnfRd_ok (nf := nf) hL) hE hS ((cnfRd_g nf _).symm ▸ cnfGz_of h.1 hd.2.2.2)
        rwa [cnf_X (cnfGz_of h.1 hd.2.2.2)] at this
      · exact close_le (C.sound.1 x n hd) hC
    · rw [e]; split_ifs with h1 h
      · exact .inr ⟨h1.1, fun _ => rfl⟩
      · exact .inr ⟨h.1, fun g => absurd ⟨h.1, decide_eq_true g⟩ h1⟩
      · exact .inl rfl

def compoundnfCR (C : CertifiedCompoundnfCR) (nf : Bool := false) : CertifiedCompoundnfCR where
  fn := ⟨name, front1x cnfGz cnfQ cnfOne ((cnfRd nf (fkTab R Lh Ll)).cr (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1x cnfGz cnfQ cnfOne ((cnfRd nf (fkTab R Lh Ll)).cr (fkExp E) nf) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_eval cnfGz slowName _ _ _ C.fn.body _
    refine ⟨fun x n hd => ?_, cnfEnds_patchZ C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · obtain ⟨fX, X0, X1, g⟩ := cnfQ_dom h1.1 h1.2
        rw [g]; exact cnfOne_spec fX ((Mathri.F32.two_zpow_pos _).trans_le X0) X1
      · have := FRed.cr_spec (nf := nf) (cnfRd_ok (nf := nf) hL) hE ((cnfRd_g nf _).symm ▸ cnfGz_of h.1 hd.2.2.2) h.2
        rwa [cnf_X (cnfGz_of h.1 hd.2.2.2)] at this
      · exact C.sound.1 x n hd
    · rw [e]; split_ifs with h1 h
      · exact .inr ⟨h1.1, fun hn => cnfOne_zero hn⟩
      · exact .inr ⟨h.1, fun g => absurd ⟨h.1, cnfQ_zero g⟩ h1⟩
      · exact .inl rfl

def compoundnfIn (C : CertifiedCompoundnfIn) (nf : Bool := false) : CertifiedCompoundnfIn where
  fn := ⟨name, front2x cnfGz cnfQ cnfOne2 (encC (cnfRd nf (fkTab R Lh Ll)) (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Exp.evalP P0 (front2x cnfGz cnfQ cnfOne2 (encC (cnfRd nf (fkTab R Lh Ll)) (fkExp E) nf) slowName
        C.fn.body) (.cons n (.cons x .nil)) = _ := fun x n => front2x_eval cnfGz slowName _ _ _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x n hd => ?_, cnfEnds_patchZ c2 fun x n => ?_, cnfEnds_patchZ c3 fun x n => ?_⟩
    · unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h1 h
      · exact cnfOne2_spec h1.1 h1.2
      · have := encC_spec (nf := nf) (cnfRd_ok (nf := nf) hL) hE ((cnfRd_g nf _).symm ▸ cnfGz_of h.1 hd.2.2.2) h.2
        rwa [cnf_X (cnfGz_of h.1 hd.2.2.2)] at this
      · exact c1 x n hd
    all_goals
      unfold Fn2NI.run Exp.eval; simp only [e]
      split_ifs with h1 h
      · exact .inr ⟨h1.1, fun hn => by rw [cnfOne2_zero hn]⟩
      · exact .inr ⟨h.1, fun g => absurd ⟨h.1, cnfQ_zero g⟩ h1⟩
      · exact .inl rfl

end Mathri.Compoundn.F32
