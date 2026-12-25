/-
The certified binary32 `compoundn` with a fast path of `Mathri.Pow.F32.FastRed` on the reduction `cnfRed` in
front of a whole certified program, called cold: `compoundnfCR`, `compoundnfPN`, `compoundnfIn`.
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F32.FastRed
public import Mathri.Pow.F32.FastFns
import Mathri.Compoundn.Patch

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F32.Fast
open Mathri.Pow.F64 (front1 front2 front1_eval front2_eval)
open Mathri.Pow.F64.Lite (Poly)

theorem cnfEnds_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : CompoundnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ cnfG.evalP P0 (.cons n (.cons x .nil)) = true) : CompoundnEnds32 f' :=
  CompoundnEnds.patch h nan_fin32 fun x n => (H x n).imp_right fun g => by
    obtain ⟨fx, x1, -, x3, -, h0⟩ := cnfG_dom g
    refine ⟨fx, x3, fun e => ?_, h0⟩
    rw [e, abs_zero] at x1; norm_num at x1

/-- `2^X` is the power. -/
theorem cnf_X {x : Binary32} {n : BitVec 64} (h : cnfG.evalP P0 (.cons n (.cons x .nil)) = true) :
    (2 : ℝ) ^ (n.toInt * Real.logb 2 (1 + Mathri.F32.val x)) = (1 + Mathri.F32.val x) ^ n.toInt := by
  have p : 0 < 1 + Mathri.F32.val x := by linarith only [(cnfG_dom h).2.2.2.1]
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p, Real.rpow_intCast]

variable {R Lh Ll E : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)
  (name slowName thm : String)

def compoundnfPN {S : Poly} {p : ℤ} (hS : TierPN S p) (C : CertifiedCompoundnf) (hC : C.p ≤ p) :
    CertifiedCompoundnf where
  fn := ⟨name, front1 cnfG ((cnfRed (fkTab R Lh Ll)).pn (fkExp E) S) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 cnfG ((cnfRed (fkTab R Lh Ll)).pn (fkExp E) S) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval cnfG slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, cnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.pn_spec (cnfRed_ok hL) hE hS h.1 h.2
        rwa [cnf_X h.1] at this
      · exact close_le (C.sound.1 x n hd) hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def compoundnfCR (C : CertifiedCompoundnfCR) : CertifiedCompoundnfCR where
  fn := ⟨name, front1 cnfG ((cnfRed (fkTab R Lh Ll)).cr (fkExp E)) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 cnfG ((cnfRed (fkTab R Lh Ll)).cr (fkExp E)) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval cnfG slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, cnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.cr_spec (cnfRed_ok hL) hE h.1 h.2
        rwa [cnf_X h.1] at this
      · exact C.sound.1 x n hd
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def compoundnfIn (C : CertifiedCompoundnfIn) : CertifiedCompoundnfIn where
  fn := ⟨name, front2 cnfG ((cnfRed (fkTab R Lh Ll)).enc (fkExp E)) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Exp.evalP P0 (front2 cnfG ((cnfRed (fkTab R Lh Ll)).enc (fkExp E)) slowName C.fn.body)
        (.cons n (.cons x .nil)) = _ := fun x n => front2_eval cnfG slowName _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x n hd => ?_, cnfEnds_patch c2 fun x n => ?_, cnfEnds_patch c3 fun x n => ?_⟩
    · unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h
      · have := FRed.enc_spec (cnfRed_ok hL) hE h.1 h.2
        rwa [cnf_X h.1] at this
      · exact c1 x n hd
    · unfold Fn2NI.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · unfold Fn2NI.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

end Mathri.Compoundn.F32
