/-
The certified binary64 `rootn` with a fast path of `Mathri.Pow.F64.CR.FastRed` on the reduction
`rootnRed` in front of a whole certified program, called cold: `rootnCR`, `rootnPN`, `rootnIn`. The last
answers `n = 1`, whose root is a binary64, with `x` at both ends before that.
-/
module

public import Mathri.Rootn.Spec
public import Mathri.Rootn.F64.FsRed
public import Mathri.Pow.F64.CR.FastFns
import Mathri.Rootn.Patch
import Mathri.F64.EndsX
import Mathri.Pow.F64.CR.DdStage

@[expose] public section

namespace Mathri.Rootn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK rpow_lt_ovf)

theorem rootnEnds_patch {f f' : Binary64 → BitVec 64 → Binary64} (h : RootnEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ pownG'.evalP P0 (.cons n (.cons x .nil)) = true) : RootnEnds64 f' :=
  RootnEnds.patch h nan_fin64 fun x n => (H x n).imp_right pownG'_dom

/-- `2^X` is the root. -/
theorem rootnRed_X {x : Binary64} {n : BitVec 64} (hx : 0 < val x) :
    (2 : ℝ) ^ (1 / (n.toInt : ℝ) * Real.logb 2 (val x)) = rootR (val x) n.toInt := by
  unfold rootR
  rw [ite_eq_right (not_lt.2 hx.le)]
  exact (pd_rpow hx).symm

variable {T E : List (BitVec 64)}

/-- What a fast path of `rootn` promises. -/
def RootnKOK (k : Exp [.u64, .f64] (.tup [.f64, .u64])) (p : ℤ) : Prop :=
  k.hasFail = false ∧ ∀ (x : Binary64) (n : BitVec 64),
  pownG'.evalP P0 (.cons n (.cons x .nil)) = true → (k.evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64 →
    Close64 (k.evalP P0 (.cons n (.cons x .nil))).1 (rootR (val x) n.toInt) p

theorem rootnP0_ok (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {p : ℤ}
    (hp : 0 ≤ p) (nf : Bool := false) : RootnKOK ((rootnRed T nf).p0 E nf) p :=
  ⟨(rootnRed T nf).p0_nf E nf, fun x n hg h => by
    have := Red.p0_spec nf (rootnRed_ok hT nf) hE hE' hp hg h
    rwa [rootnRed_X (pownG'_dom hg).2.1] at this⟩

def rootnPN {k : Exp [.u64, .f64] (.tup [.f64, .u64])} {p : ℤ} (hk : RootnKOK k p)
    (name slowName thm : String) (C : CertifiedRootn) (hC : C.p ≤ p) : CertifiedRootn where
  fn := ⟨name, front1 pownG' k slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1 pownG' k slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_eval pownG' slowName k C.fn.body _
    refine ⟨fun x n hd => ?_, rootnEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · exact hk.2 x n h.1 h.2
      · exact (C.sound.1 x n hd).mono hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
  noFail x n := by
    refine (front1_fails pownG' slowName rfl k hk.1 C.fn.body _).trans ?_
    split_ifs
    · rfl
    · exact C.noFail x n

variable (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

def rootnCR (name slowName thm : String) (C : CertifiedRootnCR) (nf : Bool := false) : CertifiedRootnCR where
  fn := ⟨name, front1 pownG' ((rootnRed T nf).cr E nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1 pownG' ((rootnRed T nf).cr E nf) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_eval pownG' slowName _ C.fn.body _
    have hf : ∀ x n, Fn2ND.fails ⟨name, front1 pownG' ((rootnRed T nf).cr E nf) slowName C.fn.body⟩ x n = _ :=
      fun x n => front1_fails pownG' slowName rfl _ ((rootnRed T nf).cr_nf E nf) C.fn.body _
    refine ⟨fun x n hd hF => ?_, rootnEnds_patch C.sound.2.1 fun x n => ?_, fun x n h1 h2 => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · have := Red.cr_spec nf (rootnRed_ok hT nf) hE hE' h.1 h.2
        rwa [rootnRed_X (pownG'_dom h.1).2.1] at this
      · exact C.sound.1 x n hd hF
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x n h1 h2

/-- `x` at both ends for `n = 1` and a positive normal `x`; `body` otherwise. -/
def exact1 (body : Exp [.u64, .f64] (.tup [.f64, .f64])) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.eq (.or (.xor (v# 0) (.word 1#64))
      (.ite (.ult (.isub (.bits64 (v# 1)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
        (.word 0#64) (.word 1#64))) (.word 0#64))
    (.tcons (v# 1) (.tcons (v# 1) .tnil)) body

/-- The test of `exact1`. -/
def isOne (x : Binary64) (n : BitVec 64) : Bool := decide (((n ^^^ 1#64) |||
    (if decide ((word64 x - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat) then 0#64
      else 1#64)) = 0#64)

theorem exact1_dom {x : Binary64} {n : BitVec 64} (h : isOne x n = true) :
    Fin64 x ∧ 0 < val x ∧ n = 1#64 := by
  obtain ⟨h1, h2⟩ := or_zero (of_decide_eq_true h)
  have h2 := ite_zero h2
  have hw := (word64 x).isLt
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at h2
  obtain ⟨fx, hp, -⟩ := LnCR.pz_x (x := x) (by omega) (by omega)
  exact ⟨fx, hp, BitVec.xor_eq_zero_iff.1 h1⟩

theorem rootR_one {x : ℝ} (hx : 0 < x) : rootR x 1 = x := by
  unfold rootR; rw [ite_eq_right (not_lt.2 hx.le)]; norm_num

def rootnIn (name slowName thm : String) (C : CertifiedRootnIn) (nf : Bool := false) : CertifiedRootnIn where
  fn := ⟨name, exact1 (front2 pownG' ((rootnRed T nf).enc E nf) slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Exp.evalP P0 (exact1 (front2 pownG' ((rootnRed T nf).enc E nf) slowName C.fn.body))
        (.cons n (.cons x .nil)) = if isOne x n = true then (x, x, ()) else _ :=
      fun x n => congrArg (fun z => if isOne x n = true then (x, x, ()) else z)
        (front2_eval pownG' slowName _ C.fn.body _)
    have hf : ∀ x n, Fn2NDI.fails ⟨name, exact1 (front2 pownG' ((rootnRed T nf).enc E nf) slowName C.fn.body)⟩ x n =
        if isOne x n = true then false else _ := fun x n => by
      have h : Fn2NDI.fails ⟨name, exact1 (front2 pownG' ((rootnRed T nf).enc E nf) slowName C.fn.body)⟩ x n =
          if isOne x n = true then false else (front2 pownG' ((rootnRed T nf).enc E nf) slowName C.fn.body).failsP
            P0 (.cons n (.cons x .nil)) := by
        simp only [Fn2NDI.fails, exact1, Exp.failsP, Exp.evalP, Env.get, Bool.false_or, Bool.or_false, ite_self]
        rfl
      rw [front2_fails pownG' slowName rfl _ ((rootnRed T nf).enc_nf E nf)] at h
      exact h
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    have ends : ∀ {g : Binary64 × Binary64 → Binary64}, RootnEnds64 (fun x n => g (C.fn.run x n)) →
        RootnEnds64 (fun x n => g (Fn2NDI.run ⟨name, exact1 (front2 pownG' ((rootnRed T nf).enc E nf) slowName
          C.fn.body)⟩ x n)) := by
      intro g hc
      refine RootnEnds.patch hc nan_fin64 fun x n => ?_
      unfold Fn2NDI.run Exp.eval
      simp only [e]
      split_ifs with h1 h2
      · obtain ⟨a, b, c⟩ := exact1_dom h1; exact .inr ⟨a, b, by rw [c]; decide⟩
      · exact .inr (pownG'_dom h2.1)
      · exact .inl rfl
    refine ⟨fun x n hd hF => ?_, ends (g := Prod.fst) c2, ends (g := Prod.snd) c3, fun x n h1 h2 => ?_⟩
    · rw [hf] at hF
      unfold Fn2NDI.run Exp.eval
      simp only [e]
      split_ifs at hF ⊢ with h1 h2
      · obtain ⟨fx, hp, h⟩ := exact1_dom h1
        rw [h, show (1#64).toInt = 1 from rfl, rootR_one hp]; exact enclX_self fx
      · have := Red.enc_spec nf (rootnRed_ok hT nf) hE hE' h2.1 h2.2
        rwa [rootnRed_X (pownG'_dom h2.1).2.1] at this
      · exact c1 x n hd hF
    · rw [hf]; split_ifs <;> first | rfl | exact c4 x n h1 h2

end Mathri.Rootn.F64
