/-
The binary32 `rootn` on the binary64 kernel of `powf_cr` (`Mathri.Pow.F32.FastRed`): `x^(1/n)` as `pownf`, with
`y = RN(1/n)`, in front of a whole certified program, called cold: `rootnfCR`, `rootnfPN`, `rootnfIn`. The last
answers `n = 1`, whose root is a binary32, with `x` at both ends before that.
-/
module

public import Mathri.Rootn.Spec
public import Mathri.Pow.F32.FastFns
import Mathri.Rootn.Patch
import Mathri.F32.EndsX
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rootn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.F32 (wordOf)
open Mathri.Pow Mathri.Pow.F32.Fast
open Mathri.Pow.F64 (front1 front2 front1_eval front2_eval)
open Mathri.Pow.F64.Lite (Poly)

def rootnfRed (T : List (BitVec 64)) : FRed .u64 where
  g := pownfG'
  red := .let_ (.div64 (.f64 0x3ff0000000000000) (.cvt64 (v# 0)))
    (.let_ (v# 2) (fkInIR T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

variable {R Lh Ll E : List (BitVec 64)}

private theorem div_err {n : Binary64} {L : ℝ} (fn : Fin64 n) (n1 : 1 ≤ |val n|) (n2 : |val n| ≤ 2 ^ 53) :
    Fin64 (d64 0x3ff0000000000000 / n) ∧ 1 / 2 ^ 54 ≤ |val (d64 0x3ff0000000000000 / n)| ∧
      |val (d64 0x3ff0000000000000 / n)| ≤ 2 ∧ |1 / val n * L - val (d64 0x3ff0000000000000 / n) * L| ≤
        1 / 2 ^ 52 * |val (d64 0x3ff0000000000000 / n) * L| := by
  have h1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have n0 : val n ≠ 0 := fun h => by rw [h, abs_zero] at n1; norm_num at n1
  have hp : 0 < |val n| := by linarith only [n1]
  have i1 : |1 / val n| ≤ 1 := by rw [abs_div, abs_one]; exact (div_le_one hp).2 n1
  have fy : Fin64 (d64 0x3ff0000000000000 / n) :=
    div_fin h1.1 fn n0 (by rw [h1.2]; exact i1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have vy := div_val fn fy
  rw [h1.2] at vy
  have ey := weaken_η (roundAt_err (1 / val n))
  rw [← vy] at ey
  have b := abs_le_of_sub ey
  have i2 : 1 / 2 ^ 53 ≤ |1 / val n| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hp n2
  have c := abs_sub_abs_le_abs_sub (1 / val n) (val (d64 0x3ff0000000000000 / n))
  rw [abs_sub_comm] at c
  refine ⟨fy, by linarith only [c, ey, i2], by linarith only [b, i1], ?_⟩
  rw [← sub_mul, abs_mul, abs_mul, abs_sub_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [c, ey, i2]) (abs_nonneg _)

theorem rootnfRed_ok (hL : l64TabOK R Lh Ll = true) :
    (rootnfRed (fkTab R Lh Ll)).OK fun x n => 1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val x) := by
  intro x n h
  obtain ⟨x1, x2, x4, hn, h0⟩ := pownfG'_dom h
  obtain ⟨fn, vn, n1, -⟩ := cvt_128 hn h0
  obtain ⟨fy, y0, by', e⟩ := div_err (L := Real.logb 2 (Mathri.F32.val x)) fn n1
    (by rw [vn, ← Int.cast_abs]; exact_mod_cast hn)
  rw [vn] at e
  unfold rootnfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval (fkTab R Lh Ll) x _ (f := fun w kt => (d64 0x3ff0000000000000 / cvt64F n, w, kt, ()))
    (fun _ _ _ _ _ => rfl)]
  exact ⟨_, (fkIn_spec hL x1 x2 x4).toK (log_le128 x1 x2), fy, le_trans (by norm_num) y0, by'.trans (by norm_num), e⟩

theorem rootnfEnds_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : RootnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) : RootnEnds32 f' :=
  RootnEnds.patch h nan_fin32 fun x n => (H x n).imp_right pownfG'_ends

/-- `2^X` is the root. -/
theorem root_X {x : Binary32} {n : BitVec 64} (hx : 0 < Mathri.F32.val x) :
    (2 : ℝ) ^ (1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val x)) = rootR (Mathri.F32.val x) n.toInt := by
  rw [two_X hx]
  unfold rootR powR
  rw [ite_eq_right (not_lt.2 hx.le)]

variable (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true) (name slowName thm : String)

def rootnfPN {S : Poly} {p : ℤ} (hS : TierPN S p) (C : CertifiedRootnf) (hC : C.p ≤ p) : CertifiedRootnf where
  fn := ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll)).pn (fkExp E) S) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll)).pn (fkExp E) S) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval pownfG' slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, rootnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.pn_spec (rootnfRed_ok hL) hE hS h.1
        rwa [root_X (pownfG'_ends h.1).2.1] at this
      · exact close_le (C.sound.1 x n hd) hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def rootnfCR (C : CertifiedRootnfCR) : CertifiedRootnfCR where
  fn := ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll)).cr (fkExp E)) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll)).cr (fkExp E)) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval pownfG' slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, rootnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.cr_spec (rootnfRed_ok hL) hE h.1 h.2
        rwa [root_X (pownfG'_ends h.1).2.1] at this
      · exact C.sound.1 x n hd
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

/-- `x` at both ends for `n = 1` and a positive normal `x`; `body` elsewhere. -/
def exact1 (body : Exp [.u64, .f32] (.tup [.f32, .f32])) : Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .ite (.eq (.or (.ite (.eq (v# 0) (.word 1#64)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32)
        (.word 1#32))) (.word 0#32))
    (.tcons (v# 1) (.tcons (v# 1) .tnil)) body

/-- The test of `exact1`. -/
def isOne (x : Binary32) (n : BitVec 64) : Bool := decide (((if decide (n = 1#64) then 0#32
  else 1#32) ||| (if decide ((wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32
    else 1#32)) = 0#32)

theorem exact1_eval (body : Exp [.u64, .f32] (.tup [.f32, .f32])) (x : Binary32) (n : BitVec 64)
    {z : Binary32 × Binary32 × Unit} (hz : body.evalP P0 (.cons n (.cons x .nil)) = z) :
    (exact1 body).evalP P0 (.cons n (.cons x .nil)) = if isOne x n = true then (x, x, ()) else z := by
  subst hz; rfl

theorem rootR_one {x : ℝ} (hx : 0 < x) : rootR x 1 = x := by
  unfold rootR; rw [ite_eq_right (not_lt.2 hx.le)]; norm_num

def rootnfIn (C : CertifiedRootnfIn) : CertifiedRootnfIn where
  fn := ⟨name, exact1 (front2 pownfG' ((rootnfRed (fkTab R Lh Ll)).enc (fkExp E)) slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have e := fun x n => exact1_eval _ x n (front2_eval pownfG' slowName ((rootnfRed (fkTab R Lh Ll)).enc
      (fkExp E)) C.fn.body (pool := P0) (.cons n (.cons x .nil)))
    obtain ⟨c1, c2, c3⟩ := C.sound
    have ends : ∀ {g : Binary32 × Binary32 → Binary32}, RootnEnds32 (fun x n => g (C.fn.run x n)) →
        RootnEnds32 (fun x n => g (Fn2NI.run ⟨name, exact1 (front2 pownfG'
          ((rootnfRed (fkTab R Lh Ll)).enc (fkExp E)) slowName C.fn.body)⟩ x n)) := by
      intro g hc
      refine RootnEnds.patch hc nan_fin32 fun x n => ?_
      unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h1 h2
      · obtain ⟨a, b⟩ := or2 h1
        obtain ⟨fx, px⟩ := normal_x (of_decide_eq_true b)
        exact .inr ⟨fx, px, by rw [of_decide_eq_true a]; decide⟩
      · exact .inr (pownfG'_ends h2.1)
      · exact .inl rfl
    refine ⟨fun x n hd => ?_, ends (g := Prod.fst) c2, ends (g := Prod.snd) c3⟩
    unfold Fn2NI.run Exp.eval
    simp only [e]
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := or2 h1
      obtain ⟨fx, px⟩ := normal_x (of_decide_eq_true b)
      rw [of_decide_eq_true a, show (1#64).toInt = 1 from rfl, rootR_one px]
      exact Mathri.F32.enclX_self fx
    · have := FRed.enc_spec (rootnfRed_ok hL) hE h2.1 h2.2
      rwa [root_X (pownfG'_ends h2.1).2.1] at this
    · exact c1 x n hd

end Mathri.Rootn.F32
