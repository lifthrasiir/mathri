/-
The binary32 `rootn` on the binary64 kernel of `powf_cr` (`Mathri.Pow.F32.FastRed`): `x^(1/n)` as `pownf`, with
`y = RN(1/n)`, in front of a whole certified program, called cold: `rootnfCR`, `rootnfPN`, `rootnfIn`. The last
answers `n = 1`, whose root is a binary32, with `x` at both ends before that, and runs on `|x|` with the kernel of
`Mathri.Pow.F32.ClampIn`, for `x > 0` or an odd `n`.
-/
module

public import Mathri.Rootn.Spec
public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.ClampIn
import Mathri.Rootn.Patch
import Mathri.F32.EndsX
import Mathri.F64.Err
import Mathri.Pow.F64.CR.SpecN
import Mathri.F64.Word
import Mathri.F32.Neg
import Mathri.F32.Bits
import Mathri.Pow.F32.Shell

@[expose] public section

namespace Mathri.Rootn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.F32 (wordOf)
open Mathri.Pow Mathri.Pow.F32.Fast
open Mathri.Pow.F32.Clamp (encC encC_spec signK signK_eval signK_flag pownfGa pownfGa_dom pownfRedA sign_word)
open Mathri.Pow.F64 (front1 front2 front1_eval front2_eval)
open Mathri.Pow.F64.Lite (Poly)

def rootnfRed (T : List (BitVec 64)) (nf : Bool := false) : FRed .u64 where
  g := pownfG'
  red := .let_ "y" (.div64 (.f64 0x3ff0000000000000) (.cvt64 (v# 0)))
    (.let_ "" (v# 2) (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

variable {R Lh Ll E : List (BitVec 64)}

private theorem div_err {n : Binary64} {L : ℝ} (fn : Fin64 n) {m : ℝ} (hm : |m - val n| ≤ 102 / 100 / 2 ^ 53 * |val n|)
    (n1 : 1 / 2 ≤ |val n|) (n2 : |val n| ≤ 2 ^ 64) :
    Fin64 (d64 0x3ff0000000000000 / n) ∧ 1 / 2 ^ 65 ≤ |val (d64 0x3ff0000000000000 / n)| ∧
      |val (d64 0x3ff0000000000000 / n)| ≤ 3 ∧ |1 / m * L - val (d64 0x3ff0000000000000 / n) * L| ≤
        1 / 2 ^ 51 * |val (d64 0x3ff0000000000000 / n) * L| := by
  have h1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have n0 : val n ≠ 0 := fun h => by rw [h, abs_zero] at n1; norm_num at n1
  have hp : 0 < |val n| := by linarith only [n1]
  have i1 : |1 / val n| ≤ 2 := by rw [abs_div, abs_one, div_le_iff₀ hp]; linarith only [n1]
  have fy : Fin64 (d64 0x3ff0000000000000 / n) :=
    div_fin h1.1 fn n0 (by rw [h1.2]; exact i1.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have vy := div_val fn fy
  rw [h1.2] at vy
  have ey := weaken_η (roundAt_err (1 / val n))
  rw [← vy] at ey
  have b := abs_le_of_sub ey
  have i2 : 1 / 2 ^ 64 ≤ |1 / val n| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hp n2
  have c := abs_sub_abs_le_abs_sub (1 / val n) (val (d64 0x3ff0000000000000 / n))
  rw [abs_sub_comm] at c
  refine ⟨fy, by linarith only [c, ey, i2], by linarith only [b, i1], ?_⟩
  -- `1/m` against `1/n`
  have m1 : |1 / m - 1 / val n| ≤ 103 / 100 / 2 ^ 53 * |1 / val n| := by
    have hd := abs_sub_abs_le_abs_sub (val n) m
    rw [abs_sub_comm (val n) m] at hd
    have hm0 : (1 - 1 / 2 ^ 20) * |val n| ≤ |m| := by linarith only [hd, hm, hp]
    have mp : 0 < |m| := by linarith only [hm0, hp]
    have m0 := abs_pos.1 mp
    rw [show 1 / m - 1 / val n = -(m - val n) / m * (1 / val n) by field_simp; ring, abs_mul, abs_div, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ mp]
    linarith only [hm, hm0, hp]
  have t := abs_sub_le (1 / m) (1 / val n) (val (d64 0x3ff0000000000000 / n))
  rw [abs_sub_comm (1 / val n)] at t
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [c, ey, i2, m1, t]) (abs_nonneg _)

theorem rootnfRed_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (rootnfRed (fkTab R Lh Ll) nf).OK fun x n => 1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val x) := by
  intro x n h
  obtain ⟨x1, x2, x4, h0⟩ := pownfG'_dom h
  obtain ⟨fn, en, n1, n2⟩ := cvt64_near h0
  obtain ⟨fy, y0, by', e⟩ := div_err (L := Real.logb 2 (Mathri.F32.val x)) fn en (le_trans (by norm_num) n1)
    (n2.trans (le_of_eq (by norm_cast)))
  unfold rootnfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf (fkTab R Lh Ll) x _ (f := fun w kt => (d64 0x3ff0000000000000 / cvt64F n, w, kt, ()))
    (fun _ _ _ _ _ => rfl)]
  exact ⟨_, fkW_ok nf hL x1 x2 x4, fy, le_trans (by norm_num) y0, by'.trans (by norm_num), e⟩

theorem rootnfEnds_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : RootnEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) : RootnEnds32 f' :=
  RootnEnds.patch h nan_fin32 fun x n => (H x n).imp_right pownfG'_ends

/-- `2^X` is the root. -/
theorem root_X {x : Binary32} {n : BitVec 64} (hx : 0 < Mathri.F32.val x) :
    (2 : ℝ) ^ (1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val x)) = rootR (Mathri.F32.val x) n.toInt := by
  rw [two_X hx]
  unfold rootR powR
  rw [ite_eq_right (not_lt.2 hx.le)]

/-! ### The interval version: `|x|`, and the sign of `x` for an odd `n` -/

/-- The guard of `rootnfIn`: that of `pownfIn`, and `x > 0` or `n` odd. -/
def rootnfGa : Exp [.u64, .f32] .bool :=
  .note (.rem "|x| normal and not 1, n != 0, and x > 0 or n odd") <|
  .eq (.or (.or (.or (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x00800000#32))
      (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
    (.ite (.eq (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#32) (.word 0#32)))
    (.and (.shr (.bits (v# 1)) 31) (.xor (.trunc (v# 0)) (.word 1#32)))) (.word 0#32)

theorem rootnfGa_dom {x : Binary32} {n : BitVec 64} (h : rootnfGa.evalP P0 (.cons n (.cons x .nil)) = true) :
    pownfGa.evalP P0 (.cons n (.cons x .nil)) = true ∧ (Mathri.F32.val x < 0 → OddN n) := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  have g : pownfGa.evalP P0 (.cons n (.cons x .nil)) = true := decide_eq_true h1
  refine ⟨g, fun neg => ?_⟩
  obtain ⟨fx, x0, -⟩ := pownfGa_dom g
  have hw := Mathri.F32.bits32_lt x
  have e : wordOf x >>> 31 = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    have ge : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra c; exact absurd ((Mathri.F32.val_word_sign x fx).1 (not_le.1 c)) (not_le.2 neg)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (wordOf x).toNat = ExecFloat.Binary.toNatBits x from
      Nat.mod_eq_of_lt hw, show (1#32).toNat = 1 from rfl]
    omega
  change (wordOf x >>> 31) &&& (n.setWidth 32 ^^^ 1#32) = 0#32 at h2
  rw [e] at h2
  have b := congrArg (fun v => v.getLsbD 0) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth] at b
  have b : n.getLsbD 0 = true := by revert b; cases n.getLsbD 0 <;> decide
  have b : n.toNat % 2 = 1 := by
    rw [BitVec.getLsbD, Nat.testBit_zero] at b; exact of_decide_eq_true b
  unfold OddN
  rw [BitVec.toInt_eq_toNat_cond]
  have := n.isLt
  split_ifs <;> omega

/-- `1/n` and the logarithm of `|x|`. -/
def rootnfRedI (T : List (BitVec 64)) (nf : Bool) : FRed .u64 where
  g := rootnfGa
  red := .let_ "y" (.div64 (.f64 0x3ff0000000000000) (.cvt64 (v# 0)))
    (.let_ "ax" (.ofBits (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
      (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

theorem rootnfRedI_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (rootnfRedI (fkTab R Lh Ll) nf).OK fun x n =>
      1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val (ExecFloat.Binary.abs x)) := by
  intro x n h
  obtain ⟨-, -, x1, x2, x4, h0⟩ := pownfGa_dom (rootnfGa_dom h).1
  obtain ⟨fn, en, n1, n2⟩ := cvt64_near h0
  obtain ⟨fy, y0, by', e⟩ := div_err (L := Real.logb 2 (Mathri.F32.val (ExecFloat.Binary.abs x))) fn en
    (le_trans (by norm_num) n1) (n2.trans (le_of_eq (by norm_cast)))
  unfold rootnfRedI
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf (fkTab R Lh Ll) _ _ (f := fun w kt => (d64 0x3ff0000000000000 / cvt64F n, w, kt, ()))
    (fun _ _ _ _ _ => rfl), show (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.abs x from ofW32_ax x]
  exact ⟨_, fkW_ok nf hL x1 x2 x4, fy, le_trans (by norm_num) y0, by'.trans (by norm_num), e⟩

/-- The ends of the root from those of the root of `|x|`. -/
theorem signR_spec {k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])} {x : Binary32} {n : BitVec 64}
    (h : rootnfGa.evalP P0 (.cons n (.cons x .nil)) = true)
    (H : Mathri.F32.EnclX (k.evalP P0 (.cons n (.cons x .nil))).1 (k.evalP P0 (.cons n (.cons x .nil))).2.1
      ((2 : ℝ) ^ (1 / (n.toInt : ℝ) * Real.logb 2 (Mathri.F32.val (ExecFloat.Binary.abs x))))) :
    Mathri.F32.EnclX ((signK k).evalP P0 (.cons n (.cons x .nil))).1
      ((signK k).evalP P0 (.cons n (.cons x .nil))).2.1 (rootR (Mathri.F32.val x) n.toInt) := by
  obtain ⟨g, o⟩ := rootnfGa_dom h
  obtain ⟨fx, x0, x1, x2, -, -⟩ := pownfGa_dom g
  rw [root_X (word_pos x1 x2).2.1, Mathri.F32.val_abs fx] at H
  rw [signK_eval k fx x0]
  dsimp only
  rcases lt_or_gt_of_ne x0 with s | s
  · rw [ite_eq_left ⟨s, o s⟩]
    have e : rootR (Mathri.F32.val x) n.toInt = -rootR |Mathri.F32.val x| n.toInt := by
      unfold rootR
      rw [ite_eq_left s, ite_eq_right (not_lt.2 (abs_nonneg _)), abs_of_neg s]
    rw [e]; exact Mathri.F32.enclX_neg H
  · rw [ite_eq_right fun c => lt_asymm s c.1, ← abs_of_pos s]
    simpa only [abs_of_pos s] using H

/-! ### The certified functions -/

variable (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true) (name slowName thm : String)

def rootnfPN {S : Poly} {p : ℤ} (hS : TierPN S p) (C : CertifiedRootnf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedRootnf where
  fn := ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval pownfG' slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, rootnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.pn_spec (nf := nf) (rootnfRed_ok (nf := nf) hL) hE hS h.1
        rwa [root_X (pownfG'_ends h.1).2.1] at this
      · exact close_le (C.sound.1 x n hd) hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def rootnfCR (C : CertifiedRootnfCR) (nf : Bool := false) : CertifiedRootnfCR where
  fn := ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1 pownfG' ((rootnfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName
        C.fn.body⟩ x n = _ := fun x n => front1_eval pownfG' slowName _ C.fn.body _
    refine ⟨fun x n hd => ?_, rootnfEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.cr_spec (nf := nf) (rootnfRed_ok (nf := nf) hL) hE h.1 h.2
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

def rootnfIn (C : CertifiedRootnfIn) (nf : Bool := false) : CertifiedRootnfIn where
  fn := ⟨name, exact1 (front2 rootnfGa (signK (encC (rootnfRedI (fkTab R Lh Ll) nf) (fkExp E) nf))
    slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have e := fun x n => exact1_eval _ x n (front2_eval rootnfGa slowName (signK (encC (rootnfRedI (fkTab R Lh Ll) nf)
      (fkExp E) nf)) C.fn.body (pool := P0) (.cons n (.cons x .nil)))
    obtain ⟨c1, c2, c3⟩ := C.sound
    have ends : ∀ {g : Binary32 × Binary32 → Binary32}, RootnEnds32 (fun x n => g (C.fn.run x n)) →
        RootnEnds32 (fun x n => g (Fn2NI.run ⟨name, exact1 (front2 rootnfGa
          (signK (encC (rootnfRedI (fkTab R Lh Ll) nf) (fkExp E) nf)) slowName C.fn.body)⟩ x n)) := by
      intro g hc
      refine RootnEnds.patchOdd hc nan_fin32 fun x n => ?_
      unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h1 h2
      · obtain ⟨a, b⟩ := or2 h1
        obtain ⟨fx, px⟩ := normal_x (of_decide_eq_true b)
        exact .inr ⟨fx, px.ne', by rw [of_decide_eq_true a]; decide, fun s => absurd s (not_lt.2 px.le)⟩
      · obtain ⟨g, o⟩ := rootnfGa_dom h2.1
        obtain ⟨fx, x0, -, -, -, h0⟩ := pownfGa_dom g
        exact .inr ⟨fx, x0, h0, o⟩
      · exact .inl rfl
    refine ⟨fun x n hd => ?_, ends (g := Prod.fst) c2, ends (g := Prod.snd) c3⟩
    unfold Fn2NI.run Exp.eval
    simp only [e]
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := or2 h1
      obtain ⟨fx, px⟩ := normal_x (of_decide_eq_true b)
      rw [of_decide_eq_true a, show (1#64).toInt = 1 from rfl, rootR_one px]
      exact Mathri.F32.enclX_self fx
    · obtain ⟨fx, x0, -⟩ := pownfGa_dom (rootnfGa_dom h2.1).1
      exact signR_spec h2.1 (encC_spec (nf := nf) (rootnfRedI_ok (nf := nf) hL) hE h2.1
        ((signK_flag (encC (rootnfRedI (fkTab R Lh Ll) nf) (fkExp E) nf) fx x0 n).symm.trans h2.2))
    · exact c1 x n hd

end Mathri.Rootn.F32
