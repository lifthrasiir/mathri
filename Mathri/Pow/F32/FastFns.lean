/-
The certified binary32 `pow`, `powr` and `pown` with a fast path of `Mathri.Pow.F32.FastRed` in front of a
whole certified program, called cold (`Mathri.Pow.F64.front1`, `front2`), with FMA or without (`nf`): `powfPN`,
`powrfPN`, `pownfPN` within `2^p` ulp, `powfCR`, `powrfCR`, `pownfCR` correctly rounded, `powfIn`, `powrfIn`, `pownfIn` the interval versions.

`pownfPN` answers `n = 0` beside the kernel (`front1x`). `pownfIn` answers `n = 0` and `n = 1`, where `x^n` is a binary32 and the test of the neighbours fails: `1` at both
ends before the kernel, for a positive normal `x`, and `x` at both ends by a select after it (`exact1K`), which the
SPMD versions, whose `n` may well be `1` in some lane, pay less than a branch.
-/
module

public import Mathri.Pow.F32.FastRed
public import Mathri.Pow.F64.Front
import Mathri.Pow.Patch
import Mathri.F32.EndsX
import Mathri.F32.Class
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64 (front1 front2 front1x front1_eval front2_eval front1x_eval)
open Mathri.Pow.F64.Lite (Poly)

theorem close_le {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · exact .inl ⟨hf, hb.trans hp⟩
  · exact .inr ⟨hi, hb.trans_le (by linarith only [hp])⟩

theorem nan_fin32 (x : Binary32) (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isFinite x = false :=
  Bool.eq_false_iff.2 (F32.nan_not_fin h)

/-! ## The specifications carry over -/

theorem powfG'_ends {x y : Binary32} (h : powfG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    F32.Fin32 x ∧ 0 < F32.val x ∧ ExecFloat.Binary.toNatBits x ≠ pw32.one ∧ F32.Fin32 y ∧ F32.val y ≠ 0 := by
  obtain ⟨x1, x2, x3, -, fy, y0⟩ := powfG'_dom h
  obtain ⟨fx, px, -⟩ := word_pos x1 x2
  exact ⟨fx, px, x3, fy, y0⟩

theorem pownfG'_ends {x : Binary32} {n : BitVec 64} (h : pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    F32.Fin32 x ∧ 0 < F32.val x ∧ n ≠ 0#64 := by
  obtain ⟨x1, x2, -, h0⟩ := pownfG'_dom h
  obtain ⟨fx, px, -⟩ := word_pos x1 x2
  exact ⟨fx, px, h0⟩

theorem powEnds_patch {f f' : Binary32 → Binary32 → Binary32} (h : PowEnds32 f)
    (H : ∀ x y, f' x y = f x y ∨ powfG'.evalP P0 (.cons y (.cons x .nil)) = true) : PowEnds32 f' :=
  PowEnds.patch h nan_fin32 one_bits fun x y => (H x y).imp_right powfG'_ends

theorem powrEnds_patch {f f' : Binary32 → Binary32 → Binary32} (h : PowrEnds32 f)
    (H : ∀ x y, f' x y = f x y ∨ powfG'.evalP P0 (.cons y (.cons x .nil)) = true) : PowrEnds32 f' :=
  PowrEnds.patch h nan_fin32 one_bits fun x y => (H x y).imp_right powfG'_ends

theorem pownEnds_patch {f f' : Binary32 → BitVec 64 → Binary32} (h : PownEnds32 f)
    (H : ∀ x n, f' x n = f x n ∨ pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) : PownEnds32 f' :=
  PownEnds.patch h nan_fin32 fun x n => (H x n).imp_right pownfG'_ends

/-- `2^X` is the power. -/
theorem two_X {x : Binary32} (hx : 0 < F32.val x) (Y : ℝ) :
    (2 : ℝ) ^ (Y * Real.logb 2 (F32.val x)) = powR (F32.val x) Y := by
  unfold powR
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

variable {R Lh Ll E : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)

/-! ## Within `2^p` ulp -/

private theorem one32 : F32.Fin32 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 1 := by
  have f : F32.Fin32 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) :=
    (F32.fin_iff_word _).2 (by rw [one_bits]; norm_num)
  have h := F32.abs_val_word f (by rw [one_bits]; norm_num)
  obtain ⟨s1, -, -, -⟩ := F32.val_word_sign _ f
  rw [abs_of_nonneg (s1 (by rw [one_bits]; norm_num)), one_bits] at h
  exact ⟨f, by rw [h]; unfold F32.wordAbs32; norm_num⟩

section PN
variable {S : Poly} {p : ℤ} (hS : TierPN S p) (name slowName thm : String)

def powfPN (C : CertifiedPowf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPowf where
  fn := ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName
        C.fn.body⟩ x y = _ := fun x y => front1_eval powfG' slowName _ C.fn.body _
    refine ⟨fun x y hd => ?_, powEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.pn_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE hS h.1
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact close_le (C.sound.1 x y hd) hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def powrfPN (C : CertifiedPowrf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPowrf where
  fn := ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName
        C.fn.body⟩ x y = _ := fun x y => front1_eval powfG' slowName _ C.fn.body _
    refine ⟨fun x y hd => ?_, powrEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.pn_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE hS h.1
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact close_le (C.sound.1 x y hd) hC
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def pownfPN (C : CertifiedPownf) (hC : C.p ≤ p) (nf : Bool := false) : CertifiedPownf where
  fn := ⟨name, front1x pownfGz F64.is0 (.f32 0x3f800000) ((pownfRed (fkTab R Lh Ll) nf).pn (fkExp E) S nf) slowName
    C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1x pownfGz F64.is0 (.f32 0x3f800000) ((pownfRed (fkTab R Lh Ll) nf).pn
        (fkExp E) S nf) slowName C.fn.body⟩ x n = _ := fun x n => front1x_eval pownfGz slowName _ _ _ C.fn.body _
    refine ⟨fun x n fx hx => ?_, pownEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · rw [of_decide_eq_true (p := n = 0#64) h1.2, show (0#64).toInt = 0 from rfl, zpow_zero]
        refine .inl ⟨one32.1, ?_⟩
        change |F32.val (ExecFloat.Binary.ofNatBits pw32.one) - 1| ≤ _
        rw [one32.2, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (le_trans (by positivity) (F32.ulp_ge 1))
      · have g := pownfGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩
        have := FRed.pn_spec (nf := nf) (pownfRed_ok (nf := nf) hL) hE hS g
        rw [two_X (pownfG'_ends g).2.1] at this
        unfold powR at this
        rwa [Real.rpow_intCast] at this
      · exact close_le (C.sound.1 x n fx hx) hC
    · rw [e]; split_ifs with h1 h
      · left; rw [of_decide_eq_true (p := n = 0#64) h1.2]; exact (C.sound.2.1 x).symm
      · exact .inr (pownfGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)
      · exact .inl rfl
end PN

/-! ## Correctly rounded -/

section CR
variable (name slowName thm : String)

def powfCR (C : CertifiedPowfCR) (nf : Bool := false) : CertifiedPowfCR where
  fn := ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName
        C.fn.body⟩ x y = _ := fun x y => front1_eval powfG' slowName _ C.fn.body _
    refine ⟨fun x y hd => ?_, powEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.cr_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE h.1 h.2
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact C.sound.1 x y hd
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def powrfCR (C : CertifiedPowrfCR) (nf : Bool := false) : CertifiedPowrfCR where
  fn := ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2.run ⟨name, front1 powfG' ((powfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName
        C.fn.body⟩ x y = _ := fun x y => front1_eval powfG' slowName _ C.fn.body _
    refine ⟨fun x y hd => ?_, powrEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · have := FRed.cr_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE h.1 h.2
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact C.sound.1 x y hd
    · rw [e]; split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def pownfCR (C : CertifiedPownfCR) (nf : Bool := false) : CertifiedPownfCR where
  fn := ⟨name, front1x pownfGz F64.is0 (.f32 0x3f800000) ((pownfRed (fkTab R Lh Ll) nf).cr (fkExp E) nf) slowName
    C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2N.run ⟨name, front1x pownfGz F64.is0 (.f32 0x3f800000) ((pownfRed (fkTab R Lh Ll) nf).cr
        (fkExp E) nf) slowName C.fn.body⟩ x n = _ := fun x n => front1x_eval pownfGz slowName _ _ _ C.fn.body _
    refine ⟨fun x n fx hx => ?_, pownEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · rw [of_decide_eq_true (p := n = 0#64) h1.2, show (0#64).toInt = 0 from rfl, zpow_zero]
        refine ⟨fun _ => ⟨one32.1, ?_⟩, fun g => absurd g (not_le.2 ?_)⟩
        · refine one32.2.trans ?_
          have := F32.roundAt_of_onGrid (F32.onGrid_val one32.1)
          rw [one32.2] at this; exact this.symm
        · rw [abs_one, ovf32_def]; norm_num
      · have g := pownfGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩
        have := FRed.cr_spec (nf := nf) (pownfRed_ok (nf := nf) hL) hE g h.2
        rw [two_X (pownfG'_ends g).2.1] at this
        unfold powR at this
        rwa [Real.rpow_intCast] at this
      · exact C.sound.1 x n fx hx
    · rw [e]; split_ifs with h1 h
      · left; rw [of_decide_eq_true (p := n = 0#64) h1.2]; exact (C.sound.2.1 x).symm
      · exact .inr (pownfGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)
      · exact .inl rfl
end CR

/-! ## The interval versions -/

variable (name slowName thm : String)

def powfIn (C : CertifiedPowfIn) (nf : Bool := false) : CertifiedPowfIn where
  fn := ⟨name, front2 powfG' ((powfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Exp.evalP P0 (front2 powfG' ((powfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf) slowName C.fn.body)
        (.cons y (.cons x .nil)) = _ := fun x y => front2_eval powfG' slowName _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x y hd => ?_, powEnds_patch c2 fun x y => ?_, powEnds_patch c3 fun x y => ?_⟩
    · unfold Fn2I.run Exp.eval
      simp only [e]
      split_ifs with h
      · have := FRed.enc_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE h.1 h.2
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact c1 x y hd
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

def powrfIn (C : CertifiedPowrfIn) (nf : Bool := false) : CertifiedPowrfIn where
  fn := ⟨name, front2 powfG' ((powfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Exp.evalP P0 (front2 powfG' ((powfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf) slowName C.fn.body)
        (.cons y (.cons x .nil)) = _ := fun x y => front2_eval powfG' slowName _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x y hd => ?_, powrEnds_patch c2 fun x y => ?_, powrEnds_patch c3 fun x y => ?_⟩
    · unfold Fn2I.run Exp.eval
      simp only [e]
      split_ifs with h
      · have := FRed.enc_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE h.1 h.2
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact c1 x y hd
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

/-- `1` at both ends for `n = 0` and a positive normal `x`; `body` elsewhere. -/
def exact0 (body : Exp [.u64, .f32] (.tup [.f32, .f32])) : Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .ite (.eq (.or (.ite (.eq (v# 0) (.word 0#64)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32)
        (.word 1#32))) (.word 0#32))
    (.tcons (.f32 0x3f800000) (.tcons (.f32 0x3f800000) .tnil)) body

/-- `x` at both ends for `n = 1`, with the flag `0`; what `k` gives for the other `n`. -/
def exact1K (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) : Exp [.u64, .f32] (.tup [.f32, .f32, .u64]) :=
  .unpack (names := ["lo", "hi", "flag"]) k (.let_ "one" (.eq (v# 3) (.word 1#64)) (.tcons (.ite (v# 0) (v# 5) (v# 3)) (.tcons (.ite (v# 0) (v# 5) (v# 2))
    (.tcons (.ite (v# 0) (.word 0#64) (v# 1)) .tnil))))

/-- The test of `exact0`. -/
def is0 (x : Binary32) (n : BitVec 64) : Bool := decide (((if decide (n = 0#64) then 0#32
  else 1#32) ||| (if decide ((wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32
    else 1#32)) = 0#32)

theorem exact0_eval (body : Exp [.u64, .f32] (.tup [.f32, .f32])) (x : Binary32) (n : BitVec 64)
    {z : Binary32 × Binary32 × Unit} (hz : body.evalP P0 (.cons n (.cons x .nil)) = z) :
    (exact0 body).evalP P0 (.cons n (.cons x .nil)) = if is0 x n = true then
      (ExecFloat.Binary.ofNatBits pw32.one, ExecFloat.Binary.ofNatBits pw32.one, ()) else z := by
  subst hz; rfl

theorem exact1K_eval (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) (x : Binary32) (n : BitVec 64) :
    (exact1K k).evalP P0 (.cons n (.cons x .nil)) = if n = 1#64 then (x, x, 0#64, ()) else
      ((k.evalP P0 (.cons n (.cons x .nil))).1, (k.evalP P0 (.cons n (.cons x .nil))).2.1,
        (k.evalP P0 (.cons n (.cons x .nil))).2.2.1, ()) := by
  simp only [exact1K, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> rfl

theorem or2 {a b : Prop} [Decidable a] [Decidable b]
    (h : decide (((if a then 0#32 else 1#32) ||| (if b then 0#32 else 1#32)) = 0#32) = true) : a ∧ b := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  constructor
  · by_contra g; rw [ite_eq_right g] at h1; exact absurd h1 (by decide)
  · by_contra g; rw [ite_eq_right g] at h2; exact absurd h2 (by decide)

theorem normal_x {x : Binary32} (h : (wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) :
    F32.Fin32 x ∧ 0 < F32.val x := by
  obtain ⟨a, b⟩ := sub_lt (c := 0x00800000) (d := 0x7f000000) (F32.bits32_lt x) (by norm_num) h
  obtain ⟨fx, px, -⟩ := word_pos (x := x) (by omega) (by omega)
  exact ⟨fx, px⟩

def pownfIn (C : CertifiedPownfIn) (nf : Bool := false) : CertifiedPownfIn where
  fn := ⟨name, exact0 (front2 pownfG' (exact1K ((pownfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf)) slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have e := fun x n => exact0_eval _ x n (front2_eval pownfG' slowName (exact1K ((pownfRed (fkTab R Lh Ll) nf).enc
      (fkExp E) nf)) C.fn.body (pool := P0) (.cons n (.cons x .nil)))
    obtain ⟨c1, c2, c3⟩ := C.sound
    have ends : ∀ {g : Binary32 × Binary32 → Binary32}, (∀ z, g (z, z) = z) →
        PownEnds32 (fun x n => g (C.fn.run x n)) →
        PownEnds32 (fun x n => g (Fn2NI.run ⟨name, exact0 (front2 pownfG'
          (exact1K ((pownfRed (fkTab R Lh Ll) nf).enc (fkExp E) nf)) slowName C.fn.body)⟩ x n)) := by
      intro g hz hc
      refine PownEnds.patch hc nan_fin32 fun x n => ?_
      unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h1 h2
      · left; rw [of_decide_eq_true (or2 h1).1]; exact (hz _).trans (hc.1 x).symm
      · exact .inr (pownfG'_ends h2.1)
      · exact .inl rfl
    refine ⟨fun x n fx hx => ?_, ends (g := Prod.fst) (fun _ => rfl) c2, ends (g := Prod.snd) (fun _ => rfl) c3⟩
    unfold Fn2NI.run Exp.eval
    simp only [e]
    split_ifs with h1 h2
    · rw [of_decide_eq_true (or2 h1).1]
      have := F32.enclX_self one32.1
      rw [one32.2] at this
      simpa using this
    · obtain ⟨hg, hf⟩ := h2
      rw [exact1K_eval] at hf ⊢
      by_cases hn : n = 1#64
      · rw [ite_eq_left hn, hn, show (1#64).toInt = 1 from rfl, zpow_one]; exact F32.enclX_self fx
      rw [ite_eq_right hn] at hf ⊢
      have := FRed.enc_spec (nf := nf) (pownfRed_ok (nf := nf) hL) hE hg hf
      rw [two_X (pownfG'_ends hg).2.1] at this
      unfold powR at this
      rwa [Real.rpow_intCast] at this
    · exact c1 x n fx hx

end Mathri.Pow.F32.Fast
