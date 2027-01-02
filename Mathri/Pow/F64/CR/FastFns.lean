/-
The certified binary64 `pow`, `powr` and `pown` with a fast path of `Mathri.Pow.F64.CR.FastRed` in
front of a whole certified program, called cold (`Mathri.Pow.F64.front1`, `front2`): `powP0`, `powrP0`,
`pownP0` within `2^p` ulp, `powCR`, `powrCR`, `pownCR` correctly rounded. The interval versions are in
`Mathri.Pow.F64.IN.Outer`.

`pownPN` and `pownCR` answer `n = 0` beside the kernel (`front1x`). Those of `pow` and `powr` answer `|y| < 2^-70`
(`Mathri.Pow.F64.TinyY`), which their guard leaves out.
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.TinyY
public import Mathri.Pow.F64.Front
import Mathri.Pow.Patch
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK)

theorem one_bits64 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = pw64.one :=
  toNatBits_ofNatBits_lt _ (by decide)

theorem nan_fin64 (x : Binary64) (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isFinite x = false :=
  Bool.eq_false_iff.2 (nan_not_fin h)

/-! ## The specifications carry over -/

theorem powEnds_patch {f f' : Binary64 → Binary64 → Binary64} (h : PowEnds64 f)
    (H : ∀ x y, f' x y = f x y ∨ (powG'.evalP P0 (.cons y (.cons x .nil)) = true ∨
      tinyG.evalP P0 (.cons y (.cons x .nil)) = true)) : PowEnds64 f' :=
  PowEnds.patch h nan_fin64 one_bits64 fun x y => (H x y).imp_right fun h => h.elim powG'_dom fun h => by
    obtain ⟨a, b, c, d, e, -⟩ := tinyG_dom h; exact ⟨a, b, c, d, e⟩

theorem powrEnds_patch {f f' : Binary64 → Binary64 → Binary64} (h : PowrEnds64 f)
    (H : ∀ x y, f' x y = f x y ∨ (powG'.evalP P0 (.cons y (.cons x .nil)) = true ∨
      tinyG.evalP P0 (.cons y (.cons x .nil)) = true)) : PowrEnds64 f' :=
  PowrEnds.patch h nan_fin64 one_bits64 fun x y => (H x y).imp_right fun h => h.elim powG'_dom fun h => by
    obtain ⟨a, b, c, d, e, -⟩ := tinyG_dom h; exact ⟨a, b, c, d, e⟩

theorem pownEnds_patch {f f' : Binary64 → BitVec 64 → Binary64} (h : PownEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ pownG'.evalP P0 (.cons n (.cons x .nil)) = true) : PownEnds64 f' :=
  PownEnds.patch h nan_fin64 fun x n => (H x n).imp_right pownG'_dom

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

/-! ## Within `2^p` ulp -/

section PN

variable (k : Exp [.f64, .f64] (.tup [.f64, .u64])) (kn : Exp [.u64, .f64] (.tup [.f64, .u64]))

/-- What a fast path of `pow` promises. -/
def PowKOK (p : ℤ) : Prop := k.hasFail = false ∧ ∀ x y : Binary64,
  powG'.evalP P0 (.cons y (.cons x .nil)) = true → (k.evalP P0 (.cons y (.cons x .nil))).2.1 = 0#64 →
    Close64 (k.evalP P0 (.cons y (.cons x .nil))).1 (powR (val x) (val y)) p

/-- What a fast path of `pown` promises. -/
def PownKOK (p : ℤ) : Prop := kn.hasFail = false ∧ ∀ (x : Binary64) (n : BitVec 64),
  pownG'.evalP P0 (.cons n (.cons x .nil)) = true → (kn.evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64 →
    Close64 (kn.evalP P0 (.cons n (.cons x .nil))).1 (val x ^ n.toInt) p

variable {k kn}

def powPN {p : ℤ} (hk : PowKOK k p) (name slowName thm : String) (C : CertifiedPow) (hC : C.p ≤ p)
    (hk0 : 0 ≤ p := by decide) :
    CertifiedPow where
  fn := ⟨name, front1q powG' k tinyG (.f64 0x3ff0000000000000) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, front1q powG' k tinyG (.f64 0x3ff0000000000000) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1q_eval powG' slowName k _ _ C.fn.body _
    refine ⟨fun x y hd => ?_, powEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h h2
      · exact hk.2 x y h.1 h.2
      · exact tiny_close h2.2 hk0
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h h2
      · exact .inr (.inl h.1)
      · exact .inr (.inr h2.2)
      · exact .inl rfl
  noFail x y := front1q_fails powG' slowName rfl k hk.1 tinyG rfl _ rfl C.fn.body _ (C.noFail x y)

def powrPN {p : ℤ} (hk : PowKOK k p) (name slowName thm : String) (C : CertifiedPowr) (hC : C.p ≤ p)
    (hk0 : 0 ≤ p := by decide) :
    CertifiedPowr where
  fn := ⟨name, front1q powG' k tinyG (.f64 0x3ff0000000000000) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, front1q powG' k tinyG (.f64 0x3ff0000000000000) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1q_eval powG' slowName k _ _ C.fn.body _
    refine ⟨fun x y hd => ?_, powrEnds_patch C.sound.2 fun x y => ?_⟩
    · rw [e]; split_ifs with h h2
      · exact hk.2 x y h.1 h.2
      · exact tiny_close h2.2 hk0
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h h2
      · exact .inr (.inl h.1)
      · exact .inr (.inr h2.2)
      · exact .inl rfl
  noFail x y := front1q_fails powG' slowName rfl k hk.1 tinyG rfl _ rfl C.fn.body _ (C.noFail x y)

/-- `x^0 = 1` in the format. -/
theorem one_fin : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option exponentiation.threshold 2000 in
theorem one_lt_ovf : (1 : ℝ) < ovf64 := by rw [ovf64_def]; norm_num

theorem is0_iff {β : Ty} {n : BitVec 64} {x : β.denote} (h : (is0 (β := β)).evalP P0 (.cons n (.cons x .nil)) = true) :
    n = 0#64 := of_decide_eq_true h

def pownPN {p : ℤ} (hk : PownKOK kn p) (name slowName thm : String) (C : CertifiedPown) (hC : C.p ≤ p) :
    CertifiedPown where
  fn := ⟨name, front1x pownGz is0 (.f64 0x3ff0000000000000) kn slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1x pownGz is0 (.f64 0x3ff0000000000000) kn slowName C.fn.body⟩ x n = _ :=
      fun x n => front1x_eval pownGz slowName kn _ _ C.fn.body _
    refine ⟨fun x n fx hx => ?_, pownEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · rw [is0_iff h1.2, show (0#64).toInt = 0 from rfl, zpow_zero]
        refine .inl ⟨one_fin.1, ?_⟩
        change |val (d64 0x3ff0000000000000) - 1| ≤ _
        rw [one_fin.2, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge 1))
      · exact hk.2 x n (pownGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩) h.2
      · exact (C.sound.1 x n fx hx).mono hC
    · rw [e]; split_ifs with h1 h
      · left; rw [is0_iff h1.2]; exact (C.sound.2.1 x).symm
      · exact .inr (pownGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)
      · exact .inl rfl
  noFail x n := by
    refine (front1x_fails pownGz slowName rfl kn hk.1 is0 rfl _ rfl C.fn.body _).trans ?_
    split_ifs
    · rfl
    · rfl
    · exact C.noFail x n

end PN

include hT hE hE' in
theorem powP0_ok {p : ℤ} (hp : 0 ≤ p) (nf : Bool := false) : PowKOK ((powRed T nf).p0 E nf) p :=
  ⟨(powRed T nf).p0_nf E nf, fun x y hg h => by
    have := Red.p0_spec nf (powRed_ok hT nf) hE hE' hp hg h
    rwa [powRed_X (powG'_dom hg).2.1] at this⟩

include hT hE hE' in
theorem pownP0_ok {p : ℤ} (hp : 0 ≤ p) (nf : Bool := false) : PownKOK ((pownRed T nf).p0 E nf) p :=
  ⟨(pownRed T nf).p0_nf E nf, fun x n hg h => by
    have := Red.p0_spec nf (pownRed_ok hT nf) hE hE' hp hg h
    rwa [pownRed_X (pownG'_dom hg).2.1] at this⟩

/-! ## Correctly rounded -/

def powCR (name slowName thm : String) (C : CertifiedPowCR) (nf : Bool := false) : CertifiedPowCR where
  fn := ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_eval powG' slowName _ C.fn.body _
    have hf : ∀ x y, Fn2D.fails ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_fails powG' slowName rfl _ ((powRed T nf).cr_nf E nf) C.fn.body _
    refine ⟨fun x y hd hF => ?_, powEnds_patch C.sound.2.1 fun x y => ?_, fun x y hy => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · have := Red.cr_spec nf (powRed_ok hT nf) hE hE' h.1 h.2
        rwa [powRed_X (powG'_dom h.1).2.1] at this
      · exact C.sound.1 x y hd hF
    · rw [e]; split_ifs with h
      · exact .inr (.inl h.1)
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x y hy

def powrCR (name slowName thm : String) (C : CertifiedPowrCR) (nf : Bool := false) : CertifiedPowrCR where
  fn := ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_eval powG' slowName _ C.fn.body _
    have hf : ∀ x y, Fn2D.fails ⟨name, front1 powG' ((powRed T nf).cr E nf) slowName C.fn.body⟩ x y = _ :=
      fun x y => front1_fails powG' slowName rfl _ ((powRed T nf).cr_nf E nf) C.fn.body _
    refine ⟨fun x y hd hF => ?_, powrEnds_patch C.sound.2.1 fun x y => ?_, fun x y hy => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h
      · have := Red.cr_spec nf (powRed_ok hT nf) hE hE' h.1 h.2
        rwa [powRed_X (powG'_dom h.1).2.1] at this
      · exact C.sound.1 x y hd hF
    · rw [e]; split_ifs with h
      · exact .inr (.inl h.1)
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · exact C.sound.2.2 x y hy

def pownCR (name slowName thm : String) (C : CertifiedPownCR) (nf : Bool := false) : CertifiedPownCR where
  fn := ⟨name, front1x pownGz is0 (.f64 0x3ff0000000000000) ((pownRed T nf).cr E nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1x pownGz is0 (.f64 0x3ff0000000000000) ((pownRed T nf).cr E nf) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_eval pownGz slowName _ _ _ C.fn.body _
    have hf : ∀ x n, Fn2ND.fails ⟨name, front1x pownGz is0 (.f64 0x3ff0000000000000) ((pownRed T nf).cr E nf) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_fails pownGz slowName rfl _ ((pownRed T nf).cr_nf E nf) is0 rfl _ rfl
          C.fn.body _
    refine ⟨fun x n fx hx hF => ?_, pownEnds_patch C.sound.2.1 fun x n => ?_, fun x n hn => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h1 h
      · rw [is0_iff h1.2, show (0#64).toInt = 0 from rfl, zpow_zero]
        refine ⟨fun _ => ⟨one_fin.1, ?_⟩, fun g => absurd g (not_le.2 ?_)⟩
        · refine one_fin.2.trans ?_
          have := roundAt_of_onGrid (onGrid_val one_fin.1)
          rw [one_fin.2] at this; exact this.symm
        · rw [abs_one]; exact one_lt_ovf
      · have := Red.cr_spec nf (pownRed_ok hT nf) hE hE' (pownGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩) h.2
        rwa [pownRed_X (pownG'_dom (pownGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)).2.1] at this
      · exact C.sound.1 x n fx hx hF
    · rw [e]; split_ifs with h1 h
      · left; rw [is0_iff h1.2]; exact (C.sound.2.1.1 x).symm
      · exact .inr (pownGz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · rfl
      · exact C.sound.2.2 x n hn

end Mathri.Pow.F64.Fs
