/-
The scalar `mathri_asin_cr` and `mathri_acos_cr` with the arguments below their tables first (`tinyFirst`):
`x` below `2^-26`, `RN(π/2)` below `2^-55`. Their slow paths give the same there, but out of line, and of the
inputs spread over all exponents nearly every one is that small.
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CR.FastSpecAcos
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Formats.BinaryInterchange

/-- `e` where `|x|` is below the word `lo`, else the program `c`. -/
def tinyFirst (lo : BitVec 64) (e : Exp [.f64] .f64) (c : Fn1D) : Fn1D :=
  ⟨c.name, .ite (.ult (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)) (.word lo)) e c.body⟩

/-- `asin x` below `2^-26`, rounded to nearest. -/
def asinTinyRN : Exp [.f64] .f64 :=
  .note (.rem "asin x rounds to x below 2^-26.") (.flag .underflow (.var .zero) (.var .zero))

/-- `acos x` below `2^-55`, rounded to nearest. -/
def acosTinyRN : Exp [.f64] .f64 := .note (.rem "acos x rounds to pi/2 below 2^-55.") (.f64 wPI2h)

theorem tinyFirst_run (lo : BitVec 64) (e : Exp [.f64] .f64) (c : Fn1D) (x : Binary64) :
    (tinyFirst lo e c).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat then
        e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) else c.run x := by
  unfold tinyFirst Fn1D.run
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, sp64_absW]

private theorem tiny_dom {x : Binary64} {c : ℕ} (hc : c ≤ wOne64)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : Fin64 x ∧ |val x| ≤ 1 := sp64_dom (by omega)

theorem asinTiny_spec {c : Fn1D} (hs : AsinSpec64CR c.run) :
    AsinSpec64CR (tinyFirst 0x3e50000000000000#64 asinTinyRN c).run := by
  obtain ⟨s1, s2, s3⟩ := hs
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> rw [tinyFirst_run] <;> split_ifs with h
  · change Fin64 x ∧ val x = _
    refine ⟨hx, ?_⟩
    have hs := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h
    rw [sp64_wa_as, max_eq_left (by norm_num)] at hs
    by_cases h0 : val x = 0
    · rw [h0, Real.arcsin_zero, roundAt_of_onGrid onGrid_zero]
    · exact (fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small hs)).symm
  · exact s1 x hx hx1
  · exact absurd (tiny_dom (by decide) h) hx
  · exact s2 x hx
  · rfl
  · exact s3 x hx h0

theorem acosTiny_spec {c : Fn1D} (hs : AcosSpec64CR c.run) :
    AcosSpec64CR (tinyFirst 0x3c80000000000000#64 acosTinyRN c).run := by
  obtain ⟨s1, s2⟩ := hs
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩ <;> rw [tinyFirst_run] <;> split_ifs with h
  · have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h
    rw [sp64_wa_ac, max_self] at this
    exact ⟨sp64_PI2h.1, (fk_acos_tiny this).symm⟩
  · exact s1 x hx hx1
  · exact absurd (tiny_dom (by decide) h) hx
  · exact s2 x hx

end Mathri.Atan
