/-
The correctly rounded binary64 `asinpi` with FMA with its tiny inputs inline: `mathri_asinpi_cr` is the first
stage of `Mathri.Atan.F64.CR.RowGen` on rows over `π` from `2^-32` up, and below the two blocks of
`Mathri.Atanpi.F64.CR.AsinTinyFn`, scalar and SPMD. The program of `Mathri.Atanpi.F64.CR.AsinGen` (axiom
`Mathri.TMD.asinpi_tmd`), a cold call, is left with the inputs that the tests reject, those of
`2^-1021 ≤ |x| < 2^-1010`, and `|x| ≥ 1`.
-/
module

public import Mathri.Atanpi.F64.CR.RowGen
public import Mathri.Atanpi.F64.CR.AsinTinyFn
import Mathri.Atanpi.F64.CR.AsinTinySpec
import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.FnEval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.IR.Rename

@[expose] public section

namespace Mathri.Atanpi.F64.CR.AsinQuick

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem bits_inj (a b : Binary64) (h : bits64 a = bits64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [sp64_bits, sp64_bits] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, this]

/-- The block below `2^-1021` returns its result, or `b` does. -/
private theorem sub_eval {Γ : List Ty} (x : Var Γ .f64) (b : Exp Γ .f64) (ρ : Env Γ) :
    (asinpiSubIR x b).evalP a64XPool ρ = b.evalP a64XPool ρ ∨
      (ExecFloat.Binary.toNatBits (ρ.get x) % 2 ^ 63 < 2 ^ 53 ∧
        subY 0x3fd45f306dc9c882 (ρ.get x) = subY 0x3fd45f306dc9c883 (ρ.get x)) ∧
        (asinpiSubIR x b).evalP a64XPool ρ = subR (ρ.get x) := by
  unfold asinpiSubIR
  by_cases h : (absW (ρ.get x)).toNat < (0x0020000000000000#64).toNat
  · have h' : ExecFloat.Binary.toNatBits (ρ.get x) % 2 ^ 63 < 2 ^ 53 := by rw [← sp64_absW]; exact h
    by_cases e : bits64 (subY 0x3fd45f306dc9c882 (ρ.get x)) = bits64 (subY 0x3fd45f306dc9c883 (ρ.get x))
    · refine .inr ⟨⟨h', bits_inj _ _ e⟩, ?_⟩
      refine (a64ite_T _ ?_).trans ((a64ite_T _ ?_).trans ?_)
      · exact decide_eq_true h
      · exact decide_eq_true e
      · rfl
    · refine .inl ?_
      refine (a64ite_T _ ?_).trans ((a64ite_F _ ?_).trans ?_)
      · exact decide_eq_true h
      · exact decide_eq_false e
      · exact b.rename_evalP a64XPool _ ρ _ fun _ => rfl
  · refine .inl (a64ite_F _ ?_)
    exact decide_eq_false h

/-- The two blocks return their result, or `b` does. -/
private theorem tiny_eval {Γ : List Ty} (x : Var Γ .f64) (b : Exp Γ .f64) (ρ : Env Γ) :
    (asinpiTinyIR x b).evalP a64XPool ρ = b.evalP a64XPool ρ ∨
      (LinTakes asinpiTinyQ (ρ.get x) ∧ (asinpiTinyIR x b).evalP a64XPool ρ = linY asinpiTinyQ (ρ.get x)) ∨
      (ExecFloat.Binary.toNatBits (ρ.get x) % 2 ^ 63 < 2 ^ 53 ∧
        subY 0x3fd45f306dc9c882 (ρ.get x) = subY 0x3fd45f306dc9c883 (ρ.get x)) ∧
        (asinpiTinyIR x b).evalP a64XPool ρ = subR (ρ.get x) := by
  unfold asinpiTinyIR
  rw [a64note_eval]
  by_cases h : LinTiny asinpiTinyQ (ρ.get x)
  · have hc : (linTinyE asinpiTinyQ x).evalP a64XPool ρ = true := by
      rw [linTinyE_eval asinpiTinyQ_ok]; exact decide_eq_true h
    have eu : linU asinpiTinyQ (ρ.get x) = ρ.get x := by rw [linU, ite_eq_left h]
    have eh : linH asinpiTinyQ (ρ.get x) = d64 asinpiTinyQ.ch := by
      rw [linH, ite_eq_right (not_linFar rfl _)]
    have ey : linY asinpiTinyQ (ρ.get x) = ExecFloat.Binary.fma (d64 asinpiTinyQ.ch) (ρ.get x)
      (ρ.get x * d64 asinpiTinyQ.lo) := by rw [linY, eu, eh]
    have ez : linZ asinpiTinyQ (ρ.get x) = ExecFloat.Binary.fma (d64 asinpiTinyQ.ch) (ρ.get x)
      (ρ.get x * d64 asinpiTinyQ.hi) := by rw [linZ, eu, eh]
    by_cases e : bits64 (linY asinpiTinyQ (ρ.get x)) = bits64 (linZ asinpiTinyQ (ρ.get x))
    · refine .inr (.inl ⟨⟨.inl h, bits_inj _ _ e⟩, ?_⟩)
      rw [ey, ez] at e
      rw [ey]
      refine (a64ite_T _ ?_).trans ((a64ite_T _ ?_).trans ?_)
      · exact hc
      · exact decide_eq_true e
      · rfl
    · refine .inl ?_
      rw [ey, ez] at e
      refine (a64ite_T _ ?_).trans ((a64ite_F _ ?_).trans ?_)
      · exact hc
      · exact decide_eq_false e
      exact b.rename_evalP a64XPool _ ρ _ fun _ => rfl
  · have hc : (linTinyE asinpiTinyQ x).evalP a64XPool ρ = false := by
      rw [linTinyE_eval asinpiTinyQ_ok]; exact decide_eq_false h
    rcases sub_eval x b ρ with e | ⟨t, e⟩
    · refine .inl ((a64ite_F _ ?_).trans e)
      exact hc
    · refine .inr (.inr ⟨t, (a64ite_F _ ?_).trans e⟩)
      exact hc

/-- The first stage's result for `x`. -/
private def row (x : Binary64) : Binary64 :=
  a64Sgn (ztY (asinRkK RowGen.W (d64 (absW x).toNat)).1 (asinRkK RowGen.W (d64 (absW x).toNat)).2) x

/-- The first stage's test. -/
private def rowT (x : Binary64) : Prop :=
  bits64 (ztT (asinRkK RowGen.W (d64 (absW x).toNat)).1 (asinRkK RowGen.W (d64 (absW x).toNat)).2
      (if rkLo (d64 (absW x).toNat) = true then d64 wCrA else d64 wCrB)) =
    bits64 (ztY (asinRkK RowGen.W (d64 (absW x).toNat)).1 (asinRkK RowGen.W (d64 (absW x).toNat)).2)

/-- **What the program returns**: the result of one of its three tests, or that of `rest`. -/
private theorem run_cases (rest : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run x = rest.evalP a64XPool (.cons x .nil) ∨
      (((absW x - 0x3df0000000000000#64).toNat < 0x0200000000000000 ∧ rowT x) ∧
        (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run x = row x) ∨
      (LinTakes asinpiTinyQ x ∧
        (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run x = linY asinpiTinyQ x) ∨
      (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53 ∧
        subY 0x3fd45f306dc9c882 x = subY 0x3fd45f306dc9c883 x) ∧
        (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run x = subR x := by
  change (asinpiQuickIR RowGen.W rest).evalP a64XPool (.cons x .nil) = _ ∨
    (_ ∧ (asinpiQuickIR RowGen.W rest).evalP a64XPool (.cons x .nil) = _) ∨
    (_ ∧ (asinpiQuickIR RowGen.W rest).evalP a64XPool (.cons x .nil) = _) ∨
    (_ ∧ (asinpiQuickIR RowGen.W rest).evalP a64XPool (.cons x .nil) = _)
  unfold asinpiQuickIR
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h : (absW x - 0x3df0000000000000#64).toNat < 0x0200000000000000
  · have hk := asinRkIRK_eval (Γ := [.u64, .u64, .f64]) RowGen.W (d64 (absW x).toNat)
      (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))
    by_cases h2 : rowT x
    · refine .inr (.inl ⟨⟨h, h2⟩, ?_⟩)
      refine (a64ite_T _ ?_).trans ?_
      · exact decide_eq_true h
      refine (congrArg (fun k => Exp.evalP a64XPool _ (Env.pushT k _)) hk).trans ((a64ite_T _ ?_).trans ?_)
      · exact decide_eq_true h2
      · rfl
    · refine .inl ?_
      refine (a64ite_T _ ?_).trans ?_
      · exact decide_eq_true h
      refine (congrArg (fun k => Exp.evalP a64XPool _ (Env.pushT k _)) hk).trans ((a64ite_F _ ?_).trans ?_)
      · exact decide_eq_false h2
      · rfl
  · rcases tiny_eval (Γ := [.u64, .u64, .f64]) (.succ (.succ .zero)) (.call (ps := [.f64]) (params := ["x"]) "asinpi_rest" .cold rest
      (.tcons (v# 2) .tnil)) (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) with e | ⟨t, e⟩ | ⟨t, e⟩
    · refine .inl ((a64ite_F _ ?_).trans e)
      exact decide_eq_false h
    · refine .inr (.inr (.inl ⟨t, (a64ite_F _ ?_).trans e⟩))
      exact decide_eq_false h
    · refine .inr (.inr (.inr ⟨t, (a64ite_F _ ?_).trans e⟩))
      exact decide_eq_false h

/-- What the first stage returns where its test passes. -/
private theorem row_spec {x : Binary64} (h : (absW x - 0x3df0000000000000#64).toNat < 0x0200000000000000)
    (ht : rowT x) : Fin64 x ∧ val x ≠ 0 ∧ |val x| < 1 ∧
      Fin64 (row x) ∧ val (row x) = Model.roundAt fmt (asinpiR (val x)) := by
  have hb : (absW x).toNat < 2 ^ 63 := by rw [sp64_absW]; omega
  rw [BitVec.toNat_sub, show (0x3df0000000000000#64).toNat = 0x3df0000000000000 from rfl] at h
  have hw : 0x3df0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by rw [← sp64_absW]; omega
  have hxw := toNatBits_lt64 x
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
  have h0 : 1 / 2 ^ 40 ≤ |val x| := by
    rw [hxa]
    refine le_trans ?_ (sp64_le (a := 0x3df0000000000000) (by norm_num) hw.1)
    unfold wordAbs; norm_num
  have h1 : |val x| < 1 := by rw [hxa, ← sp64_wa_one]; exact sp64_lt hn hw.2
  have r := asinRk_arm RowGen.inst hx hn h0 h1 ht
  rw [show 1 / Real.pi * Real.arcsin (val x) = asinpiR (val x) by unfold asinpiR; ring] at r
  exact ⟨hx, fun e => by rw [e, abs_zero] at h0; norm_num at h0, h1, r⟩

private theorem spec {name : String} {rest : Exp [.f64] .f64}
    (h : AsinpiSpec64CR fun x => rest.evalP a64XPool (.cons x .nil)) :
    AsinpiSpec64CR (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run := by
  have key := run_cases rest name
  generalize (⟨name, asinpiQuickIR RowGen.W rest⟩ : Fn1D).run = f at *
  -- off the open domain the program returns `rest`'s result
  have nt : ∀ x, ¬ (Fin64 x ∧ |val x| < 1) → f x = rest.evalP a64XPool (.cons x .nil) := by
    intro x hx
    rcases key x with e | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · exact e
    · have := row_spec c.1 c.2; exact absurd ⟨this.1, this.2.2.1⟩ hx
    · have := asinpiTiny_lin c; exact absurd ⟨this.1, this.2.2.1⟩ hx
    · have hxw := toNatBits_lt64 x
      have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have := (word_cmp fx (c := wOne64) (by unfold wOne64; norm_num)).1 (by unfold wOne64; omega)
      rw [sp64_wa_one] at this
      exact absurd ⟨fx, this⟩ hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have p1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have m1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  refine ⟨fun x hx hl => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · rcases key x with e | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · rw [e]; exact h1 x hx hl
    · rw [e]; exact (row_spec c.1 c.2).2.2.2
    · rw [e]; exact (asinpiTiny_lin c).2.2.2
    · rw [e]; exact (asinpiTiny_sub c.1 c.2).1
  · rw [nt x fun c => hx ⟨c.1, c.2.le⟩]; exact h2 x hx
  · rcases key x with e | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, e⟩
    · rw [e]; exact h3 x hx h0
    · exact absurd h0 (row_spec c.1 c.2).2.1
    · exact absurd h0 (asinpiTiny_lin c).2.1
    · rw [e]; exact (asinpiTiny_sub c.1 c.2).2 h0
  · rw [nt _ fun c => by have := c.2; rw [p1.2] at this; norm_num at this]; exact h4
  · rw [nt _ fun c => by have := c.2; rw [m1.2] at this; norm_num at this]; exact h5

/-- `mathri_asinpi_cr` with FMA. -/
def asinpi_cr : CertifiedAsinpiCR where
  fn := ⟨"mathri_asinpi_cr", asinpiQuickIR RowGen.W AsinGen.cr.fn.body⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AsinQuick.asinpi_cr"
  sound := by exact spec AsinGen.cr.sound

end Mathri.Atanpi.F64.CR.AsinQuick
