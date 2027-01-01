/-
The scalar programs of `expm1f` with FMA for inputs of every magnitude, in every rounding mode with no guard: the
table kernel of `mathri_expm1f_cr` (`Mathri.Expm1.F32.CR.GenTab`), and for a tiny or a large `x` selects that choose the operands
of one rounded operation, or the result itself,
in front of the slow path. `cr` is correctly rounded in each mode; `p0` has the family's `+∞` past the overflow.
-/
module

public import Mathri.Expm1.F32.CR.GenTab
public import Mathri.Expm1.F32.P0.DirSpec
public import Mathri.Expm1.F32.P0.GenTab
public import Mathri.Expm1.F32.P14.Gen
public import Mathri.Expm1.F32.QuickLin
public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.Expm1.F32.P0.AnySpec
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.Real.Exp2
import Mathri.Expm1.F32.CR.Parts
import Mathri.Expm1.F32.CR.Spec
import Mathri.Expm1.F32.Bounds
import Mathri.Expm1.F32.Word
import Mathri.Sinh.F32.CR.CellPoly.Spec

@[expose] public section

namespace Mathri.Expm1.F32.QuickInst

open Mathri.IR Mathri.F64 Mathri.Expm1 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The bounds of the block: `2^-25` and `96`. -/
def wS : ℕ := 0x33000000
def wB : ℕ := 0x42c00000

/-- `rnd` of `x·(1 ± 2^-28)`, `2^200` or `-(1 - 2^-27)`. -/
def valCR : Exp [.f32] .f32 :=
  .note (.rem "Trivial results: next to x for a tiny x, and constants for a large one. Selects tell") <|
  .note (.rem "them apart.") <|
  .rnd (.mul64 (.ite (F32.smallE wS) (.ext (v# 0)) (.f64 wOne64))
    (.ite (F32.smallE wS) (.ite F32.posE (.f64 wHUp) (.f64 wHDn)) (.ite F32.posE (.f64 wHBig) (.f64 wHNSat))))

/-- `x`, `+∞` or `-1`; an operation on a select raises the overflow. -/
def valP : Exp [.f32] .f32 :=
  .note (.rem "Trivial results: x for a tiny x, +inf or -1 for a large one. Selects tell them apart.") <|
  .flag .overflow (.ite (.ult (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 wB))) (.word (BitVec.ofNat 32 (2 ^ 31 - wB))))
      (.f32 0x7f000000) (.f32 0x3f800000)) <|
    .ite (F32.smallE wS) (v# 0) (.ite F32.posE (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0xbf800000#32)))

private theorem one_big (m : Mode) : mul64M m (f64w wOne64) (f64w wHBig) = f64w wHBig := by
  cases m <;> float_decide [mul64M, f64w, wHBig, wOne64]
private theorem one_nsat (m : Mode) : mul64M m (f64w wOne64) (f64w wHNSat) = f64w wHNSat := by
  cases m <;> float_decide [mul64M, f64w, wHNSat, wOne64]

def qCR : Quick [.f32] .f32 := ⟨F32.quickCond wS wB, valCR⟩
def qP : Quick [.f32] .f32 := ⟨F32.quickCond wS wB, valP⟩

private theorem vS : F32.wordAbs32 wS = 1 / 2 ^ 25 := by unfold wS F32.wordAbs32; norm_num
private theorem vB : F32.wordAbs32 wB = 96 := by unfold wB F32.wordAbs32; norm_num

/-- What the test says: tiny, large, or very negative. -/
private theorem at_cond (m : Mode) {x : Binary32}
    (hc : (F32.quickCond wS wB).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    F32.Fin32 x ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 < wS ∧ |F32.val x| < 1 / 2 ^ 25 ∨
        ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < wS ∧ (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ 96 ≤ F32.val x ∨
          ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ F32.val x ≤ -96)) := by
  obtain ⟨hx, h⟩ := F32.quickCond_spec (S := wS) (B := wB) (by decide) (by decide) (by decide) hc
  refine ⟨hx, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, vS ▸ h2⟩
  · rw [vB] at h2
    have hn : wS < wB := by decide
    refine .inr ⟨by omega, ?_⟩
    obtain ⟨p1, p2, -, -⟩ := F32.val_word_sign x hx
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (p1 hp)] at h2; exact .inl ⟨hp, h2⟩
    · rw [abs_of_nonpos (p2 (not_lt.1 hp))] at h2; exact .inr ⟨hp, by linarith only [h2]⟩

/-- What the block gives, correctly rounded. -/
private theorem atCR (m : Mode) {x : Binary32}
    (hc : qCR.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    let y := qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    F32.Fin32 x ∧ (y = CR.GenFma.fn.runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m (Real.exp (F32.val x) - 1) y) := by
  obtain ⟨hx, h⟩ := at_cond m hc
  refine ⟨hx, .inr ?_⟩
  have hsm := F32.smallE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x (S := wS) (by decide)
  have hpos := F32.posE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x
  by_cases h0 : F32.val x = 0
  · refine .inl ⟨h0, ?_⟩
    rcases zero_cases hx h0 with rfl | rfl <;> cases m <;>
      float_decide [qCR, valCR, wOne64, Exp.evalM, Env.get, F32.smallE, F32.posE, F32.axE, wS, rndM, mul64M, extM, f64w, wHUp, wHDn]
  refine .inr ⟨h0, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨hp, h2⟩ | ⟨hp, h2⟩⟩
  · have e : qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        rndM m (mul64M m (extM m x) (if (!decide (ExecFloat.Binary.toNatBits x < 2 ^ 31)) = true then f64w wHDn else f64w wHUp)) := by
      refine congrArg (rndM m) (congrArg₂ (mul64M m) (ite_eq_left (hsm.2 h1)) ((ite_eq_left (hsm.2 h1)).trans ?_))
      by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · exact (ite_eq_left (hpos.2 hp)).trans (ite_eq_right (by rw [decide_eq_true hp]; decide)).symm
      · exact (ite_eq_right (mt hpos.1 hp)).trans (ite_eq_left (by rw [decide_eq_false hp]; rfl)).symm
    rw [e]
    refine crTiny m hx h0 h2 _ ?_
    rw [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact neg_iff hx h0
  · have e : qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = rndM m (f64w wHBig) :=
      congrArg (rndM m) ((congrArg₂ (mul64M m) (ite_eq_right (mt hsm.1 h1))
        ((ite_eq_right (mt hsm.1 h1)).trans (ite_eq_left (hpos.2 hp)))).trans (one_big m))
    rw [e]
    exact hcpBig_pos m (expm1_ge_top (le_trans (by norm_num) h2))
  · have e : qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = rndM m (f64w wHNSat) :=
      congrArg (rndM m) ((congrArg₂ (mul64M m) (ite_eq_right (mt hsm.1 h1))
        ((ite_eq_right (mt hsm.1 h1)).trans (ite_eq_right (mt hpos.1 hp)))).trans (one_nsat m))
    rw [e]
    exact crBigNeg m (h2.trans (by norm_num))

private theorem slow_zero (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    CR.GenFma.fn.runM m x = x := (CR.GenFma.spec m).2.2.2.2 x hx h0

theorem cr_spec (m : Mode) : Expm1Spec32RM m ((CR.GenTab.fn.quick qCR).runM m) := by
  have h := CR.GenTab.spec m
  have hs := CR.GenFma.spec m
  have key : ∀ x : Binary32, (CR.GenTab.fn.quick qCR).runM m x = CR.GenTab.fn.runM m x ∨
      F32.Fin32 x ∧ (F32.val x = 0 ∧ (CR.GenTab.fn.quick qCR).runM m x = x ∨
        F32.val x ≠ 0 ∧ F32.IsRound m (Real.exp (F32.val x) - 1) ((CR.GenTab.fn.quick qCR).runM m x)) := by
    intro x
    refine (Fn1.quick_or _ qCR _ m x).imp id ?_
    rintro ⟨hc, e⟩
    rw [e]
    obtain ⟨hx, h⟩ := atCR m hc
    refine ⟨hx, ?_⟩
    rcases h with h | h | h
    · rw [h]
      by_cases h0 : F32.val x = 0
      · exact .inl ⟨h0, slow_zero m hx h0⟩
      · exact .inr ⟨h0, hs.1 x hx h0⟩
    · exact .inl h
    · exact .inr h
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases key x with e | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
    · rw [e]; exact h.1 x hx h0
    · exact absurd h1 h0
    · exact h1
  · exact (key x).elim (fun e => e ▸ h.2.1 x hx) fun h => absurd h.1 (F32.nan_not_fin hx)
  · exact (key F32.inf32).elim (·.trans h.2.2.1) fun h => absurd h.1 (by decide)
  · exact (key F32.ninf32).elim (·.trans h.2.2.2.1) fun h => absurd h.1 (by decide)
  · exact (key x).elim (·.trans (h.2.2.2.2 x hx h0)) fun h => h.2.elim (·.2) fun h => absurd h0 h.1

/-- `mathri_expm1f_cr`. -/
def cr : CertifiedExpm1fCR where
  fn := CR.GenTab.fn.quick qCR
  theorem_ := "Mathri.Expm1.F32.QuickInst.cr"
  sound := (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ expm1Spec32CR_of_RM (cr_spec .nearest)

/-- `x` is within an ulp of `e^x - 1` for a tiny `x`. -/
private theorem tiny_close {X : ℝ} (h : |X| < 1 / 2 ^ 25) :
    |X - (Real.exp X - 1)| ≤ F32.ulp (Real.exp X - 1) := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := X) (h.le.trans (by norm_num))
  have hs : X ^ 2 ≤ 1 / 2 ^ 25 * |X| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  have h2 := F32.ulp_ge (Real.exp X - 1)
  have h3 := abs_add_le (X - (Real.exp X - 1)) (Real.exp X - 1)
  rw [sub_add_cancel] at h3
  have e : |X - (Real.exp X - 1)| = |Real.exp X - 1 - X| := abs_sub_comm _ _
  rw [e] at h3 ⊢
  norm_num at h2 hs h1 ⊢
  linarith only [h1, hs, h2, h3, abs_nonneg X]

/-- What the block of `p0` gives in front of a program with an accuracy `p`. -/
theorem qP_cases (m : Mode) {g f : Fn1} {p : ℤ} (hp : 0 ≤ p) (hg : Expm1Spec32 (g.runM m) p) (hf : g.QuickOr f qP) :
    Expm1Spec32 (f.runM m) p := by
  refine expm1Spec32_of_cases hg fun x => ?_
  refine (hf m x).imp id ?_
  rintro ⟨hc, e⟩
  rw [e]
  obtain ⟨hx, h⟩ := at_cond m hc
  have hsm := F32.smallE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x (S := wS) (by decide)
  have hpos := F32.posE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  refine ⟨hx, ?_⟩
  have up : ∀ e : ℝ, 0 ≤ e → e ≤ 2 ^ p * e := fun e he =>
    le_mul_of_one_le_left he (one_le_zpow₀ one_le_two hp)
  have u0 : 0 ≤ F32.ulp (Real.exp (F32.val x) - 1) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge _)
  rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨hp, h2⟩ | ⟨hp, h2⟩⟩
  · have e : qP.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = x := ite_eq_left (hsm.2 h1)
    rw [e]
    by_cases h0 : F32.val x = 0
    · exact .inl ⟨h0, rfl⟩
    · refine .inr (.inl ⟨h0, ?_, hx, (tiny_close h2).trans (up _ u0)⟩)
      have := (abs_lt.1 h2).2
      norm_num at this l1 ⊢; linarith only [this, l1]
  · refine .inr (.inr ⟨by linarith only [h2, l2], ?_⟩)
    exact (ite_eq_right (mt hsm.1 h1)).trans (ite_eq_left (hpos.2 hp))
  · have e : qP.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = mone32 :=
      (ite_eq_right (mt hsm.1 h1)).trans (ite_eq_right (mt hpos.1 hp))
    rw [e]
    obtain ⟨mf, mv⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    replace mv : F32.val mone32 = -1 := mv.trans (by norm_num)
    refine .inr (.inl ⟨fun h0 => by rw [h0] at h2; norm_num at h2, by linarith only [h2, l1], mf, le_trans ?_ (up _ u0)⟩)
    have h3 := Real.exp_pos (F32.val x)
    have h4 : Real.exp (F32.val x) ≤ 1 / 2 ^ 26 := by
      rw [Mathri.Real.exp_eq_two_rpow]
      have : (2 : ℝ) ^ (F32.val x / Real.log 2) ≤ (2 : ℝ) ^ (((-26 : ℤ)) : ℝ) := by
        refine Mathri.Real.two_rpow_le ?_
        rw [div_le_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [h2, l2]
      rw [Mathri.Real.two_rpow_int] at this
      exact this.trans (by norm_num)
    have h5 := F32.ulp_ge (Real.exp (F32.val x) - 1)
    rw [mv, show (-1 : ℝ) - (Real.exp (F32.val x) - 1) = -Real.exp (F32.val x) by ring, abs_neg, abs_of_pos h3]
    rw [abs_of_neg (by norm_num at h4; linarith only [h4])] at h5
    norm_num at h4 h5 ⊢; linarith only [h4, h5]

/-- The scalar `p0`: correctly rounded inside the family's ends. -/
def p0Fn : Fn1 := P0.GenTab.dirFn.quick qP "mathri_expm1f_p0_any"

theorem p0_any (m : Mode) : Expm1Spec32 (p0Fn.runM m) 0 := qP_cases m le_rfl (P0.GenTab.dir_any m) (Fn1.quick_or _ _ _)

def p0 : CertifiedExpm1f where
  fn := p0Fn
  p := 0
  theorem_ := "Mathri.Expm1.F32.QuickInst.p0"
  sound := (funext p0Fn.runM_nearest : p0Fn.runM .nearest = p0Fn.run) ▸ p0_any .nearest

/-- The scalar `p0` in round-to-nearest: the program of the SPMD versions, its fast path only from the
block's bound up; no axiom. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p0rn : CertifiedExpm1f where
  fn := P0.GenTab.certified.fn.quickAt (F32.rangeE wS 0x42b00000) qP "mathri_expm1f_p0_scalar"
  p := 0
  theorem_ := "Mathri.Expm1.F32.QuickInst.p0rn"
  sound := by
    have h := qP_cases .nearest (g := P0.GenTab.certified.fn) (p := 0) le_rfl
      ((funext P0.GenTab.certified.fn.runM_nearest : P0.GenTab.certified.fn.runM .nearest = P0.GenTab.certified.fn.run) ▸
        P0.GenTab.certified.sound)
      (quickAt_or_from (L := 0x03800000) (H := 0x42b00000) P0.GenTab.certified.fn "mathri_expm1f_p0_scalar" (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

/-- The scalar `p14`: the program of the SPMD versions, in round-to-nearest, its fast path only from the block's
bound up. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p14 : CertifiedExpm1f where
  fn := P14.Gen.p14.fn.quickAt (F32.rangeE wS 0x42ae0000) qP "mathri_expm1f_p14_scalar"
  p := 14
  theorem_ := "Mathri.Expm1.F32.QuickInst.p14"
  sound := by
    have h := qP_cases .nearest (g := P14.Gen.p14.fn) (p := 14) (by norm_num)
      ((funext P14.Gen.p14.fn.runM_nearest : P14.Gen.p14.fn.runM .nearest = P14.Gen.p14.fn.run) ▸ P14.Gen.p14.sound)
      (quickAt_or_pos (H := 0x42ae0000) P14.Gen.p14.fn "mathri_expm1f_p14_scalar" (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

end Mathri.Expm1.F32.QuickInst
