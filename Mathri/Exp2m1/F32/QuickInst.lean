/-
The scalar programs of `exp2m1f` with FMA for inputs of every magnitude, in every rounding mode with no guard: the
table kernel of `mathri_exp2m1f_cr` (`Mathri.Exp2m1.F32.CR.GenTab`), and for a tiny or a large `x` the block `Mathri.Expm1.linQuick`
in front of the slow path. `cr` is correctly rounded in each mode; `p0` has the family's `+∞` past the overflow.
-/
module

public import Mathri.Exp2m1.F32.CR.GenTab
public import Mathri.Exp2m1.F32.P0.DirSpec
public import Mathri.Exp2m1.F32.P0.GenTab
public import Mathri.Exp2m1.F32.P14.Gen
public import Mathri.Expm1.F32.QuickLin
public import Mathri.Exp2m1.F32.CR.Spec
import Mathri.Exp2m1.F32.P0.AnySpec
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Exp2m1.F32.QuickInst

open Mathri.IR Mathri.F64 Mathri.Expm1 Mathri.Exp2m1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `L` is 6 units of its last place below the binary64 value nearest to `log 2`. -/
def W : LinW := ⟨0x3fe62e42fefa39e9, 0x3fcebfbdff82c58f, Mathri.Exp2m1.wBig, Mathri.Exp2m1.wNeg, 0x43200000⟩

private theorem log_b : (Mathri.Real.ln2Lo : ℚ) ≤ Real.log 2 ∧ Real.log 2 ≤ (Mathri.Real.ln2Hi : ℚ) := Mathri.Real.ln2_mem

private theorem wB : F32.wordAbs32 W.B = 160 := by unfold W F32.wordAbs32; norm_num

theorem ok : LinOK W (fun X => (2 : ℝ) ^ X - 1) (Real.log 2) (6243314768165353 / 9007199254740992) (8655072057804175 / 36028797018963968) where
  eF X := by rw [Real.rpow_def_of_pos (by norm_num)]
  dL := by decide +kernel
  dC := by decide +kernel
  hc1 := by
    refine le_trans ?_ log_b.1
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  hc2 := by
    refine log_b.2.trans ?_
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  hL1 := by
    have h := mul_le_mul_of_nonneg_right log_b.2 (show (0 : ℝ) ≤ 1 - 8 / 2 ^ 52 by norm_num)
    refine h.trans ?_
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  hL2 := by
    have h := mul_le_mul_of_nonneg_right log_b.1 (show (0 : ℝ) ≤ 1 - 35 / 10 / 2 ^ 52 by norm_num)
    refine le_trans ?_ h
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  hC := by
    have l0 : (0 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by unfold Mathri.Real.ln2Lo; push_cast; norm_num
    have s1 := pow_le_pow_left₀ l0 log_b.1 2
    have s2 := pow_le_pow_left₀ (l0.trans log_b.1) log_b.2 2
    have n1 : (8655072057804175 / 36028797018963968 : ℝ) ≤ ((Mathri.Real.ln2Lo : ℚ) : ℝ) ^ 2 / 2 + 1 / 2 ^ 40 := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    have n2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) ^ 2 / 2 ≤ 8655072057804175 / 36028797018963968 + 1 / 2 ^ 40 := by
      unfold Mathri.Real.ln2Hi; push_cast; norm_num
    rw [abs_le]; push_cast
    constructor <;> linarith only [s1, s2, n1, n2]
  hB := by decide
  pos m X h := by
    rw [wB] at h
    refine Mathri.Exp2m1.big_isRound m ?_
    have h1 : (2 : ℝ) ^ (128 : ℝ) ≤ (2 : ℝ) ^ X := Mathri.Real.two_rpow_le (by linarith only [h])
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    linarith only [h1]
  neg m X h := by
    rw [wB] at h
    show F32.IsRound m ((2 : ℝ) ^ X - 1) _
    have h0 := Mathri.Real.two_rpow_pos X
    have h1 : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ (((-26 : ℤ)) : ℝ) := Mathri.Real.two_rpow_le (by push_cast; linarith only [h])
    rw [Mathri.Real.two_rpow_int] at h1
    norm_num at h1
    exact Mathri.Exp2m1.neg_isRound m (by linarith only [h0]) (by norm_num; linarith only [h1])
  zero m := by
    constructor <;> cases m <;> float_decide [linV, W, rndM, mul64M, extM, f64w]

/-- The blocks. -/
def qCR : Quick [.f32] .f32 := linQuick W false CR.Gen.fn "exp2m1f_cr_slow"
def qP : Quick [.f32] .f32 :=
  linQuick W true (Mathri.Exp2.e2FnGM CR.Gen.fn "mathri_exp2m1f_p0_cold") "exp2m1f_p0_cold"

/-- What the block gives, correctly rounded. -/
private theorem atCR (m : Mode) {x : Binary32}
    (hc : qCR.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    let y := qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    F32.Fin32 x ∧ (y = CR.Gen.fn.runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) y) := by
  obtain ⟨hx, h⟩ := linQuick_at m ok false _ _ hc
  refine ⟨hx, ?_⟩
  rcases h with h | h | ⟨h0, h, -⟩ | ⟨h1, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h0, h⟩)
  · exact absurd h1 Bool.false_ne_true

/-- What the block of `p0` gives. -/
private theorem atP (m : Mode) {x : Binary32}
    (hc : qP.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    let y := qP.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    F32.Fin32 x ∧ (y = (Mathri.Exp2.e2FnGM CR.Gen.fn "mathri_exp2m1f_p0_cold").runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) y ∧ F32.val x < 1 / 2 ^ 26 ∨ 160 ≤ F32.val x ∧ y = F32.inf32) := by
  obtain ⟨hx, h⟩ := linQuick_at m ok true _ _ hc
  refine ⟨hx, ?_⟩
  rcases h with h | h | ⟨h0, h, hl⟩ | ⟨-, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h0, h, hl rfl⟩))
  · exact .inr (.inr (.inr ⟨wB ▸ h1, h2⟩))

/-- Below `2^-26` the result is small and the promise's range is not left. -/
private theorem small {x : Binary32} (h : F32.val x < 1 / 2 ^ 26) :
    F32.val x < 128 ∧ |(2 : ℝ) ^ F32.val x - 1| ≤ 2 := by
  refine ⟨h.trans (by norm_num), ?_⟩
  have h0 := Mathri.Real.two_rpow_pos (F32.val x)
  have h1 : (2 : ℝ) ^ F32.val x ≤ (2 : ℝ) ^ (((1 : ℤ)) : ℝ) :=
    Mathri.Real.two_rpow_le (by push_cast; exact h.le.trans (by norm_num))
  rw [Mathri.Real.two_rpow_int, zpow_one] at h1
  rw [abs_le]; constructor <;> linarith only [h0, h1]

private theorem large {x : Binary32} (h : 160 ≤ F32.val x) : 128 ≤ F32.val x := le_trans (by norm_num) h

private theorem slow_zero (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    CR.Gen.fn.runM m x = x := by
  have h := CR.Gen.spec m
  rcases zero_cases hx h0 with e | e
  · rw [e]; exact h.2.2.2.2.1
  · rw [e]; exact h.2.2.2.2.2

theorem cr_spec (m : Mode) : Exp2m1Spec32RM m ((CR.GenTab.fn.quick qCR).runM m) := by
  have h := CR.GenTab.spec m
  have hs := CR.Gen.spec m
  have key : ∀ x : Binary32, (CR.GenTab.fn.quick qCR).runM m x = CR.GenTab.fn.runM m x ∨
      F32.Fin32 x ∧ (F32.val x = 0 ∧ (CR.GenTab.fn.quick qCR).runM m x = x ∨
        F32.val x ≠ 0 ∧ F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) ((CR.GenTab.fn.quick qCR).runM m x)) := by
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
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rcases key x with e | ⟨-, ⟨h1, -⟩ | ⟨-, h1⟩⟩
    · rw [e]; exact h.1 x hx h0
    · exact absurd h1 h0
    · exact h1
  · exact (key x).elim (fun e => e ▸ h.2.1 x hx) fun h => absurd h.1 (F32.nan_not_fin hx)
  · exact (key F32.inf32).elim (·.trans h.2.2.1) fun h => absurd h.1 (by decide)
  · exact (key F32.ninf32).elim (·.trans h.2.2.2.1) fun h => absurd h.1 (by decide)
  · rcases key F32.zero32 with e | ⟨-, ⟨-, e⟩ | ⟨h1, -⟩⟩
    · rw [e]; exact h.2.2.2.2.1
    · exact e
    · exact absurd zero_val.2 h1
  · rcases key nzero32 with e | ⟨-, ⟨-, e⟩ | ⟨h1, -⟩⟩
    · rw [e]; exact h.2.2.2.2.2
    · exact e
    · exact absurd nzero_val.2 h1

/-- `mathri_exp2m1f_cr`. -/
def cr : CertifiedExp2m1fCR where
  fn := CR.GenTab.fn.quick qCR
  theorem_ := "Mathri.Exp2m1.F32.QuickInst.cr"
  sound := (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ exp2m1Spec32CR_of_RM (cr_spec .nearest)

/-- What the block of `p0` gives in front of a program with an accuracy `p`. -/
theorem qP_cases (m : Mode) {g f : Fn1} {p : ℤ} (hp : 0 ≤ p) (hg : Exp2m1Spec32 (g.runM m) p) (hf : g.QuickOr f qP) :
    Exp2m1Spec32 (f.runM m) p := by
  refine exp2m1Spec32_of_cases hg fun x => ?_
  refine (hf m x).imp id ?_
  rintro ⟨hc, e⟩
  rw [e]
  obtain ⟨hx, h⟩ := atP m hc
  refine ⟨hx, ?_⟩
  have up : ∀ e : ℝ, 0 ≤ e → e ≤ 2 ^ p * e := fun e he =>
    le_mul_of_one_le_left he (one_le_zpow₀ one_le_two hp)
  have u0 : 0 ≤ F32.ulp ((2 : ℝ) ^ F32.val x - 1) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge _)
  rcases h with h | h | ⟨h0, h, hl⟩ | ⟨h1, h2⟩
  · have hs := e2m1FnGM_spec CR.Gen.spec "mathri_exp2m1f_p0_cold" m
    rw [h]
    by_cases ht : F32.val x < 128
    · by_cases h0 : F32.val x = 0
      · refine .inl ⟨h0, ?_⟩
        rw [Mathri.Exp2.e2FnGM_zero (slow_zero m hx h0) h0]
      · obtain ⟨a, b⟩ := hs.1 x hx ht
        rw [zpow_zero, one_mul] at b
        exact .inr (.inl ⟨h0, ht, a, b.trans (up _ u0)⟩)
    · exact .inr (.inr ⟨not_lt.1 ht, hs.2.1 x hx (not_lt.1 ht)⟩)
  · exact .inl h
  · obtain ⟨ht, hb⟩ := small hl
    obtain ⟨a, b⟩ := Mathri.Exp2.isRound_err_ulp_abs h
      (hb.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num))
    exact .inr (.inl ⟨h0, ht, a, b.trans (up _ u0)⟩)
  · exact .inr (.inr ⟨large h1, h2⟩)

/-- The scalar `p0`: correctly rounded inside the family's ends. -/
def p0Fn : Fn1 := P0.GenTab.dirFn.quick qP "mathri_exp2m1f_p0_any"

theorem p0_any (m : Mode) : Exp2m1Spec32 (p0Fn.runM m) 0 := qP_cases m le_rfl (P0.GenTab.dir_any m) (Fn1.quick_or _ _ _)

def p0 : CertifiedExp2m1f where
  fn := p0Fn
  p := 0
  theorem_ := "Mathri.Exp2m1.F32.QuickInst.p0"
  sound := (funext p0Fn.runM_nearest : p0Fn.runM .nearest = p0Fn.run) ▸ p0_any .nearest

/-- The scalar `p0` in round-to-nearest: the program of the SPMD versions, its fast path only from the
block's bound up; no axiom. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p0rn : CertifiedExp2m1f where
  fn := P0.GenTab.certified.fn.quickAt (F32.rangeE wLinS 0x42fc0000) qP "mathri_exp2m1f_p0_scalar"
  p := 0
  theorem_ := "Mathri.Exp2m1.F32.QuickInst.p0rn"
  sound := by
    have h := qP_cases .nearest (g := P0.GenTab.certified.fn) (p := 0) le_rfl
      ((funext P0.GenTab.certified.fn.runM_nearest : P0.GenTab.certified.fn.runM .nearest = P0.GenTab.certified.fn.run) ▸
        P0.GenTab.certified.sound)
      (quickAt_or_from (L := 0x03800000) (H := 0x42fc0000) P0.GenTab.certified.fn "mathri_exp2m1f_p0_scalar" (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

/-- The scalar `p14`: the program of the SPMD versions, in round-to-nearest, its fast path only from the block's
bound up. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p14 : CertifiedExp2m1f where
  fn := P14.Gen.p14.fn.quickAt (F32.rangeE wLinS 0x42ae0000) qP "mathri_exp2m1f_p14_scalar"
  p := 14
  theorem_ := "Mathri.Exp2m1.F32.QuickInst.p14"
  sound := by
    have h := qP_cases .nearest (g := P14.Gen.p14.fn) (p := 14) (by norm_num)
      ((funext P14.Gen.p14.fn.runM_nearest : P14.Gen.p14.fn.runM .nearest = P14.Gen.p14.fn.run) ▸ P14.Gen.p14.sound)
      (quickAt_or_pos (H := 0x42ae0000) P14.Gen.p14.fn "mathri_exp2m1f_p14_scalar" (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

end Mathri.Exp2m1.F32.QuickInst
