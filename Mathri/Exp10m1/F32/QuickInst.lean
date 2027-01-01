/-
The scalar programs of `exp10m1f` with FMA for inputs of every magnitude, in every rounding mode with no guard: the
table kernel of `mathri_exp10m1f_cr` (`Mathri.Exp10m1.F32.CR.GenTab`), and for a tiny or a large `x` the block `Mathri.Expm1.linQuick`
in front of the slow path. `cr` is correctly rounded in each mode; `p0` has the family's `+∞` past the overflow.
-/
module

public import Mathri.Exp10m1.F32.CR.GenTab
public import Mathri.Exp10m1.F32.P0.DirSpec
public import Mathri.Exp10m1.F32.P0.GenTab
public import Mathri.Exp10m1.F32.P14.Gen
public import Mathri.Expm1.F32.QuickLin
public import Mathri.Exp2m1.F32.CR.Spec
import Mathri.Exp10m1.F32.P0.AnySpec
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10m1.F32.QuickInst

open Mathri.IR Mathri.F64 Mathri.Expm1 Mathri.Exp10m1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `L` is 6 units of its last place below the binary64 value nearest to `log 10`. -/
def W : LinW := ⟨0x40026bb1bbb55510, 0x40053524c73cea69, Mathri.Exp2m1.wBig, Mathri.Exp2m1.wNeg, 0x42380000⟩

private theorem log_b : (Mathri.Exp10.ln10Lo : ℚ) ≤ Real.log 10 ∧ Real.log 10 ≤ (Mathri.Exp10.ln10Hi : ℚ) := Mathri.Exp10.ln10_mem

private theorem wB : F32.wordAbs32 W.B = 46 := by unfold W F32.wordAbs32; norm_num

theorem ok : LinOK W (e10m1) (Real.log 10) (324060042712401 / 140737488355328) (5969406588676713 / 2251799813685248) where
  eF X := by unfold e10m1; rw [Real.rpow_def_of_pos (by norm_num)]
  dL := by decide +kernel
  dC := by decide +kernel
  hc1 := by
    refine le_trans ?_ log_b.1
    unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
  hc2 := by
    refine log_b.2.trans ?_
    unfold Mathri.Exp10.ln10Hi; push_cast; norm_num
  hL1 := by
    have h := mul_le_mul_of_nonneg_right log_b.2 (show (0 : ℝ) ≤ 1 - 8 / 2 ^ 52 by norm_num)
    refine h.trans ?_
    unfold Mathri.Exp10.ln10Hi; push_cast; norm_num
  hL2 := by
    have h := mul_le_mul_of_nonneg_right log_b.1 (show (0 : ℝ) ≤ 1 - 35 / 10 / 2 ^ 52 by norm_num)
    refine le_trans ?_ h
    unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
  hC := by
    have l0 : (0 : ℝ) ≤ (Mathri.Exp10.ln10Lo : ℚ) := by unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
    have s1 := pow_le_pow_left₀ l0 log_b.1 2
    have s2 := pow_le_pow_left₀ (l0.trans log_b.1) log_b.2 2
    have n1 : (5969406588676713 / 2251799813685248 : ℝ) ≤ ((Mathri.Exp10.ln10Lo : ℚ) : ℝ) ^ 2 / 2 + 1 / 2 ^ 40 := by
      unfold Mathri.Exp10.ln10Lo; push_cast; norm_num
    have n2 : ((Mathri.Exp10.ln10Hi : ℚ) : ℝ) ^ 2 / 2 ≤ 5969406588676713 / 2251799813685248 + 1 / 2 ^ 40 := by
      unfold Mathri.Exp10.ln10Hi; push_cast; norm_num
    rw [abs_le]; push_cast
    constructor <;> linarith only [s1, s2, n1, n2]
  hB := by decide
  pos m X h := by
    rw [wB] at h
    refine Mathri.Exp2m1.big_isRound m ?_
    unfold e10m1
    have h1 : (10 : ℝ) ^ (46 : ℝ) ≤ (10 : ℝ) ^ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [show (46 : ℝ) = ((46 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    norm_num at h1 ⊢; linarith only [h1]
  neg m X h := by
    rw [wB] at h
    unfold e10m1; 
    have h0 : (0 : ℝ) < (10 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) X
    have h1 : (10 : ℝ) ^ X ≤ (10 : ℝ) ^ (((-10 : ℤ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h])
    rw [Real.rpow_intCast] at h1
    norm_num at h1
    exact Mathri.Exp2m1.neg_isRound m (by linarith only [h0]) (by norm_num; linarith only [h1])
  zero m := by
    constructor <;> cases m <;> float_decide [linV, W, rndM, mul64M, extM, f64w]

/-- The blocks. -/
def qCR : Quick [.f32] .f32 := linQuick W false CR.Gen.fn "exp10m1f_cr_slow"
def qP : Quick [.f32] .f32 :=
  linQuick W true (Mathri.Exp2.e2FnGM CR.Gen.fn "mathri_exp10m1f_p0_cold") "exp10m1f_p0_cold"

/-- What the block gives, correctly rounded. -/
private theorem atCR (m : Mode) {x : Binary32}
    (hc : qCR.cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    let y := qCR.val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    F32.Fin32 x ∧ (y = CR.Gen.fn.runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m (e10m1 (F32.val x)) y) := by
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
    F32.Fin32 x ∧ (y = (Mathri.Exp2.e2FnGM CR.Gen.fn "mathri_exp10m1f_p0_cold").runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m (e10m1 (F32.val x)) y ∧ F32.val x < 1 / 2 ^ 26 ∨ 46 ≤ F32.val x ∧ y = F32.inf32) := by
  obtain ⟨hx, h⟩ := linQuick_at m ok true _ _ hc
  refine ⟨hx, ?_⟩
  rcases h with h | h | ⟨h0, h, hl⟩ | ⟨-, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h0, h, hl rfl⟩))
  · exact .inr (.inr (.inr ⟨wB ▸ h1, h2⟩))

/-- Below `2^-26` the result is small and the promise's range is not left. -/
private theorem small {x : Binary32} (h : F32.val x < 1 / 2 ^ 26) :
    e10m1 (F32.val x) < 2 ^ 128 ∧ |e10m1 (F32.val x)| ≤ 10 := by
  have h0 : (0 : ℝ) < (10 : ℝ) ^ F32.val x := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (10 : ℝ) ^ F32.val x ≤ (10 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (h.le.trans (by norm_num))
  rw [Real.rpow_one] at h1
  unfold e10m1
  refine ⟨by norm_num; linarith only [h1], ?_⟩
  rw [abs_le]; constructor <;> linarith only [h0, h1]

private theorem large {x : Binary32} (h : 46 ≤ F32.val x) : 2 ^ 128 ≤ e10m1 (F32.val x) := by
  unfold e10m1
  have h1 : (10 : ℝ) ^ (46 : ℝ) ≤ (10 : ℝ) ^ F32.val x := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  rw [show (46 : ℝ) = ((46 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  exact le_trans (by norm_num) (sub_le_sub_right h1 1)

private theorem slow_zero (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    CR.Gen.fn.runM m x = x := (CR.Gen.spec m).2.2.2.2 x hx h0

theorem cr_spec (m : Mode) : Exp10m1Spec32RM m ((CR.GenTab.fn.quick qCR).runM m) := by
  have h := CR.GenTab.spec m
  have hs := CR.Gen.spec m
  have key : ∀ x : Binary32, (CR.GenTab.fn.quick qCR).runM m x = CR.GenTab.fn.runM m x ∨
      F32.Fin32 x ∧ (F32.val x = 0 ∧ (CR.GenTab.fn.quick qCR).runM m x = x ∨
        F32.val x ≠ 0 ∧ F32.IsRound m (e10m1 (F32.val x)) ((CR.GenTab.fn.quick qCR).runM m x)) := by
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

/-- `mathri_exp10m1f_cr`. -/
def cr : CertifiedExp10m1fCR where
  fn := CR.GenTab.fn.quick qCR
  theorem_ := "Mathri.Exp10m1.F32.QuickInst.cr"
  sound := (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ x1Spec32CR_of_RM (cr_spec .nearest)

/-- What the block of `p0` gives in front of a program with an accuracy `p`. -/
theorem qP_cases (m : Mode) {g f : Fn1} {p : ℤ} (hp : 0 ≤ p) (hg : Exp10m1Spec32 (g.runM m) p) (hf : g.QuickOr f qP) :
    Exp10m1Spec32 (f.runM m) p := by
  refine exp10m1Spec32_of_cases hg fun x => ?_
  refine (hf m x).imp id ?_
  rintro ⟨hc, e⟩
  rw [e]
  obtain ⟨hx, h⟩ := atP m hc
  refine ⟨hx, ?_⟩
  have up : ∀ e : ℝ, 0 ≤ e → e ≤ 2 ^ p * e := fun e he =>
    le_mul_of_one_le_left he (one_le_zpow₀ one_le_two hp)
  have u0 : 0 ≤ F32.ulp (e10m1 (F32.val x)) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge _)
  rcases h with h | h | ⟨h0, h, hl⟩ | ⟨h1, h2⟩
  · have hs := x1FnGM_spec CR.Gen.spec "mathri_exp10m1f_p0_cold" m
    rw [h]
    by_cases ht : e10m1 (F32.val x) < 2 ^ 128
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
def p0Fn : Fn1 := P0.GenTab.dirFn.quick qP "mathri_exp10m1f_p0_any"

theorem p0_any (m : Mode) : Exp10m1Spec32 (p0Fn.runM m) 0 := qP_cases m le_rfl (P0.GenTab.dir_any m) (Fn1.quick_or _ _ _)

def p0 : CertifiedExp10m1f where
  fn := p0Fn
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.QuickInst.p0"
  sound := (funext p0Fn.runM_nearest : p0Fn.runM .nearest = p0Fn.run) ▸ p0_any .nearest

/-- The scalar `p0` in round-to-nearest: the program of the SPMD versions, its fast path only from the
block's bound up; no axiom. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p0rn : CertifiedExp10m1f where
  fn := P0.GenTab.certified.fn.quickAt (F32.rangeE wLinS 0x42180000) qP "mathri_exp10m1f_p0_scalar"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.QuickInst.p0rn"
  sound := by
    have h := qP_cases .nearest (g := P0.GenTab.certified.fn) (p := 0) le_rfl
      ((funext P0.GenTab.certified.fn.runM_nearest : P0.GenTab.certified.fn.runM .nearest = P0.GenTab.certified.fn.run) ▸
        P0.GenTab.certified.sound)
      (quickAt_or_from (L := 0x03800000) (H := 0x42180000) P0.GenTab.certified.fn "mathri_exp10m1f_p0_scalar" (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

/-- The scalar `p14`: the program of the SPMD versions, in round-to-nearest, its fast path only from the block's
bound up. Outside round-to-nearest the name runs `p0` (`Mathri.Registry.altModes32`). -/
def p14 : CertifiedExp10m1f where
  fn := P14.Gen.p14.fn.quickAt (F32.rangeE wLinS 0x42160000) qP "mathri_exp10m1f_p14_scalar"
  p := 14
  theorem_ := "Mathri.Exp10m1.F32.QuickInst.p14"
  sound := by
    have h := qP_cases .nearest (g := P14.Gen.p14.fn) (p := 14) (by norm_num)
      ((funext P14.Gen.p14.fn.runM_nearest : P14.Gen.p14.fn.runM .nearest = P14.Gen.p14.fn.run) ▸ P14.Gen.p14.sound)
      (quickAt_or_pos (H := 0x42160000) P14.Gen.p14.fn "mathri_exp10m1f_p14_scalar" (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl))
    exact (funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ h

end Mathri.Exp10m1.F32.QuickInst
