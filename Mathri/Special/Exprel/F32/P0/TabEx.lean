/-
`mathri_exprelf_p0_tab` and `mathri_exprelf_p0_tab_any`, `exprelf` with FMA within an ulp, in round-to-nearest and in
every rounding mode: for `2^-8 ≤ |x| < 17.25`

    K(x)/x, one binary64 division

on the table kernel `K` of `mathri_expm1f_cr` (`Mathri.Expm1.Tab.kF`, within `15.9·2^-52·|e^x - 1|` in any mode), which
loses nothing to the subtraction of 1; rounded once, in the other modes to nearest on its words. The other `x` run
the programs without FMA, in place: `Mathri.Special.Exprel.F32.P0.Inst` and `AnyEx`. No axiom.
-/
module

public import Mathri.Special.Exprel.F32.P0.AnyEx
public import Mathri.Exp2.F32.AnyMode.TabAny
public import Mathri.Expm1.F32.CR.TabSpec
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.F64.ModeDiv
import Mathri.F32.Class

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Exprel.F32.P0.TabEx

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special Mathri.Special.Logistic
open Mathri.Special.F32 (rndW_faithful_max)

/-- The quotient. -/
noncomputable def qF (m : Mode) (x : Binary32) : Binary64 := div64M m (Mathri.Expm1.Tab.kF m x) (extM m x)

/-- Its MathriIR, in the context `[ux, x]`. -/
def qIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "k = e^x - 1 from the table, then k/x.") <|
  .let_ "k" Mathri.Expm1.Tab.kIR (.div64 (v# 0) (.ext (v# 2)))

theorem qIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    qIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = qF m x := by
  unfold qIR qF
  simp only [Exp.evalM, Env.get, Mathri.Expm1.Tab.kIR_evalM]
  rfl

private theorem exprel_low {x : ℝ} (h0 : x ≠ 0) (h : -18 ≤ x) : 1 / 2 ^ 5 ≤ (Real.exp x - 1) / x := by
  rcases h0.lt_or_gt with hn | hp
  · rw [le_div_iff_of_neg hn]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [h2] at h3
    -- `e^x (1 - x) ≤ 1`, so `1 - e^x ≥ -x/(1 - x)`
    have h4 : Real.exp x ≤ 1 / (-x + 1) := by
      rw [le_div_iff₀ (by linarith only [hn])]; exact h3
    have h5 : 1 / (-x + 1) ≤ 1 + 1 / 2 ^ 5 * x := by
      rw [div_le_iff₀ (by linarith only [hn])]
      nlinarith only [hn, h]
    linarith only [h4, h5]
  · rw [le_div_iff₀ hp]
    have h1 := Real.add_one_le_exp x
    linarith only [h1, hp]

/-- **The quotient is within `2^-26`** of `exprel`, in any mode. -/
theorem qF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 256 ≤ |F32.val x|) (hhi : |F32.val x| < 69 / 4) :
    Fin64 (qF m x) ∧ |val (qF m x) - exprel (F32.val x)| ≤ 1 / 2 ^ 26 * |exprel (F32.val x)| ∧
      |val (qF m x)| ≤ 2 ^ 120 := by
  obtain ⟨kf, kv⟩ := Mathri.Expm1.Tab.kF_spec m hx hlo hhi
  obtain ⟨xf, xv⟩ := extM_spec m hx
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hb := abs_lt.1 hhi
  have hq := exprel_low h0 (by linarith only [hb.1])
  have e : exprel (F32.val x) = (Real.exp (F32.val x) - 1) / F32.val x := by unfold exprel; rw [ite_eq_right h0]
  rw [← e] at hq
  have hp : 0 < |F32.val x| := abs_pos.2 h0
  have q1 : |val (Mathri.Expm1.Tab.kF m x) / F32.val x - exprel (F32.val x)| ≤
      159 / 10 / 2 ^ 52 * |exprel (F32.val x)| := by
    rw [e, ← sub_div, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right kv hp.le
  have hq0 : 0 < exprel (F32.val x) := lt_of_lt_of_le (by norm_num) hq
  rw [abs_of_pos hq0] at q1 ⊢
  have hE : Real.exp (F32.val x) ≤ 2 ^ 100 := by
    refine (Real.exp_le_exp.2 (show F32.val x ≤ 18 by linarith only [hb.2])).trans ?_
    have h3 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 18).trans (by norm_num)
  have hQ : exprel (F32.val x) ≤ 2 ^ 110 := by
    refine (le_abs_self _).trans ?_
    rw [e, abs_div, div_le_iff₀ hp]
    have h1 := abs_sub (Real.exp (F32.val x)) 1
    rw [abs_of_pos (Real.exp_pos _), abs_one] at h1
    have h2 := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 ^ 110 by positivity)
    norm_num at hE h1 h2 ⊢; linarith only [h1, h2, hE]
  set Q := exprel (F32.val x)
  set q := val (Mathri.Expm1.Tab.kF m x) / F32.val x with hqd
  obtain ⟨a, b⟩ := abs_le.1 q1
  have qlo : 1 / 2 ^ 6 ≤ q := by norm_num at a hq ⊢; linarith only [a, hq]
  have qhi : q ≤ 2 ^ 111 := by norm_num at b hQ ⊢; linarith only [b, hQ]
  have qa : |q| = q := abs_of_pos (lt_of_lt_of_le (by norm_num) qlo)
  obtain ⟨f, v⟩ := divM_relErr m kf xf (by rw [xv]; exact h0)
    (by rw [xv, ← hqd, qa]; exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -6)) (by norm_num)) qlo)
    (by rw [xv, ← hqd, qa]; exact qhi.trans (le_trans (by norm_num : (2 : ℝ) ^ 111 ≤ 2 ^ (111 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  change Fin64 (qF m x) at f
  change |val (qF m x) - _| ≤ _ at v
  rw [xv, ← hqd, qa, show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num] at v
  obtain ⟨c, d⟩ := abs_le.1 v
  refine ⟨f, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at a b c d qlo qhi hq0 ⊢ <;> linarith only [a, b, c, d, qlo, qhi, hq0]

/-! ## The programs -/

/-- In round-to-nearest. -/
def rnFn : Fn1 := tabAnyFn Mathri.Expm1.Tab.range qIR Exprel.F32.P0.Inst.exprelf_p0.fn "exprelf_p0_rest" "mathri_exprelf_p0_tab"

/-- In every mode: the quotient rounded to nearest on its words. -/
def anyFn : Fn1 := tab32Fn Mathri.Expm1.Tab.range.lo Mathri.Expm1.Tab.range.hi (F32.rndWIR qIR) AnyEx.anyFn
  "exprelf_p0_any_rest" "mathri_exprelf_p0_tab_any"

private theorem rlo : F32.wordAbs32 Mathri.Expm1.Tab.range.lo = 1 / 256 := by
  unfold Mathri.Expm1.Tab.range F32.wordAbs32; norm_num
private theorem rhi : F32.wordAbs32 Mathri.Expm1.Tab.range.hi = 69 / 4 := by
  unfold Mathri.Expm1.Tab.range F32.wordAbs32; norm_num

/-- The promise from that of the slow path and of the quotient's rounding. -/
private theorem spec_of_cases {f slow : Binary32 → Binary32} (hs : Spec32 ExDom exprel ExEnds slow 0)
    (h : ∀ x, f x = slow x ∨ F32.Fin32 x ∧ |F32.val x| < 69 / 4 ∧ F32.Fin32 (f x) ∧
      |F32.val (f x) - exprel (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (exprel (F32.val x))) :
    Spec32 ExDom exprel ExEnds f 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have off (x : Binary32) (hx : ¬ (F32.Fin32 x ∧ |F32.val x| < 69 / 4)) : f x = slow x :=
    (h x).resolve_right fun a => hx ⟨a.1, a.2.1⟩
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx ho => ?_, (off _ (by decide +kernel)).trans h4,
    (off _ (by decide +kernel)).trans h5⟩
  · rcases h x with e | ⟨-, -, a⟩
    · rw [e]; exact h1 x hx hd
    · exact a
  · rw [off x fun a => F32.nan_not_fin hx a.1]; exact h2 x hx
  · rw [off x fun a => ?_]
    · exact h3 x hx ho
    · have := (abs_lt.1 a.2).2
      unfold ovfX at ho; norm_num at ho; linarith only [this, ho]

theorem rnFn_spec : Spec32 ExDom exprel ExEnds (rnFn.runM .nearest) 0 := by
  refine spec_of_cases (slow := Exprel.F32.P0.Inst.exprelf_p0.fn.runM .nearest)
    ((funext (Fn1.runM_nearest _) : Fn1.runM _ .nearest = Fn1.run _) ▸ Exprel.F32.P0.Inst.exprelf_p0.sound) fun x => ?_
  refine (tabAnyFn_cases .nearest (by unfold Range.ok Mathri.Expm1.Tab.range; norm_num) (qIR_evalM .nearest)
    Exprel.F32.P0.Inst.exprelf_p0.fn "exprelf_p0_rest" "mathri_exprelf_p0_tab" x).imp id ?_
  rintro ⟨hx, -, h1, h2, e⟩
  rw [rlo] at h1
  rw [rhi] at h2
  obtain ⟨f, v, b⟩ := qF_spec .nearest hx h1 h2
  refine ⟨hx, h2, ?_⟩
  unfold rnFn
  rw [e]
  exact p0_rnd f (b.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num)) v

theorem anyFn_spec (m : Mode) : Spec32 ExDom exprel ExEnds (anyFn.runM m) 0 := by
  refine spec_of_cases (AnyEx.anyFn_spec m) fun x => ?_
  refine (tab32Fn_cases_lo m (K := fun x => F32.rndWF (qF m x)) (by unfold Mathri.Expm1.Tab.range; norm_num)
    (by unfold Mathri.Expm1.Tab.range; norm_num) (by unfold Mathri.Expm1.Tab.range; norm_num)
    (fun ux x => by rw [F32.rndWIR_evalM, qIR_evalM]) AnyEx.anyFn "exprelf_p0_any_rest" "mathri_exprelf_p0_tab_any" x).imp id ?_
  rintro ⟨hx, h1, h2, e⟩
  rw [rlo] at h1
  rw [rhi] at h2
  obtain ⟨f, v, b⟩ := qF_spec m hx h1 h2
  refine ⟨hx, h2, ?_⟩
  unfold anyFn
  rw [e, zpow_zero, one_mul]
  exact rndW_faithful_max f (b.trans (by norm_num)) (v.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-! ## The registrations -/

/-- `mathri_exprelf_p0_tab`. -/
def certified : Certified32 ExDom exprel ExEnds where
  fn := rnFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.TabEx.certified"
  sound := (funext rnFn.runM_nearest : rnFn.runM .nearest = rnFn.run) ▸ rnFn_spec

/-- `mathri_exprelf_p0_tab_any`. -/
def any : Certified32 ExDom exprel ExEnds where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.TabEx.any"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := exprelf
  onRun := AnyEx.alt.onRun
  promise_iff := AnyEx.alt.promise_iff
  impl := ofExprelf any
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.TabEx.anyFn_spec"

theorem exprelf_alt_any (m : Mode) : Spec32 ExDom exprel ExEnds (certified.fn.runAlt anyFn m) 0 := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact certified.sound
  · rw [Fn1.runAlt_ne _ _ h]; exact anyFn_spec m

/-- The program of the ladder with FMA. -/
def altP0 : AltMode32 where
  F := exprelf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofExprelf certified
  alt := alt
  anyMode := exprelf_alt_any
  theorem_ := "Mathri.Special.Exprel.F32.P0.TabEx.exprelf_alt_any"

end Mathri.Special.Exprel.F32.P0.TabEx
