/-
`mathri_rcbrtf_p0_any` (`anyFn`): `rcbrtf` within one ulp in every rounding mode, with FMA or without: the
kernel of degree 2 in binary64 in the caller's mode, within `2^-25` of `1/∛x`, rounded to nearest on its
word (`Mathri.F32.rndMidIR`). `mathri_rcbrtf_p0` runs it outside round-to-nearest.
-/
module

public import Mathri.Special.Rcbrt.AnyKer
public import Mathri.Special.Rcbrt.Promise
public import Mathri.Special.Rcbrt.F32.P0.Gen
public import Mathri.F32.RndMid
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Special.Rcbrt.AnyErr
import Mathri.Special.Rcbrt.F64.Fn
import Mathri.Cbrt.F32.CR.Spec
import Mathri.F32.Class
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Rcbrt.F32.P0.Any

open Mathri Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.F64 (bits64 extM extF)
open Mathri.Rsqrt (nzero32)

set_option exponentiation.threshold 2000

/-- The model. -/
noncomputable def rFM (m : Mode) (b : Bool) (x : Binary32) : Binary32 :=
  if FinNZ (wordOf x) then F32.rndMidF (rV2M m b (bits64 (extM m x))) else ExecFloat.Binary.div one32 x m

/-- The program. -/
def anyFn (b : Bool) (name : String) : Fn1 := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x7f7fffff#32)) true)
    -- w: [w, x]
    (.let_ "w" (.note (.rem "1/cbrtf(x) in binary64, in the caller's rounding mode.") (.bits64 (.ext (v# 0))))
    (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.let_ "y" (kerIR b .d2) (F32.rndMidIR (v# 0)))))
    (.note (.rem "\nZero, infinities and NaN.") (.div (.f32 0x3f800000) (v# 0)))⟩

theorem anyFn_runM (m : Mode) (b : Bool) (name : String) (x : Binary32) :
    (anyFn b name).runM m x = rFM m b x := by
  unfold anyFn rFM Fn1.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndMidIR_evalM]
  exact if_congr Iff.rfl (congrArg F32.rndMidF (kerIR_evalM m b (bits64 (extM m x)) _)) rfl

/-- **Within one ulp of `1/∛x`** in every mode. -/
theorem anyFn_spec (b : Bool) (name : String) (m : Mode) : Spec32 ((anyFn b name).runM m) 0 := by
  rw [show (anyFn b name).runM m = rFM m b from funext (anyFn_runM m b name)]
  have hdiv : ∀ {x : Binary32}, ¬ FinNZ (wordOf x) → rFM m b x = ExecFloat.Binary.div one32 x m := fun h => by
    unfold rFM; rw [ite_eq_right h]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · unfold rFM
    rw [zpow_zero, one_mul, ite_eq_left ((finNZ_iff x).2 ⟨hx, h0⟩)]
    obtain ⟨fe, ve⟩ := F64.extM_spec m hx
    obtain ⟨c1, c2⟩ := Cbrt.F32.cbrt_range hx h0
    have hn : Cbrt.F64.dNormal (bits64 (extM m x)) := F64.normal_of_abs fe (by
      rw [ve, ← Real.cbrt_pow3 (F32.val x), abs_pow]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) c1 3))
    obtain ⟨fv, ev⟩ := rV2M_err m b hn
    rw [ve] at ev
    have c0 : 0 < |Real.cbrt (F32.val x)| := lt_of_lt_of_le (by positivity) c1
    have hy : |rcbrtR (F32.val x)| ≤ 2 ^ (50 : ℤ) := by
      unfold rcbrtR
      rw [abs_inv, show (2 : ℝ) ^ (50 : ℤ) = (2 ^ (-50 : ℤ))⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) c1
    have hy' : (2 : ℝ) ^ (-43 : ℤ) ≤ |rcbrtR (F32.val x)| := by
      unfold rcbrtR
      rw [abs_inv, show (2 : ℝ) ^ (-43 : ℤ) = (2 ^ (43 : ℤ))⁻¹ by norm_num]
      exact inv_anti₀ c0 (le_trans c2 (by norm_num))
    have h1 := F64.abs_le_of_sub ev
    have h2 := F64.abs_le_of_sub ((abs_sub_comm _ _).trans_le ev)
    rw [F32.rndMidF_eq fv (by norm_num at hy' h2 ⊢; linarith only [hy', h2]) (by
      norm_num at hy h1 ⊢; linarith only [hy, h1])]
    refine F32.rndWF_faithful fv (by norm_num at hy h1 ⊢; linarith only [hy, h1]) (ev.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rw [hdiv (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (fun h => ?_)]
    · unfold ExecFloat.Binary.isNaN
      rw [ExecFloat.Binary.toModel_div]
      exact Model.isNaN_div_of_isNaN (Or.inr hx) _
    · have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans ((finNZ_iff x).1 h).1)

/-! ## The registrations -/

/-- `anyFn` as a `p0` program. -/
def certified (b : Bool) : Certified32 where
  fn := anyFn b "mathri_rcbrtf_p0_any"
  p := 0
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Any.certified"
  sound := (funext (anyFn b _).runM_nearest : (anyFn b _).runM .nearest = (anyFn b _).run) ▸
    anyFn_spec b _ .nearest

/-- `mathri_rcbrtf_p0_any` keeps its promise in every mode. -/
def any (b : Bool) : AnyMode32 where
  F := rcbrtf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRcbrtf (certified b)
  anyMode := anyFn_spec b _
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Any.anyFn_spec"

/-- `mathri_rcbrtf_p0` with FMA. -/
def alt : AltMode32 where
  F := rcbrtf
  onRun := (any true).onRun
  promise_iff := (any true).promise_iff
  impl := ofRcbrtf Gen.p0
  alt := any true
  anyMode := (any true).alt_any (ofRcbrtf Gen.p0) rfl
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Any.alt"

/-- `mathri_rcbrtf_p0` without FMA. -/
def altNoFma : AltMode32 where
  F := rcbrtf
  onRun := (any false).onRun
  promise_iff := (any false).promise_iff
  impl := ofRcbrtf Gen.p0NoFma
  alt := any false
  anyMode := (any false).alt_any (ofRcbrtf Gen.p0NoFma) rfl
  theorem_ := "Mathri.Special.Rcbrt.F32.P0.Any.altNoFma"

end Mathri.Special.Rcbrt.F32.P0.Any
