/-
`mathri_sqrt1pm1f_p0` in scalar code, in round-to-nearest (`scalar`) and in the directed modes (`anyFn`): the
difference `√(1 + x) - 1` and a short series (`Mathri.Special.Exprel.F32.P0.Sq`) in place of the quotient, which
the SPMD versions keep: there the quotient takes fewer operations, and here the difference a shorter time.
-/
module

public import Mathri.Special.Exprel.F32.P0.Sq
public import Mathri.Special.Exprel.F32.P0.Any
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.F64.Mode
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Exprel.F32.P0.SqInst

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special Mathri.Special.Logistic
open Mathri.Special.F32 (rndW_faithful)

/-! ## Round-to-nearest -/

/-- `sqrt1pm1`: `±0` are themselves. -/
noncomputable def sqB (x : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < f64w 0xbff0000000000000) then cF32 0x7fc00000#32
  else rndF (Sq.kerM .nearest (Sq.small x) y)

def fn (name : String) : Fn1 :=
  ⟨name, shIR (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
      (.flag .invalid (v# 1) (k32 0x7fc00000#32))
      (.rnd (.let_ "q" Sq.kerIR (v# 0))))
    (k32 0x7f800000#32) (.flag .invalid (v# 1) (k32 0x7fc00000#32))⟩

theorem fn_run (name : String) :
    (fn name).run = shG sqB 0x7f800000#32 0x7fc00000#32 :=
  shIR_run name (fun x y => by
    simp only [Exp.evalM, Sq.kerIR_evalM, Env.get, k32]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem sq_spec : Spec32 SqDom sqrt1pm1 SqEnds (shG sqB 0x7f800000#32 0x7fc00000#32) 0 := by
  have hbody : ∀ x : Binary32, F32.Fin32 x → shG sqB 0x7f800000#32 0x7fc00000#32 x =
      if F32.val x < -1 then cF32 0x7fc00000#32 else
        rndF (Sq.kerM .nearest (Sq.small x) (extF x)) := by
    intro x hx
    obtain ⟨yf, yv⟩ := ext_spec hx
    have c1 := lt_w yf dM1
    push_cast at c1
    rw [shG_fin hx]; unfold sqB
    simp only [c1, yv, decide_eq_true_eq]
  have zero : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → rndF (Sq.kerM .nearest (Sq.small x) (extF x)) = x := fun x hx h => by
    rcases eq_zero32 hx h with h | h <;> rw [h] <;> decide +kernel
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 ≤ F32.val x := hd
    rw [hbody x hx, ite_eq_right (not_lt.2 hd')]
    obtain ⟨yf, yv⟩ := ext_spec hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    by_cases h0 : F32.val x = 0
    · rw [zero x hx h0]
      refine ⟨hx, ?_⟩
      rw [h0, show sqrt1pm1 0 = 0 by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self],
        sub_zero, abs_zero, zpow_zero, one_mul]
      have := ulp32_ge 0; rwa [abs_zero, mul_zero] at this
    · obtain ⟨qf, qv⟩ := Sq.kerM_spec .nearest yf (by rw [yv]; exact hd')
        (by rw [yv]; exact b2 h0) (by rw [yv]; exact b1) (by rw [yv]; exact Sq.small_spec hx)
      rw [yv] at qv
      refine p0_rnd qf (max_of ?_ qv) qv
      -- `|√(1 + x) - 1| ≤ 2^65`
      unfold sqrt1pm1
      have s0 := Real.sqrt_nonneg (1 + F32.val x)
      have s1 : Real.sqrt (1 + F32.val x) ≤ 2 ^ 65 := by
        rw [show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from (Real.sqrt_mul_self (by positivity)).symm]
        refine Real.sqrt_le_sqrt (le_trans ?_ (by norm_num : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 65 * 2 ^ 65))
        linarith only [(abs_le.1 b1).2]
      rw [abs_le]; norm_num at s1 ⊢; constructor <;> linarith only [s0, s1]
  · rw [hbody x hx, ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by rw [h]; norm_num), zero x hx h]
  · rw [shG_inf]; rfl
  · rw [shG_ninf]; exact nan32

/-- `mathri_sqrt1pm1f_p0`, scalar. -/
def scalar : Certified32 SqDom sqrt1pm1 SqEnds where
  fn := fn "mathri_sqrt1pm1f_p0_scalar"
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.SqInst.scalar"
  sound := by rw [fn_run]; exact sq_spec

/-! ## The directed modes -/

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "In binary64, in the current mode.") <|
  .let_ "y" (.ext (v# 0))
  (.ite (.expect (.ult (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
      (.let_ "q" Sq.kerIR (F32.rndWIR (v# 0))))
  (.ite (.eq (.bits (v# 1)) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
  (.ite (.eq (.bits (v# 1)) (.word 0xff800000#32))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_sqrt1pm1f_p0_scalar_any", anyIR⟩

/-- The body in the mode `m`, a finite `x`. -/
noncomputable def bodyM (m : Mode) (x : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < ExecFloat.Binary.ofNatBits 0xbff0000000000000) then cF32 0x7fc00000#32
  else F32.rndWF (Sq.kerM m (Sq.small x) y)

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  shG (fun x _ => bodyM m x (extM m x)) 0x7f800000#32 0x7fc00000#32 x

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF shG bodyM
  simp only [Sq.kerIR_evalM, Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-- **`sqrt1pm1f` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 SqDom sqrt1pm1 SqEnds (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have hbody : ∀ x : Binary32, F32.Fin32 x → anyF m x =
      if F32.val x < -1 then cF32 0x7fc00000#32 else
        F32.rndWF (Sq.kerM m (Sq.small x) (extM m x)) := by
    intro x hx
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have c1 := lt_w yf dM1
    push_cast at c1
    rw [anyF, shG_fin hx]
    unfold bodyM
    change (if decide (extM m x < f64w 0xbff0000000000000) then _ else _) = _
    simp only [c1, yv, decide_eq_true_eq]
  have zero : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → F32.rndWF (Sq.kerM m (Sq.small x) (extM m x)) = x :=
    fun x hx h => by
      rcases eq_zero32 hx h with h | h <;> rw [h] <;> cases m <;> decide +kernel
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 ≤ F32.val x := hd
    rw [hbody x hx, ite_eq_right (not_lt.2 hd')]
    obtain ⟨yf, yv⟩ := extM_spec m hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    rw [zpow_zero, one_mul]
    by_cases h0 : F32.val x = 0
    · rw [zero x hx h0]
      refine ⟨hx, ?_⟩
      rw [h0, show sqrt1pm1 0 = 0 by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self],
        sub_zero, abs_zero]
      have := F32.ulp_ge 0; rw [abs_zero, mul_zero] at this; exact this
    · obtain ⟨qf, qv⟩ := Sq.kerM_spec m yf (by rw [yv]; exact hd') (by rw [yv]; exact b2 h0)
        (by rw [yv]; exact b1) (by rw [yv]; exact Sq.small_spec hx)
      rw [yv] at qv
      refine rndW_faithful qf ?_
        (qv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      unfold sqrt1pm1
      have s0 := Real.sqrt_nonneg (1 + F32.val x)
      have s1 : Real.sqrt (1 + F32.val x) ≤ 2 ^ 65 := by
        rw [show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from
          (Real.sqrt_mul_self (by positivity)).symm]
        refine Real.sqrt_le_sqrt (le_trans ?_ (by norm_num : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 65 * 2 ^ 65))
        linarith only [(abs_le.1 b1).2]
      have e : (2 : ℝ) ^ 65 ≤ 2 ^ 126 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have e1 : (1 : ℝ) ≤ 2 ^ 65 := one_le_pow₀ (by norm_num)
      rw [abs_le]; constructor <;> linarith only [s0, s1, e, e1]
  · rw [hbody x hx, ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by rw [h]; norm_num), zero x hx h]
  · rw [anyF, shG_inf]; rfl
  · rw [anyF, shG_ninf]; exact nan32

/-! ## The registrations -/

/-- The directed modes' program alone, a work version. -/
def certified : Certified32 SqDom sqrt1pm1 SqEnds where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.SqInst.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := sqrt1pm1f
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 SqDom sqrt1pm1 SqEnds f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSqrt1pm1f certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.SqInst.anyFn_spec"

theorem scalar_alt_any (m : Mode) : Spec32 SqDom sqrt1pm1 SqEnds (scalar.fn.runAlt anyFn m) 0 := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact scalar.sound
  · rw [Fn1.runAlt_ne _ _ h]; exact anyFn_spec m

/-- What `scalar` runs outside round-to-nearest. -/
def altP0 : AltMode32 where
  F := sqrt1pm1f
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofSqrt1pm1f scalar
  alt := alt
  anyMode := scalar_alt_any
  theorem_ := "Mathri.Special.Exprel.F32.P0.SqInst.scalar_alt_any"

end Mathri.Special.Exprel.F32.P0.SqInst
