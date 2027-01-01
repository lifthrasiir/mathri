/-
`mathri_logcoshf_p0_any` (`anyFn`): `logcoshf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_logcoshf_p0` without FMA runs outside round-to-nearest. The kernel of the program,
`Mathri.Special.Gd.lcKM`, is in binary64 in the caller's mode, within `2^-25` relatively; the last
rounding is to nearest on the words.
-/
module

public import Mathri.Special.Logcosh.Promise
public import Mathri.Special.Logcosh.F32.P0.Gen
public import Mathri.Special.Gd.F32.P0.Fn
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
import Mathri.Special.Gd.F32.P0.LcKernel
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Logcosh.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.Gd FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Special.F32 (rndW_faithful_max)

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "log(cosh x) in binary64 in the current mode.") <|
  .let_ "" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.let_ "y" (lcKIR false) (F32.rndWIR (v# 0)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
      (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_logcoshf_p0_any", anyIR⟩

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    F32.rndWF (lcKM false m (wordOf x &&& 0x7fffffff#32))
  else if wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
  rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordOf x from rfl, lcKIR_evalM]

private theorem at_zero (m : Mode) :
    anyF m F32.zero32 = F32.zero32 ∧
    anyF m (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> constructor <;> decide +kernel

/-- **`logcoshf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  obtain ⟨z1, z2⟩ := at_zero m
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, z1, z2⟩
  · by_cases h0 : F32.val x = 0
    · have hF : logcosh (F32.val x) = 0 := by rw [h0]; unfold logcosh; simp
      have hz : F32.Fin32 (anyF m x) ∧ F32.val (anyF m x) = 0 := by
        rcases zero_cases hx h0 with e | e <;> rw [e]
        · rw [show (ExecFloat.Binary.ofNatBits 0 : Binary32) = F32.zero32 from rfl, z1]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
          exact ⟨f, by unfold F32.zero32; rw [v]; norm_num⟩
        · rw [z2]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
          exact ⟨f, by rw [v]; norm_num⟩
      refine ⟨hz.1, ?_⟩
      rw [hz.2, hF, sub_zero, abs_zero, zpow_zero, one_mul]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    · obtain ⟨kf, ke⟩ := lcKM_spec false m hx h0
      have e : logcosh |F32.val x| = logcosh (F32.val x) := by
        unfold logcosh; rw [Real.cosh_abs]
      have p0 : 0 ≤ logcosh |F32.val x| := Real.log_nonneg (Real.one_le_cosh _)
      have hl : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := F32.fin_ax hx
      unfold anyF
      rw [ite_eq_left hl, zpow_zero, one_mul]
      refine rndW_faithful_max kf (by
        have := lcKM_max false m hx h0
        rwa [F32.maxR, F32.posMax_eq] at this) ?_
      rw [← e, abs_of_nonneg p0]
      exact ke
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    unfold anyF
    rw [ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by
        intro c
        have := congrArg BitVec.toNat c
        rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  · have : (wordOf F32.inf32 &&& 0x7fffffff#32) = 0x7f800000#32 := by decide +kernel
    unfold anyF; rw [this]; rfl
  · have : (wordOf F32.ninf32 &&& 0x7fffffff#32) = 0x7f800000#32 := by decide +kernel
    unfold anyF; rw [this]; rfl

/-! ## The registrations -/

def certified : Certified32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Logcosh.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := logcoshf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := of32 certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Logcosh.F32.P0.Any.anyFn_spec"

/-- `mathri_logcoshf_p0` with FMA in every rounding mode. -/
def anyP0 : AnyMode32 where
  F := logcoshf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := of32 F32.P0.Gen.certified
  anyMode := Tab.tabFn_spec
  theorem_ := "Mathri.Special.Logcosh.Tab.tabFn_spec"

/-- What `mathri_logcoshf_p0` without FMA runs there. -/
def altP0NoFma : AltMode32 :=
  alt.alt (of32 F32.P0.Gen.noFma) rfl "Mathri.AnyMode32.alt_any"

end Mathri.Special.Logcosh.F32.P0.Any
