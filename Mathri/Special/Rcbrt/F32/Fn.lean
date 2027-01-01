/-
`rcbrtf` as MathriIR and its correctness, in round-to-nearest, with FMA or without: on a finite nonzero
`x`, normal in binary64, the kernel of degree 2 (`Mathri.Special.Rcbrt.rV`), within `2^-25` of `1/∛x`,
rounded once; `1/x` on `±0`, `±∞` and NaN.
-/
module

public import Mathri.Special.Rcbrt.Kernel
public import Mathri.Special.Rcbrt.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Special.Rcbrt.Err
import Mathri.Special.Rcbrt.F64.Fn
import Mathri.Cbrt.F32.CR.Spec
public import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.LastRnd
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Rcbrt.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.F64 (bits64 extF rndF)
open Mathri.Rsqrt (nzero32)

set_option exponentiation.threshold 2000

/-- `1.0f`. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- The word test of the finite nonzero numbers. -/
def FinNZ (w : BitVec 32) : Prop := ((w &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat

instance (w : BitVec 32) : Decidable (FinNZ w) := inferInstanceAs (Decidable (_ < _))

/-- The model. -/
noncomputable def rF (b : Bool) (x : Binary32) : Binary32 :=
  if FinNZ (wordOf x) then rndF (rV b (bits64 (extF x)) .d2) else one32 / x

/-- The program. -/
def rFn (b : Bool) (name : String) : Fn1 := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x7f7fffff#32)) true)
    -- w: [w, x]
    (.let_ "w" (.note (.rem "1/cbrtf(x) in binary64, rounded once to float.") (.bits64 (.ext (v# 0))))
    (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.rnd (kerIR b .d2))))
    (.note (.rem "\nZero, infinities and NaN.") (.div (.f32 0x3f800000) (v# 0)))⟩

theorem rFn_run (b : Bool) (name : String) (x : Binary32) : (rFn b name).run x = rF b x := by
  unfold rFn rF Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (congrArg rndF (kerIR_eval b .d2 (bits64 (extF x)) _)) rfl

/-- The finite nonzero numbers. -/
theorem finNZ_iff (x : Binary32) : FinNZ (wordOf x) ↔ F32.Fin32 x ∧ F32.val x ≠ 0 := by
  have hw := F32.bits32_lt x
  have ha : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := Mathri.F32.ax_toNat x
  unfold FinNZ
  rw [BitVec.toNat_sub, ha, show (1#32).toNat = 1 from rfl,
    show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  constructor
  · intro h
    have fx : F32.Fin32 x := F32.fin_of_magword (by omega)
    exact ⟨fx, F32.val_ne_zero_of_word fx (by omega)⟩
  · rintro ⟨fx, h0⟩
    have h1 := (F32.fin_iff_word x).1 fx
    have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => h0 (F32.zero_of_magword h).2
    omega

/-- **The program is within one ulp of `1/∛x`.** -/
theorem rFn_spec (b : Bool) (name : String) : Spec32 (rFn b name).run 0 := by
  rw [show (rFn b name).run = rF b from funext (rFn_run b name)]
  have hdiv : ∀ {x : Binary32}, ¬ FinNZ (wordOf x) → rF b x = one32 / x := fun h => by
    unfold rF; rw [ite_eq_right h]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · unfold rF
    rw [zpow_zero, one_mul, ite_eq_left ((finNZ_iff x).2 ⟨hx, h0⟩)]
    obtain ⟨fe, ve⟩ := F64.ext_spec hx
    obtain ⟨c1, c2⟩ := Cbrt.F32.cbrt_range hx h0
    have hn : Cbrt.F64.dNormal (bits64 (extF x)) := F64.normal_of_abs fe (by
      rw [ve, ← Real.cbrt_pow3 (F32.val x), abs_pow]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) c1 3))
    obtain ⟨fv, ev⟩ := rV_d2 b hn
    rw [ve] at ev
    have hy : |rcbrtR (F32.val x)| ≤ 2 ^ (50 : ℤ) := by
      unfold rcbrtR
      rw [abs_inv, show (2 : ℝ) ^ (50 : ℤ) = (2 ^ (-50 : ℤ))⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) c1
    refine F32.rndF_near.faithful fv ?_ (ev.trans (by norm_num))
    have h1 := F64.abs_le_of_sub ev
    norm_num at hy h1 ⊢
    linarith only [hy, h1]
  · rw [hdiv (by decide)]; decide +kernel
  · rw [hdiv (by decide)]; decide +kernel
  · rw [hdiv (by decide)]; decide +kernel
  · rw [hdiv (by decide)]; decide +kernel
  · rw [hdiv (fun h => ?_)]
    · unfold ExecFloat.Binary.isNaN
      rw [ExecFloat.Binary.toModel_hDiv]
      exact Model.isNaN_div_of_isNaN (Or.inr hx) _
    · have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans ((finNZ_iff x).1 h).1)

end Mathri.Special.Rcbrt.F32
