/-
The binary32 `exp2f_p0`, `expf_p0` and `exp10f_p0` with FMA in round-to-nearest: a binary64 kernel within
`2^-26` of the result, rounded to binary32, on every finite result:

    if |x| < H: (float)K(x)       H just under the least argument whose result is 0
    else        slow(x)

The conversion does the rest: it is `+∞` from `2^128` up, and rounds to a subnormal number below `2^-126`
(`p0_rnd`). `slow`, a whole function, is a call with vector code of its own.
-/
module

public import Mathri.Exp2.F32.P0.Tail2
public import Mathri.F32.Special
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The program; the kernel `ker` in the context `[ux, x]`. -/
def p0AllFn (hi : ℕ) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (restName name : String) : Fn1 :=
  ⟨name, .note (.rem "One test on |x| for the kernel; the rest to a function.") <|
    .let_ "ux" (.bits (v# 0))
    (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 hi))) true) (.rnd ker)
      (.call (ps := [.f32]) (params := ["x"]) restName .dontCare slow.body (.tcons (v# 1) .tnil)))⟩

/-- The model in round-to-nearest. -/
def p0AllF (hi : ℕ) (K : Binary32 → Binary64) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 hi).toNat
  then rndF (K x) else slow x

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
private theorem evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

theorem p0AllFn_run (hi : ℕ) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) (slow : Fn1) (restName name : String) (x : Binary32) :
    (p0AllFn hi ker slow restName name).run x = p0AllF hi K slow.run x := by
  have hK' := fun ux x => (evalM_nearest' _ ker (.cons ux (.cons x .nil))).symm.trans (hK ux x)
  unfold p0AllFn p0AllF Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hK']
  rfl

/-- **A property of the program**, from that of `slow` on every input and of the rounded kernel on the finite
`|x| < H`, `H` the value of the word `hi`. -/
theorem p0AllFn_spec {hi : ℕ} (h1 : 2 ^ 23 ≤ hi) (h2 : hi < 0x7f800000) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) {slow : Fn1} {restName name : String} {P : Binary32 → Binary32 → Prop}
    (hslow : ∀ x, P x (slow.run x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < F32.wordAbs32 hi → P x (rndF (K x)))
    (x : Binary32) : P x ((p0AllFn hi ker slow restName name).run x) := by
  rw [p0AllFn_run hi hK]
  unfold p0AllF
  split_ifs with h
  · rw [F32.word_abs_toNat _ (F32.bits32_lt _), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hi < 2 ^ 32 by omega)] at h
    have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
    exact hfast x hx ((F32.word_cmp32 hx h1).1 h)
  · exact hslow x

/-- On the infinities and NaN the program is `slow`. -/
theorem p0AllFn_off {hi : ℕ} (h2 : hi < 0x7f800000) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) (slow : Fn1) (restName name : String) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : (p0AllFn hi ker slow restName name).run x = slow.run x := by
  rw [p0AllFn_run hi hK]
  unfold p0AllF
  refine ite_eq_right fun h => hx ?_
  rw [F32.word_abs_toNat _ (F32.bits32_lt _), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show hi < 2 ^ 32 by omega)] at h
  exact F32.fin_of_magword (by omega)

/-- `2^(-2^-18) ≤ 1 - 2^-21`. -/
private theorem two_rpow_m18 : (2 : ℝ) ^ (-(1 / 2 ^ 18 : ℝ)) ≤ 1 - 1 / 2 ^ 21 := by
  have h1 := Real.add_one_le_exp (Real.log 2 * (1 / 2 ^ 18))
  have hL := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ (-(1 / 2 ^ 18 : ℝ)) = (Real.exp (Real.log 2 * (1 / 2 ^ 18)))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_neg, Real.exp_neg]
  rw [e]
  have h2 : (1 + 6 / 10 / 2 ^ 18 : ℝ) ≤ Real.exp (Real.log 2 * (1 / 2 ^ 18)) := by
    norm_num at h1 ⊢; linarith only [h1, hL]
  refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ h2)
  norm_num

/-- **The conversion** of a kernel value within `2^-26` of `Y = 2^t`: faithful below `2^128`, `+∞` from
there up. -/
theorem p0_rnd {y : Binary64} {Y t : ℝ} (fy : Fin64 y) (hY : Y = (2 : ℝ) ^ t)
    (h : |val y - Y| ≤ 1 / 2 ^ 26 * Y) :
    (t ≤ 128 - 1 / 2 ^ 18 → F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - Y| ≤ F32.ulp Y) ∧
      (128 ≤ t → rndF y = F32.inf32) := by
  have hY0 : 0 < Y := by rw [hY]; exact Mathri.Real.two_rpow_pos _
  obtain ⟨a, b⟩ := abs_le.1 h
  have e128 : (2 : ℝ) ^ (128 : ℝ) = 340282366920938463463374607431768211456 := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  constructor
  · intro ht
    have h1 : Y ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 21) := by
      rw [hY]
      calc (2 : ℝ) ^ t ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 18)) :=
            Mathri.Real.two_rpow_le (by linarith only [ht])
        _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 18 : ℝ)) := Mathri.Real.two_rpow_add _ _
        _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 21) :=
            mul_le_mul_of_nonneg_left two_rpow_m18 (by positivity)
    rw [e128] at h1
    obtain ⟨f, v⟩ := rnd_spec_max fy (by
      rw [F32.posMax_eq, abs_of_nonneg (by linarith only [a, hY0])]
      norm_num at h1 b ⊢; linarith only [h1, b])
    refine ⟨f, ?_⟩
    rw [v]
    refine F32.faithful (h.trans ?_)
    have h2 := F32.half_ulp_rel Y
    rw [abs_of_pos hY0] at h2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hY0.le) h2
    norm_num
  · intro ht
    have h1 : (2 : ℝ) ^ (128 : ℝ) ≤ Y := by rw [hY]; exact Mathri.Real.two_rpow_le ht
    rw [e128] at h1
    exact rnd_inf fy (by norm_num at a h1 ⊢; linarith only [a, h1])

end Mathri.FastM
