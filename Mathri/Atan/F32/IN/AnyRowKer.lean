/-
The kernel of `mathri_<f>_cr` (`Mathri.Atan.ArcRow.kerM`), or a given one below `2^-6`, for the interval program
`Mathri.Atan.AnyRow.fn`, in every rounding mode: the program (`kerSIR`), its model (`kerS`), the error of the
rows (`rows_near`), and `mathri_acosf_in` (`acos_spec`).
-/
module

public import Mathri.Atan.F32.IN.AnyRow
public import Mathri.Atan.F32.CR.ArcRow.Small
public import Mathri.Atan.F32.CR.ArcRow.Spec
public import Mathri.Atan.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan.AnyRow

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow Mathri.Atan.Row FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- The model of `kerSIR`. -/
def kerS (m : Mode) (T : List (BitVec 64)) (H : Option Nat) (small : Binary32 → Binary64) (x : Binary32) :
    Binary64 :=
  if (0x3c7fffff#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat then
    kerM m T H (wordOf x &&& 0x7fffffff#32) (ArcRow.word64 (extM m x))
  else small x

/-- The rows from `2^-6` on, `small` below, on `[aw, x]`. -/
def kerSIR (T : List (BitVec 64)) (H : Option Nat) (small : Exp [.u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .ite (.expect (.ult (.word 0x3c7fffff#32) (v# 0)) true) (.let_ "w" (.bits64 (.ext (v# 1))) (kerIR T H)) small

theorem kerSIR_evalM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    {S : Exp [.u32, .f32] .f64} {small : Binary32 → Binary64}
    (hS : ∀ x : Binary32, S.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = small x) (x : Binary32)
    (hx : (wordOf x &&& 0x7fffffff#32).toNat < 0x3f800000) :
    (kerSIR T H S).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = kerS m T H small x := by
  unfold kerSIR kerS
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h
  · rw [kerIR_evalM m hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h hx ⊢
      bv_omega
  · exact hS x

section
variable {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) (hM : 48 ≤ φ.M) {T : List (BitVec 64)} {Xs : List Cert}
  (h : ∀ i < 96, rowOK φ T Xs i = true) (m : Mode) (small : Binary32 → Binary64) {x : Binary32}
  (hw0 : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
  (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
include hφ hM h hw0 hw1

/-- The rows are within `2^-48`. -/
theorem rows_near :
    (Fin64 (kerS m T none small x) ∧
      |val (kerS m T none small x) - κ * arcsin (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arcsin (F32.val x)|) ∧
    (Fin64 (kerS m T (some φ.H) small x) ∧
      |val (kerS m T (some φ.H) small x) - κ * arccos (F32.val x)| ≤ 1 / 2 ^ 48 * |κ * arccos (F32.val x)|) := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨-, hm, hv⟩ := fast_spec m hx hw0 hw1 T none (fun x => x)
  have ew : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have l : (0x3c7fffff#32).toNat = 0x3c7fffff := rfl
  have e : ∀ H, kerS m T H small x =
      kerM m T H (wordOf x &&& 0x7fffffff#32) (word64Of (ExecFloat.Binary.toNatBits x)) := by
    intro H
    unfold kerS
    rw [ite_eq_left (by rw [ew, l]; omega), extM_eq m hx, fast_word hx hw0 hw1]
  obtain ⟨⟨f1, h1⟩, f2, h2⟩ := ker_accM m hφ h (aw := wordOf x &&& 0x7fffffff#32) (by rw [ew]; exact hw0)
    (by rw [ew]; exact hw1) (W := word64Of (ExecFloat.Binary.toNatBits x)) (by rw [ew]; exact hm)
    (X := F32.val x) (by rw [ew]; exact hv)
  have hp : (1 : ℝ) / 2 ^ φ.M ≤ 1 / 2 ^ 48 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hM)
  rw [e, e]
  exact ⟨⟨f1, h1.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))⟩, f2,
    h2.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))⟩

end

/-- Below the rows `kerS` is the other kernel. -/
theorem kerS_small (m : Mode) (T : List (BitVec 64)) (H : Option Nat) (small : Binary32 → Binary64)
    {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000) : kerS m T H small x = small x := by
  have l : (0x3c7fffff#32).toNat = 0x3c7fffff := rfl
  unfold kerS
  rw [ite_eq_right (by rw [F32.ax_toNat, l]; omega)]

/-- The range of `anyF` on words. -/
theorem range_iff' (x : Binary32) {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31) :
    ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat ↔
      lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat := by
  have e := F32.ax_toNat x
  have h1 := lo.isLt
  rw [BitVec.toNat_sub, e]
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

/-- **The ends of `anyF` enclose `F`**, for a kernel near it on the range and a slow path that encloses it. -/
theorem anyF_encl {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31) {odd : Bool} {K : Binary32 → Binary64}
    {s : Binary32 → Binary32 × Binary32} {x : Binary32} {F : ℝ}
    (hs : 2 ^ 31 ≤ (signOf odd x).toNat ↔ F < 0)
    (hK : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat →
        Fin64 (K x) ∧ 1 / 2 ^ 124 ≤ |F| ∧ |F| ≤ 4 ∧ |val (K x) - F| ≤ 1 / 2 ^ 48 * |F|)
    (hS : F32.EnclX (s x).1 (s x).2 F) :
    F32.EnclX (anyF lo len odd K s x).1 (anyF lo len odd K s x).2 F := by
  unfold anyF
  by_cases hr : ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat
  · rw [ite_eq_left hr]
    rw [range_iff' x hl] at hr
    obtain ⟨f, a, b, c⟩ := hK hr.1 hr.2
    exact endsF_encl f hs a b c hS
  · rw [ite_eq_right hr]; exact hS

/-- Off the range `anyF` is the slow path. -/
theorem anyF_slow {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31) (odd : Bool) (K : Binary32 → Binary64)
    (s : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat)) : anyF lo len odd K s x = s x := by
  unfold anyF
  rw [ite_eq_right fun hr => h ((range_iff' x hl).1 hr)]

/-- A positive function needs no sign. -/
theorem sign_pos (x : Binary32) {F : ℝ} (hF : 0 ≤ F) : 2 ^ 31 ≤ (signOf false x).toNat ↔ F < 0 :=
  ⟨fun h => absurd (show 2 ^ 31 ≤ 0 from h) (by norm_num), fun h => absurd h (not_lt.2 hF)⟩

/-- The sign of an odd function. -/
theorem sign_odd (x : Binary32) : (signOf true x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [show signOf true x = wordOf x from rfl, wordOf, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (F32.bits32_lt x)

/-- A word below that of `1` is of a number below 1. -/
theorem lt_one {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.Fin32 x ∧ |F32.val x| ≤ 1 := by
  have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have := (F32.word_cmp32 hf (c := 0x3f800000) (by norm_num)).1 h
  rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
  exact ⟨hf, this.le⟩

/-! ## `acosf` -/

/-- `arccos` of `x ≤ c < 1` is not small. -/
theorem arccos_ge {x δ : ℝ} (h1 : -1 ≤ x) (h : x + δ ^ 2 / 2 ≤ 1) : δ ≤ arccos x := by
  by_contra hc
  have a0 := Real.arccos_nonneg x
  have c := Real.one_sub_sq_div_two_le_cos (x := arccos x)
  rw [Real.cos_arccos h1 (by nlinarith only [h, sq_nonneg δ])] at c
  have := mul_self_lt_mul_self a0 (not_le.1 hc)
  linarith only [this, c, h, sq (arccos x), sq δ]

private theorem acos_near {T : List (BitVec 64)} {φ : Fam} (hφ : φ.OK 1) (hM : 48 ≤ φ.M) {Xs : List Cert}
    (h : ∀ i < 96, rowOK φ T Xs i = true) (m : Mode) {x : Binary32}
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (kerS m T (some φ.H) (acosSmall m) x) ∧ 1 / 2 ^ 124 ≤ |arccos (F32.val x)| ∧
      |arccos (F32.val x)| ≤ 4 ∧ |val (kerS m T (some φ.H) (acosSmall m) x) - arccos (F32.val x)| ≤
        1 / 2 ^ 48 * |arccos (F32.val x)| := by
  have h4 : |arccos (F32.val x)| ≤ 4 := by
    rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
  · rw [kerS_small m T _ _ hs]
    obtain ⟨hx, h1⟩ := small_abs hs
    obtain ⟨f, e⟩ := acosSmall_acc m hx h1.le
    obtain ⟨b1, b2⟩ := abs_lt.1 h1
    have a := arccos_ge (x := F32.val x) (δ := 1) (by linarith only [b1]) (by linarith only [b2])
    refine ⟨f, ?_, h4, e.trans ?_⟩ <;> rw [abs_of_nonneg (Real.arccos_nonneg _)]
    · exact le_trans (by norm_num) a
    · linarith only [a]
  · have hw0 := not_lt.1 hs
    obtain ⟨-, f, e⟩ := rows_near hφ hM h m (acosSmall m) hw0 hw1
    rw [one_mul] at e
    refine ⟨f, ?_, h4, e⟩
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨hv, -, -⟩ := word_ext hx rfl (by omega)
    obtain ⟨-, -, -, -, -, -, hu⟩ := arg_spec hw0 hw1
    rw [← hv] at hu
    obtain ⟨b1, b2⟩ := abs_le.1 hu
    have a := arccos_ge (x := F32.val x) (δ := 1 / 2 ^ 12) (by linarith only [b1])
      (by linarith only [b2])
    rw [abs_of_nonneg (Real.arccos_nonneg _)]
    exact le_trans (by norm_num) a

/-- **`mathri_acosf_in` keeps its promise in every rounding mode** when the slow path does. -/
theorem acos_spec {T : List (BitVec 64)} (hT : T.length = 1024) {φ : Fam} (hφ : φ.OK 1) (hM : 48 ≤ φ.M)
    {Xs : List Cert} (h : ∀ i < 96, rowOK φ T Xs i = true)
    {slow : Fn1I} (hs : ∀ m, AcosSpec32In (slow.runM m)) (cold name : String) (m : Mode) :
    AcosSpec32In ((fn 0#32 0x3f800000#32 false (kerSIR T (some φ.H) acosSmallIR) (slow.cold cold) name).runM m) := by
  have l : (0#32).toNat + (0x3f800000#32).toNat = 0x3f800000 := rfl
  have e : (fn 0#32 0x3f800000#32 false (kerSIR T (some φ.H) acosSmallIR) (slow.cold cold) name).runM m =
      anyF 0#32 0x3f800000#32 false (kerS m T (some φ.H) (acosSmall m)) (slow.runM m) :=
    funext (fn_runM m (restM_cold m slow cold) (fun x hx => by
      have h1 := ((range_iff' x (by decide)).1 hx).2
      rw [l] at h1
      exact kerSIR_evalM m hT _ (acosSmallIR_evalM m) x (by rw [F32.ax_toNat]; exact h1)) name)
  rw [e]
  refine ⟨fun x hx h1 => anyF_encl (by decide) (sign_pos x (Real.arccos_nonneg _))
    (fun _ w1 => acos_near hφ hM h m (by rw [l] at w1; exact w1)) ((hs m).1 x hx h1), fun x hx => ?_⟩
  rw [anyF_slow (by decide) _ _ _ fun hr => hx (lt_one (by rw [l] at hr; exact hr.2))]
  exact (hs m).2 x hx

end Mathri.Atan.AnyRow
