/-
`mathri_asinpif_in` and `mathri_acospif_in` with FMA keep their promises in every rounding mode
(`asinpi_spec`, `acospi_spec`): the interval program `Mathri.Atan.AnyRow.fn` on the kernels of
`mathri_asinpif_cr` and `mathri_acospif_cr`, those below `2^-6` (`Mathri.Atanpi.asinpiSmall`, `acospiSmall`)
included.
-/
module

public import Mathri.Atan.F32.IN.AnyRowKer
public import Mathri.Atanpi.F32.CR.ArcRow.Small
public import Mathri.Atanpi.F32.IN.WideFn
public import Mathri.Atanpi.F32.IN.WideSpec
public import Mathri.Atanpi.Spec
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atanpi.F64.MulReal
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.AnyRow

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow Mathri.Atan.AnyRow FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- `constSlowIR` in any mode. -/
theorem restM_const (m : Mode) (lo len : BitVec 32) (a b : BitVec 32 × BitVec 32) (slow : Fn1I) (cold : String) :
    RestM m (constSlowIR lo len a b slow cold) (constF lo len (constPair a b) (slow.runM m)) := by
  intro Γ e ρ x h
  subst h
  unfold constSlowIR constIR constF constPair
  have hc : (slow.cold cold e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((slow.runM m (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (slow.runM m (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl
  simp only [Exp.evalM, Env.get, hc, wordOf]
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | grind

section
variable {φ : Fam} (hφ : φ.OK (1 / π)) (hM : φ.M = 48) {T : List (BitVec 64)} {Xs : List Cert}
  (h : ∀ i < 96, rowOK φ T Xs i = true) (m : Mode)
include hφ hM h

private theorem asinpi_near {x : Binary32} (hw0 : 0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (kerS m T none (asinpiSmall m) x) ∧ 1 / 2 ^ 124 ≤ |asinpiR (F32.val x)| ∧ |asinpiR (F32.val x)| ≤ 4 ∧
      |val (kerS m T none (asinpiSmall m) x) - asinpiR (F32.val x)| ≤ 1 / 2 ^ 48 * |asinpiR (F32.val x)| := by
  obtain ⟨⟨a, b⟩, -⟩ := arc_size hw0 hw1
  have e : asinpiR (F32.val x) = 1 / π * arcsin (F32.val x) := by unfold asinpiR; ring
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
  · rw [kerS_small m T _ _ hs]
    obtain ⟨hx, h1⟩ := small_abs hs
    obtain ⟨f, c⟩ := asinpiSmall_acc m hx h1.le
    have h0 := (wide_size hw0 (by omega)).2
    obtain ⟨-, i0, i1⟩ := ip_close
    have l1 : 318 / 1000 * |F32.val x| ≤ |1 / π * arcsin (F32.val x)| := by
      rw [abs_mul, abs_of_nonneg (a := 1 / π) (by linarith only [i0])]
      exact mul_le_mul i0 (le_abs_arcsin h1.le) (abs_nonneg _) (by linarith only [i0])
    refine ⟨f, a, b, ?_⟩
    rw [e]
    have t : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 122 / 2 ^ 60 := by norm_num
    linarith only [c, l1, h0, t]
  · obtain ⟨⟨f, c⟩, -⟩ := rows_near hφ hM.ge h m (asinpiSmall m) (not_lt.1 hs) hw1
    rw [← e] at c
    exact ⟨f, a, b, c⟩

private theorem acospi_near {x : Binary32} (hw0 : 0x33c00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (kerS m T (some φ.H) (acospiSmall m) x) ∧ 1 / 2 ^ 124 ≤ |acospiR (F32.val x)| ∧
      |acospiR (F32.val x)| ≤ 4 ∧
        |val (kerS m T (some φ.H) (acospiSmall m) x) - acospiR (F32.val x)| ≤
          1 / 2 ^ 48 * |acospiR (F32.val x)| := by
  obtain ⟨-, a, b⟩ := arc_size (le_trans (by norm_num) hw0) hw1
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
  · rw [kerS_small m T _ _ hs]
    obtain ⟨hx, h1⟩ := small_abs hs
    obtain ⟨f, G, v, c, g1, -⟩ := acospiSmall_acc m hx h1.le
    have e : acospiR (F32.val x) = 1 / 2 - 1 / π * arcsin (F32.val x) := by
      unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
    have r := roundAtM_err m (1 / 2 - F32.val x * G)
    rw [← v] at r
    have r' := wk r
    refine ⟨f, a, b, ?_⟩
    rw [e]
    have k : |F32.val x * G| ≤ 1 / 64 * (1 / 3) := by
      rw [abs_mul]; exact mul_le_mul h1.le g1 (abs_nonneg _) (by norm_num)
    generalize F32.val x * G = Q at *
    generalize 1 / π * arcsin (F32.val x) = F at *
    obtain ⟨k1, k2⟩ := abs_le.1 k
    obtain ⟨c1, c2⟩ := abs_le.1 c
    rw [abs_of_pos (a := 1 / 2 - Q) (by linarith only [k2])] at r'
    rw [abs_of_pos (a := 1 / 2 - F) (by linarith only [k2, c1]), abs_le]
    obtain ⟨r1, r2⟩ := abs_le.1 r'
    have t : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := by norm_num
    norm_num at r1 r2 c1 c2 t k1 k2 ⊢
    constructor <;> linarith only [r1, r2, c1, c2, t, k1, k2]
  · obtain ⟨-, f, c⟩ := rows_near hφ hM.ge h m (acospiSmall m) (not_lt.1 hs) hw1
    rw [show 1 / π * arccos (F32.val x) = acospiR (F32.val x) by unfold acospiR; ring] at c
    exact ⟨f, a, b, c⟩

/-- **`mathri_asinpif_in` keeps its promise in every rounding mode** when the slow path does. -/
theorem asinpi_spec (hT : T.length = 1024) {slow : Fn1I} (hs : ∀ m, AsinpiSpec32In (slow.runM m))
    (cold name : String) : AsinpiSpec32In
      ((fn 0x02800000#32 0x3d000000#32 true (kerSIR T none asinpiSmallIR) (slow.cold cold) name).runM m) := by
  have l1 : (0x02800000#32).toNat = 0x02800000 := rfl
  have l : (0x02800000#32).toNat + (0x3d000000#32).toNat = 0x3f800000 := rfl
  have e : (fn 0x02800000#32 0x3d000000#32 true (kerSIR T none asinpiSmallIR) (slow.cold cold) name).runM m =
      anyF 0x02800000#32 0x3d000000#32 true (kerS m T none (asinpiSmall m)) (slow.runM m) :=
    funext (fn_runM m (restM_cold m slow cold) (fun x hx => by
      have h1 := ((range_iff' x (by decide)).1 hx).2
      rw [l] at h1
      exact kerSIR_evalM m hT _ (asinpiSmallIR_evalM m) x (by rw [F32.ax_toNat]; exact h1)) name)
  rw [e]
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hr : 0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · refine anyF_encl (by decide) ?_ (fun _ _ => asinpi_near hφ hM h m hr.1 hr.2) ((hs m).1 x hx h1)
      have hsx := F32.val_word_sign x hx
      have hx0 := hsx.2.2.1 (by omega)
      rw [sign_odd]
      unfold asinpiR
      constructor
      · intro h2
        exact div_neg_of_neg_of_pos (Real.arcsin_lt_zero.2 (lt_of_le_of_ne (hsx.2.1 h2) hx0)) Real.pi_pos
      · intro h2
        by_contra hc
        exact absurd h2 (not_lt.2 (div_nonneg (Real.arcsin_nonneg.2 (hsx.1 (not_le.1 hc))) Real.pi_pos.le))
    · rw [anyF_slow (by decide) _ _ _ (by rw [l, l1]; exact hr)]; exact (hs m).1 x hx h1
  · rw [anyF_slow (by decide) _ _ _ fun hr => hx (lt_one (by rw [l] at hr; exact hr.2))]
    exact (hs m).2.1 x hx
  · rw [anyF_slow (by decide) _ _ _ (by rw [l1]; have := F32.word_zero hx h0; omega)]
    exact (hs m).2.2 x hx h0

/-- **`mathri_acospif_in` keeps its promise in every rounding mode** when the slow path does. -/
theorem acospi_spec (hT : T.length = 1024) {slow : Fn1I} (hs : ∀ m, AcospiSpec32In (slow.runM m))
    (cold name : String) : AcospiSpec32In
      ((fn 0x33c00000#32 0x0bc00000#32 false (kerSIR T (some φ.H) acospiSmallIR)
        (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32)
          slow cold) name).runM m) := by
  have l1 : (0x33c00000#32).toNat = 0x33c00000 := rfl
  have l : (0x33c00000#32).toNat + (0x0bc00000#32).toNat = 0x3f800000 := rfl
  have hs' := acosWideSlow_spec (hs m)
  have e : (fn 0x33c00000#32 0x0bc00000#32 false (kerSIR T (some φ.H) acospiSmallIR)
      (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32)
        slow cold) name).runM m =
      anyF 0x33c00000#32 0x0bc00000#32 false (kerS m T (some φ.H) (acospiSmall m)) (acosWideSlow (slow.runM m)) :=
    funext (fn_runM m (restM_const m _ _ _ _ slow cold) (fun x hx => by
      have h1 := ((range_iff' x (by decide)).1 hx).2
      rw [l] at h1
      exact kerSIR_evalM m hT _ (acospiSmallIR_evalM m) x (by rw [F32.ax_toNat]; exact h1)) name)
  rw [e]
  refine ⟨fun x hx h1 => anyF_encl (by decide)
    (sign_pos x (by unfold acospiR; exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le))
    (fun w0 w1 => acospi_near hφ hM h m (by rw [l1] at w0; exact w0) (by rw [l] at w1; exact w1))
    (hs'.1 x hx h1), fun x hx => ?_⟩
  rw [anyF_slow (by decide) _ _ _ fun hr => hx (lt_one (by rw [l] at hr; exact hr.2))]
  exact hs'.2 x hx

end

end Mathri.Atanpi.AnyRow
